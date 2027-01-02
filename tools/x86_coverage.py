#!/usr/bin/env python3
"""Measure x86-hol's decoder against Intel XED and llvm-objdump.

The inventory is every instruction form (XED iform) reached by a sweep of
the 64-bit encoding space: each opcode of the one-byte, 0F, 0F 38 and
0F 3A maps, under sets of legacy prefixes and REX bytes, followed by all
256 values of the next byte (ModRM for most opcodes) and seeded random
bytes; and the VEX opcode space under a sample of VEX prefixes, bare and
after a few legacy prefix and REX byte orders. XED
decodes the words for a Diamond Rapids chip, so hint encodings that
chip defines (CLDEMOTE, RDSSP) are those instructions and not NOPs.

Each iform is put in a tier by its XED ISA set and instruction class:

  1    64-bit user-mode integer: x86-64-v2 without SSE, plus BMI1, BMI2,
       ADX, MOVBE and CRC32, and the NOP, PAUSE and ENDBR64 hints
  2    128-bit SSE to SSE4.2, AES and PCLMULQDQ
  3    256-bit AVX, AVX2 and FMA; LOCK forms, fences, FS/GS base, SYSCALL
  4    x87, MMX, FXSAVE and FXRSTOR
  C    SHA, VEX.256 VAES and VPCLMULQDQ, GFNI and AVX-VNNI
  out  system and I/O, AVX-512, and everything newer

Words with an FS or GS segment prefix or a LOCK prefix on a non-`*_LOCK`
iform are reported in rows of their own and do not count towards their
iform. So are VEX words after a REX, 66, F2 or F3 byte, which the SDM
makes #UD (XED reads some of them, such as 40 2E C4 ..., as the VEX
instruction). Diamond Rapids also decodes APX REX2 prefixes. Those words
get their own row because APX gives legacy iforms additional encodings.

Tier-1 iforms the sweep can't reach are XED's forms for other modes or
hint opcodes Diamond Rapids names differently. UNREACHABLE names each
with its reason, and the report flags any other unreached tier-1 iform
and any of these the sweep reaches.

Forms in tiers 2 through 4 that the model leaves out are named by class
in LEFT_OUT with the reason. The tool exits non-zero when an iform in
these tiers is neither covered nor left out, or is left out but covered.
Tier 3 also requires the seven 64-bit-invalid LOCK forms in UNREACHABLE
to remain unreached. Tier C requires coverage of every form in its sets.

Up to --samples words per tier-1 iform (an eighth of that per other iform
and per prefix row), drawn from distinct prefix, REX and ModRM.mod
groups, are decoded by `decode` in HOL4 (`cv_eval`, through `holbuild
run`) and disassembled by llvm-objdump, as is a random sample of words
XED rejects. A word XED reads is in scope unless it is a near branch
with a 66 prefix, which Intel and AMD CPUs execute differently. An iform
is covered when HOL4 decodes every in-scope sample at XED's length as an
instruction the iform's class allows (HOL_FORMS or the structured opmask
mnemonic). A word HOL4 decodes is a mismatch when
either reference rejects it or reads another length, when XED reads an
instruction class the decoded instruction does not allow, or when it is a
66-prefixed near branch. A word XED and HOL4 read alike, at XED's length
and as an allowed class, is instead a reference disagreement when only
llvm-objdump rejects it or reads another length: llvm-objdump rejects some
legacy prefix orders the SDM allows (a segment prefix after 66) and splits
off F2 and F3 as XACQUIRE and XRELEASE.

XED is fetched at a pinned commit and built into a cache directory unless
--xed names an installed XED kit; llvm-objcopy and llvm-objdump come from
PATH or --llvm.

Usage: x86_coverage.py [--xed DIR] [--llvm DIR] [--samples N] [--json FILE]
"""
from __future__ import annotations

import argparse
import itertools
import json
import os
import random
import re
import shutil
import subprocess
import sys
import tempfile
from collections import Counter, defaultdict
from dataclasses import asdict, dataclass, field
from pathlib import Path
from time import perf_counter

from evex_coverage import run_evex_gate

XED_COMMIT = "0bcb6237345c5066726dcc08b3d87928df3b5b26"
MBUILD_COMMIT = "1b437e409221a2b5703b4d8896baa20d43e4ba1a"
REPO = Path(__file__).resolve().parent.parent
# Enable a mnemonic here once every in-tier form has a structured HOL decode.
ENABLED_EVEX_FAMILIES = frozenset({
    "vpaddd", "vpaddq", "vaddps", "vaddpd", "vmovdqa32", "vmovdqu32",
    "kunpckbw", "kunpckwd", "kunpckdq",
    *(op + suffix for op in ("kmov", "kand", "kandn", "kor", "kxnor", "kxor", "kadd",
                             "knot", "kshiftl", "kshiftr", "ktest", "kortest")
      for suffix in "bwdq"),
})

# ---------------------------------------------------------------------------
# Tiers.

TIER1_ISA_SETS = {"I86", "I186", "I386", "I486REAL", "LONGMODE", "CMOV", "CMPXCHG16B",
                  "PENTIUMREAL", "LAHF", "POPCNT", "LZCNT", "BMI1", "BMI2", "ADOX_ADCX",
                  "MOVBE", "FAT_NOP", "PPRO", "PREFETCH_NOP", "PAUSE"}
TIER2_ISA_SETS = {"SSE", "SSE2", "SSE3", "SSSE3", "SSE4", "SSE42", "AES", "PCLMULQDQ",
                  "SSEMXCSR", "SSE_PREFETCH"}
TIER3_ISA_SETS = {"AVX", "AVX2", "AVX2GATHER", "FMA", "F16C", "AVXAES", "RDWRFSGS"}
TIER4_ISA_SETS = {"X87", "FCMOV", "FCOMI", "SSE3X87", "PENTIUMMMX", "SSSE3MMX",
                  "SSE2MMX", "FXSAVE", "FXSAVE64"}
STATELESS_ISA_SETS = {"SHA", "VAES", "VPCLMULQDQ", "GFNI", "AVX_GFNI", "AVX_VNNI"}

# Classes placed by name, before the ISA set is consulted; CRC32 is tier 1 in
# its SSE4.2 forms only (TIER1_FORMS).
TIER1_FORMS = {("CRC32", "SSE42")}
CLASS_TIERS = {
    "ENDBR64": "1",
    "LFENCE": "3", "MFENCE": "3", "SFENCE": "3", "SYSCALL": "3",
}

# Classes of the tier-1 ISA sets that are outside tier 1, with the reason.
EXCLUDED = {
    "privileged": "CLI STI HLT RDMSR WRMSR INVD INVLPG WBINVD MOV_CR MOV_DR SWAPGS "
                  "SYSRET SYSRET64 IRET IRETD IRETQ",
    "I/O": "IN OUT INSB INSW INSD OUTSB OUTSW OUTSD REP_INSB REP_INSW REP_INSD "
           "REP_OUTSB REP_OUTSW REP_OUTSD",
    "raises an exception by design": "INT INT1 INT3 INTO UD0 UD1 UD2 UDB",
    "reads processor identity or time": "CPUID RDTSC",
    "far transfer or segment load": "CALL_FAR JMP_FAR RET_FAR LDS LES LFS LGS LSS",
    "invalid in 64-bit mode": "AAA AAD AAM AAS DAA DAS SALC BOUND PUSHA PUSHAD POPA POPAD",
    "cache hint": "PREFETCHW PREFETCH_EXCLUSIVE PREFETCH_RESERVED",
}
EXCLUDED_CLASSES = {c: why for why, names in EXCLUDED.items() for c in names.split()}
# Classes of tiers 2 through 4 the model leaves out, with the reason.
LEFT_OUT = {
    "system call": "SYSCALL",
}
LEFT_OUT_CLASSES = {c: why for why, names in LEFT_OUT.items() for c in names.split()}
# Opcode digits the SDM leaves undocumented that CPUs run as SHL and TEST.
UNDOCUMENTED_ALIASES = {("SHL", "r6"), ("TEST", "r1")}
SEGMENT_IFORMS = {"MOV_GPRv_SEG", "MOV_MEMw_SEG", "MOV_SEG_GPR16", "MOV_SEG_MEMw",
                  "POP_DS", "POP_ES", "POP_FS", "POP_GS", "POP_SS",
                  "PUSH_CS", "PUSH_DS", "PUSH_ES", "PUSH_FS", "PUSH_GS", "PUSH_SS"}


def tier_of(iform: str, iclass: str, isa_set: str) -> tuple[str, str]:
    """The tier of an iform, and why it is outside tier 1 if a tier-1 set has
    it, or why the model leaves it out if it is in tiers 2 through 4."""
    if isa_set in STATELESS_ISA_SETS:
        return "C", ""
    if isa_set in TIER4_ISA_SETS:
        return "4", LEFT_OUT_CLASSES.get(iclass, "")
    if (iclass, isa_set) in TIER1_FORMS:
        return "1", ""
    if iclass in CLASS_TIERS:
        return CLASS_TIERS[iclass], LEFT_OUT_CLASSES.get(iclass, "")
    if iclass.endswith("_LOCK"):
        return "3", ""
    if isa_set in TIER1_ISA_SETS:
        if iform in SEGMENT_IFORMS:
            return "out", "segment register"
        if (iclass, iform[-2:]) in UNDOCUMENTED_ALIASES:
            return "out", "undocumented alias"
        if iclass in EXCLUDED_CLASSES:
            return "out", EXCLUDED_CLASSES[iclass]
        return "1", ""
    if isa_set in TIER2_ISA_SETS:
        return "2", LEFT_OUT_CLASSES.get(iclass, "")
    if isa_set in TIER3_ISA_SETS:
        return "3", ""
    return "out", ""


# ---------------------------------------------------------------------------
# What each HOL instruction may be. A key is the constructor, followed by
# its first argument for the constructors in KEYED, and for StringOp its
# width and repeat mode too.

CONDITIONS = ["O", "NO", "B", "NB", "Z", "NZ", "BE", "NBE", "S", "NS", "P", "NP",
              "L", "NL", "LE", "NLE"]
BINOPS = ["ADD", "OR", "ADC", "SBB", "AND", "SUB", "XOR", "CMP", "TEST"]
PBINOPS = ["PXOR", "PADDD", "PADDQ", "PAND", "POR", "PCMPEQB", "PMULLD", "PMINUD", "PMAXUD",
           "PSUBD", "PSUBQ", "PABSD", "PHADDD", "PCMPGTQ", "PMULUDQ", "PMULDQ", "PMINSD",
           "PMAXSD", "PACKUSDW", "PACKSSDW", "PMADDWD", "PMADDUBSW", "PACKUSWB", "PSADBW",
           "PAVGB", "PAVGW", "PADDUSB", "PSUBUSB", "PHMINPOSUW", "PADDB", "PADDW", "PSUBB",
           "PSUBW", "PADDSB", "PADDSW", "PSUBSB", "PSUBSW", "PADDUSW", "PSUBUSW", "PCMPEQW",
           "PCMPEQD", "PCMPGTB", "PCMPGTW", "PCMPGTD", "PMINUB", "PMAXUB", "PMINSW", "PMAXSW",
           "PANDN", "PMULLW", "PMULHW", "PMULHUW", "PACKSSWB", "PUNPCKLBW", "PUNPCKLWD",
           "PUNPCKLDQ", "PUNPCKLQDQ", "PUNPCKHBW", "PUNPCKHWD", "PUNPCKHDQ", "PUNPCKHQDQ",
           "PSLLW", "PSLLD", "PSLLQ", "PSRLW", "PSRLD", "PSRLQ", "PSRAW", "PSRAD", "PSLLDQ",
           "PSRLDQ", "PSHUFB", "AESIMC", "PMOVSXBW", "PMOVSXBD", "PMOVSXDQ", "PMOVZXBW",
           "PMOVZXBD", "PMOVZXDQ", "MOVQ", "MOVSS", "MOVSD", "MOVHLPS", "MOVLHPS", "MOVDDUP",
           "MOVSLDUP", "MOVSHDUP", "PABSB", "PABSW", "PSIGNB", "PSIGNW", "PSIGND", "PMULHRSW",
           "PHADDW", "PHADDSW", "PHSUBW", "PHSUBD", "PHSUBSW", "PCMPEQQ", "PMINSB", "PMAXSB",
           "PMINUW", "PMAXUW", "PMOVSXBQ", "PMOVSXWD", "PMOVSXWQ", "PMOVZXBQ", "PMOVZXWD",
           "PMOVZXWQ"]
# XED's classes of a Pbinop op other than its own name: the PS and PD forms
# of the bitwise ops and unpacks, and MOVSD's.
PBINOP_CLASSES = {"PXOR": {"PXOR", "XORPS", "XORPD"}, "PAND": {"PAND", "ANDPS", "ANDPD"},
                  "PANDN": {"PANDN", "ANDNPS", "ANDNPD"}, "POR": {"POR", "ORPS", "ORPD"},
                  "PUNPCKLDQ": {"PUNPCKLDQ", "UNPCKLPS"}, "PUNPCKHDQ": {"PUNPCKHDQ", "UNPCKHPS"},
                  "PUNPCKLQDQ": {"PUNPCKLQDQ", "UNPCKLPD"}, "PUNPCKHQDQ": {"PUNPCKHQDQ", "UNPCKHPD"},
                  "MOVSD": {"MOVSD_XMM"}}
PIMMS = ["PSHUFD", "PSHUFLW", "PSHUFHW", "PALIGNR", "PCLMULQDQ", "AESKEYGENASSIST", "SHUFPS",
         "SHUFPD", "BLENDPS", "BLENDPD", "PBLENDW", "MPSADBW", "INSERTPS"]
BT_OPS = ["BT", "BTS", "BTR", "BTC"]
FLAG_OPS = ["CLC", "STC", "CMC", "CLD", "STD"]
LOOPS = ["LOOP", "LOOPE", "LOOPNE", "JRCXZ"]
STRING_OPS = ["MOVS", "CMPS", "STOS", "LODS", "SCAS"]
KEYED = {"Binop", "BinopImm", "Shift", "Rotate", "MulWide", "Div", "ShiftDouble", "Adx",
         "BitCount", "ShiftX", "Bls", "Pdep", "Jcc", "Cmov", "Setcc", "Pbinop", "PbinopImm",
         "PshiftImm", "MmxPacked", "MmxPackedImm", "MmxShift", "AesRound", "Sha", "Gfni", "Pcmpd",
         "Pshufw", "Pshift", "Pshiftdq", "Movx", "Bt", "BtImm", "BitScan", "Cmpxchg2",
         "FlagOp", "Loop", "VGather", "X87StoreStack", "X87Control", "X87Free",
         "X87Cmov", "X87Sign", "X87LoadConst", "X87Remainder", "X87Trans", "FxSave", "FxRestore"}

# Constructors keyed by a lane size where they have one.
SIZED = {"Pinsr", "Pextr", "MovdXmm", "Movmsk", "Pblendvb", "VMovdXmm", "VPinsr", "MmxLoad", "MmxStore"}

HOL_FORMS: dict[str, set[str]] = {
    "X87Sqrt": {"FSQRT"}, "X87Round": {"FRNDINT"}, "X87Scale": {"FSCALE"},
    "X87Extract": {"FXTRACT"}, "X87Examine": {"FXAM"}, "X87Test": {"FTST"},
    "X87Sign T": {"FCHS"}, "X87Sign F": {"FABS"},
    "X87Remainder F": {"FPREM"}, "X87Remainder T": {"FPREM1"},
    "X87Trans X87Sin": {"FSIN"}, "X87Trans X87Cos": {"FCOS"},
    "X87Trans X87SinCos": {"FSINCOS"}, "X87Trans X87Tan": {"FPTAN"},
    "X87Trans X87Atan": {"FPATAN"}, "X87Trans X87Exp2m1": {"F2XM1"},
    "X87Trans X87Log2": {"FYL2X"}, "X87Trans X87Log2p1": {"FYL2XP1"},
    "X87LoadBCD": {"FBLD"}, "X87StoreBCD": {"FBSTP"},
    "X87RestoreEnv F F": {"FLDENV"}, "X87RestoreEnv T F": {"FLDENV"},
    "X87RestoreEnv F T": {"FRSTOR"}, "X87RestoreEnv T T": {"FRSTOR"},
    "X87SaveEnv F F": {"FNSTENV"}, "X87SaveEnv T F": {"FNSTENV"},
    "X87SaveEnv F T": {"FNSAVE"}, "X87SaveEnv T T": {"FNSAVE"},
    "FxSave F": {"FXSAVE"}, "FxSave T": {"FXSAVE64"},
    "FxRestore F": {"FXRSTOR"}, "FxRestore T": {"FXRSTOR64"},
    "X87LoadFloat": {"FLD"}, "X87LoadInt": {"FILD"},
    "X87StoreInt X87IntStore": {"FIST"}, "X87StoreInt X87IntPop": {"FISTP"},
    "X87StoreInt X87IntTruncate": {"FISTTP"},
    "X87Load80": {"FLD"}, "X87LoadStack": {"FLD"}, "X87Store80": {"FSTP"},
    "X87StoreStack X87Copy": {"FST"}, "X87StoreStack X87CopyPop": {"FSTP"},
    "X87StoreStack X87CopyPopNoCheck": {"FSTPNCE"}, "X87Exchange": {"FXCH"},
    "X87Free F": {"FFREE"}, "X87Free T": {"FFREEP"},
    "X87Control X87IncTop": {"FINCSTP"}, "X87Control X87DecTop": {"FDECSTP"},
    "X87Control X87Init": {"FNINIT"}, "X87Control X87Wait": {"FWAIT"},
    "X87Control X87Nop": {"FNOP"}, "X87Control X87Clear": {"FNCLEX"},
    "X87Control X87EnableInterrupts": {"FENI8087_NOP"},
    "X87Control X87DisableInterrupts": {"FDISI8087_NOP"},
    "X87Control X87SetProtectedMode": {"FSETPM287_NOP"},
    "X87LoadCW": {"FLDCW"}, "X87StoreCW": {"FNSTCW"}, "X87StoreSW": {"FNSTSW"},
    "MmxLoad S32": {"MOVD"}, "MmxLoad S64": {"MOVQ"},
    "MmxStore S32": {"MOVD"}, "MmxStore S64": {"MOVQ"},
    "MmxLoadQ": {"MOVQ"}, "MmxStoreQ": {"MOVQ", "MOVNTQ"}, "Emms": {"EMMS"},
    "MmxPackedImm PSHUFW": {"PSHUFW"}, "MmxPackedImm PALIGNR": {"PALIGNR"},
    "MmxInsert": {"PINSRW"}, "MmxExtract": {"PEXTRW"},
    "MmxMovmsk": {"PMOVMSKB"}, "MmxMaskmov": {"MASKMOVQ"},
    "Movdq2q": {"MOVDQ2Q"}, "Movq2dq": {"MOVQ2DQ"},
    "CvtPi2Xmm F": {"CVTPI2PS"}, "CvtPi2Xmm T": {"CVTPI2PD"},
    "CvtXmm2Pi F F": {"CVTPS2PI"}, "CvtXmm2Pi F T": {"CVTTPS2PI"},
    "CvtXmm2Pi T F": {"CVTPD2PI"}, "CvtXmm2Pi T T": {"CVTTPD2PI"},
    "MovImm": {"MOV"}, "Mov": {"MOV", "MOVNTI"}, "Movx T": {"MOVSX", "MOVSXD"}, "Movx F": {"MOVZX"},
    "Cbw": {"CBW", "CWDE", "CDQE"}, "Cwd": {"CWD", "CDQ", "CQO"}, "Lea": {"LEA"},
    "Not": {"NOT"}, "Neg": {"NEG"}, "Inc": {"INC"}, "Dec": {"DEC"},
    "Shift SHL": {"SHL"}, "Shift SHR": {"SHR"}, "Shift SAR": {"SAR"},
    "Rotate ROL": {"ROL"}, "Rotate ROR": {"ROR"}, "Rotate RCL": {"RCL"},
    "Rotate RCR": {"RCR"}, "Imul": {"IMUL"},
    "MulWide T": {"IMUL"}, "MulWide F": {"MUL"}, "Div T": {"IDIV"}, "Div F": {"DIV"},
    "ShiftDouble T": {"SHLD"}, "ShiftDouble F": {"SHRD"}, "Bswap": {"BSWAP"},
    "Adx F": {"ADCX"}, "Adx T": {"ADOX"}, "Movbe": {"MOVBE"},
    "Crc32": {"CRC32"}, "BitCount TZCNT": {"TZCNT"}, "BitCount LZCNT": {"LZCNT"},
    "BitCount POPCNT": {"POPCNT"}, "Mulx": {"MULX"}, "Rorx": {"RORX"},
    "ShiftX SHL": {"SHLX"}, "ShiftX SHR": {"SHRX"}, "ShiftX SAR": {"SARX"},
    "Andn": {"ANDN"}, "Bzhi": {"BZHI"}, "Bls BLSR": {"BLSR"}, "Bls BLSI": {"BLSI"},
    "Bls BLSMSK": {"BLSMSK"}, "Pdep PDEP": {"PDEP"}, "Pdep PEXT": {"PEXT"},
    "Bextr": {"BEXTR"}, "Push": {"PUSH"}, "PushImm": {"PUSH"}, "Pop": {"POP"},
    "Pushf": {"PUSHF", "PUSHFQ"}, "Popf": {"POPF", "POPFQ"}, "Lahf": {"LAHF"},
    "Sahf": {"SAHF"}, "Call": {"CALL_NEAR"}, "CallInd": {"CALL_NEAR"}, "Jmp": {"JMP"},
    "JmpInd": {"JMP"}, "Ret": {"RET_NEAR"}, "Leave": {"LEAVE"}, "Enter": {"ENTER"},
    "Xchg": {"XCHG"}, "Xadd": {"XADD"}, "Cmpxchg": {"CMPXCHG"},
    "Cmpxchg2 F": {"CMPXCHG8B"}, "Cmpxchg2 T": {"CMPXCHG16B"}, "BitScan F": {"BSF"},
    "BitScan T": {"BSR"}, "Xlat": {"XLAT"},
    "PauseRexB": {"PAUSE"},
    "Nop": {"NOP", "PAUSE", "ENDBR64", "ENDBR32", "PREFETCHNTA", "PREFETCHT0", "PREFETCHT1",
            "PREFETCHT2", "PREFETCHRST2", "PREFETCHIT0", "PREFETCHIT1", "LFENCE", "MFENCE", "SFENCE"},
    "VecLoad": {"MOVUPS", "MOVUPD", "MOVAPS", "MOVAPD", "MOVDQU", "MOVDQA", "LDDQU", "MOVNTDQA"},
    "VecStore": {"MOVUPS", "MOVUPD", "MOVAPS", "MOVAPD", "MOVDQU", "MOVDQA", "MOVNTPS", "MOVNTPD",
                 "MOVNTDQ"},
    "VecMov": {"MOVUPS", "MOVUPD", "MOVAPS", "MOVAPD", "MOVDQA", "MOVDQU"}, "Ptest": {"PTEST"},
    "Ldmxcsr": {"LDMXCSR"}, "Stmxcsr": {"STMXCSR"},
    "ReadSegBase FS": {"RDFSBASE"}, "ReadSegBase GS": {"RDGSBASE"},
    "WriteSegBase FS": {"WRFSBASE"}, "WriteSegBase GS": {"WRGSBASE"},
    **{f"FpBinary {fmt} FpMin": {f"MIN{fmt}"} for fmt in ("PS", "PD", "SS", "SD")},
    **{f"FpBinary {fmt} FpMax": {f"MAX{fmt}"} for fmt in ("PS", "PD", "SS", "SD")},
    "FpBinary PS FpCmp": {"CMPPS"}, "FpBinary PD FpCmp": {"CMPPD"},
    "FpBinary SS FpCmp": {"CMPSS"}, "FpBinary SD FpCmp": {"CMPSD_XMM"},
    **{f"ScalarSD {op}": {op.upper()} for op in ("AddSD", "SubSD", "MulSD", "DivSD", "SqrtSD")},
    "CvtSI2SD": {"CVTSI2SD"}, "CvtSD2SI F": {"CVTSD2SI"}, "CvtSD2SI T": {"CVTTSD2SI"},
    "CvtDQ2PD": {"CVTDQ2PD"}, "CvtPD2DQ T": {"CVTTPD2DQ"}, "CvtPD2DQ F": {"CVTPD2DQ"},
    **{f"FpArithmetic {fmt} FpArith {op}SD": {f"{op.upper()}{fmt}"}
       for fmt in ("SS", "PS", "PD") for op in ("Add", "Sub", "Mul", "Div", "Sqrt")},
    **{f"FpArithmetic {fmt} FpAddSub": {f"ADDSUB{fmt}"} for fmt in ("PS", "PD")},
    **{f"FpArithmetic {fmt} FpHorizontal F": {f"HADD{fmt}"} for fmt in ("PS", "PD")},
    **{f"FpArithmetic {fmt} FpHorizontal T": {f"HSUB{fmt}"} for fmt in ("PS", "PD")},
    **{f"FpArithmetic {fmt} FpDot": {f"DP{fmt}"} for fmt in ("PS", "PD")},
    **{f"FpArithmetic {fmt} FpRound": {f"ROUND{fmt}"} for fmt in ("SS", "SD", "PS", "PD")},
    **{f"FpApprox {op} {scalar}": {f"{op.upper()}{fmt}"}
       for op in ("Rcp", "Rsqrt") for scalar, fmt in (("T", "SS"), ("F", "PS"))},
    **{f"FpConvert Cvt{op}": {f"CVT{op}"} for op in ("PS2PD", "PD2PS", "SS2SD", "SD2SS", "DQ2PS")},
    "FpConvert CvtPS2DQ F": {"CVTPS2DQ"}, "FpConvert CvtPS2DQ T": {"CVTTPS2DQ"},
    "CvtSI2SS": {"CVTSI2SS"}, "CvtSS2SI F": {"CVTSS2SI"}, "CvtSS2SI T": {"CVTTSS2SI"},
    "Comis F T": {"COMISS"}, "Comis T T": {"COMISD"},
    "Comis F F": {"UCOMISS"}, "Comis T F": {"UCOMISD"},
    "Pcmpstr S32 T": {"PCMPESTRI"}, "Pcmpstr S64 T": {"PCMPESTRI64"},
    "Pcmpstr S32 F": {"PCMPESTRM"}, "Pcmpstr S64 F": {"PCMPESTRM64"},
    "Pcmpstr NONE T": {"PCMPISTRI", "PCMPISTRI64"}, "Pcmpstr NONE F": {"PCMPISTRM"},
    "AesRound AESENC": {"AESENC"}, "AesRound AESENCLAST": {"AESENCLAST"},
    "AesRound AESDEC": {"AESDEC"}, "AesRound AESDECLAST": {"AESDECLAST"},
    # Keyed by their lane size.
    "Pinsr S8": {"PINSRB"}, "Pinsr S16": {"PINSRW"}, "Pinsr S32": {"PINSRD"},
    "Pinsr S64": {"PINSRQ", "MOVLPS", "MOVLPD", "MOVHPS", "MOVHPD"},
    "Vzeroupper": {"VZEROUPPER"}, "Vzeroall": {"VZEROALL"},
    "VPerm2": {"VPERM2F128", "VPERM2I128"}, "VPerm32": {"VPERMD", "VPERMPS"},
    "VPerm64": {"VPERMQ", "VPERMPD"}, "VBroadcast128": {"VBROADCASTF128", "VBROADCASTI128"},
    "VInsert128": {"VINSERTF128", "VINSERTI128"}, "VExtract128": {"VEXTRACTF128", "VEXTRACTI128"},
    "VPblendd": {"VPBLENDD"},
    "Pextr S8": {"PEXTRB"}, "Pextr S16": {"PEXTRW", "PEXTRW_SSE4"},
    "Pextr S32": {"PEXTRD", "MOVD", "MOVSS", "EXTRACTPS"},
    "Pextr S64": {"PEXTRQ", "MOVQ", "MOVSD_XMM", "MOVLPS", "MOVLPD", "MOVHPS", "MOVHPD"},
    "MovdXmm S32": {"MOVD", "MOVSS"}, "MovdXmm S64": {"MOVQ", "MOVSD_XMM"},
    "Movmsk S8": {"PMOVMSKB"}, "Movmsk S32": {"MOVMSKPS"}, "Movmsk S64": {"MOVMSKPD"},
    "Pblendvb S8": {"PBLENDVB"}, "Pblendvb S32": {"BLENDVPS"}, "Pblendvb S64": {"BLENDVPD"}, "Maskmov": {"MASKMOVDQU"},
    # Constructors the decoder had before tier 1, for measuring older commits.
    "MovImm64": {"MOV"}, "Movzx": {"MOVZX"}, "Movsx": {"MOVSX"}, "Movsxd": {"MOVSXD"},
    "Cdqe": {"CDQE"}, "Cqo": {"CQO"}, "Dec64": {"DEC"}, "MovbeLoad": {"MOVBE"},
    "MovbeStore": {"MOVBE"}, "JmpReg": {"JMP"}, "Rotate T": {"ROL"}, "Rotate F": {"ROR"},
    # and before tier 2, and before their lane sizes.
    "Pinsr": {"PINSRW", "PINSRD", "PINSRQ"}, "Pextr": {"PEXTRW", "PEXTRD", "PEXTRQ", "MOVD", "MOVQ"},
    "MovdXmm": {"MOVD", "MOVQ"}, "Movmsk": {"PMOVMSKB"}, "Pblendvb": {"PBLENDVB"},
    "Pcmpd T": {"PCMPGTD"}, "Pcmpd F": {"PCMPEQD"},
    "Pwiden": {"PMOVSXBD", "PMOVZXBD", "PMOVSXDQ", "PMOVZXDQ", "PMOVSXBW", "PMOVZXBW"},
    "Pshufd": {"PSHUFD"}, "Pshufw T": {"PSHUFHW"}, "Pshufw F": {"PSHUFLW"}, "Pshufb": {"PSHUFB"},
    "Pshift T": {"PSLLD", "PSLLQ"}, "Pshift F": {"PSRLD", "PSRLQ"}, "Psrad": {"PSRAD"},
    "Pshiftdq T": {"PSLLDQ"}, "Pshiftdq F": {"PSRLDQ"}, "PxorMem": {"PXOR"}, "AesImc": {"AESIMC"},
    "Pclmul": {"PCLMULQDQ"}, "AesKeygen": {"AESKEYGENASSIST"}, "Palignr": {"PALIGNR"},
    "Pinsrq": {"PINSRQ"}, "Pextrq": {"PEXTRQ"}, "Punpcklqdq": {"PUNPCKLQDQ"},
    "Pmovmskb": {"PMOVMSKB"}, "Movd": {"MOVD", "MOVQ"}, "MovqXmm": {"MOVQ"},
    "Pinsrd": {"PINSRD"}, "Pextrd": {"PEXTRD"},
}
for _op in ("Add", "Mul", "Sub", "SubR", "Div", "DivR"):
    _mnemonic = f"F{_op.upper()}"
    HOL_FORMS[f"X87ArithMem F80{_op}"] = {_mnemonic}
    HOL_FORMS[f"X87ArithInt F80{_op}"] = {f"FI{_op.upper()}"}
    for _form in ("X87ToTop", "X87ToStack", "X87ToStackPop"):
        HOL_FORMS[f"X87Arith F80{_op} {_form}"] = {
            _mnemonic + ("P" if _form == "X87ToStackPop" else "")
        }

for _name, _quiet, _integer_flags, _pops in (
    ("FCOM", "F", "F", 0), ("FCOMP", "F", "F", 1), ("FCOMPP", "F", "F", 2),
    ("FUCOM", "T", "F", 0), ("FUCOMP", "T", "F", 1), ("FUCOMPP", "T", "F", 2),
    ("FCOMI", "F", "T", 0), ("FCOMIP", "F", "T", 1),
    ("FUCOMI", "T", "T", 0), ("FUCOMIP", "T", "T", 1),
):
    HOL_FORMS[f"X87Compare {_quiet} {_integer_flags} {_pops}"] = {_name}
for _wide in ("F", "T"):
    for _pop, _suffix in (("F", ""), ("T", "P")):
        HOL_FORMS[f"X87CompareMem {_wide} {_pop}"] = {f"FCOM{_suffix}"}
        HOL_FORMS[f"X87StoreFloat {_wide} {_pop}"] = {f"FST{_suffix}"}
for _size in ("S16", "S32"):
    HOL_FORMS[f"X87CompareInt {_size} F"] = {"FICOM"}
    HOL_FORMS[f"X87CompareInt {_size} T"] = {"FICOMP"}
for _constant, _suffix in (("One", "1"), ("L2T", "L2T"), ("L2E", "L2E"), ("Pi", "PI"),
                            ("Lg2", "LG2"), ("Ln2", "LN2"), ("Zero", "Z")):
    HOL_FORMS[f"X87LoadConst X87{_constant}"] = {f"FLD{_suffix}"}

for _cc, _suffix in ((2, "B"), (3, "NB"), (4, "E"), (5, "NE"), (6, "BE"), (7, "NBE"),
                     (10, "U"), (11, "NU")):
    HOL_FORMS[f"X87Cmov {_cc}w"] = {f"FCMOV{_suffix}"}

for _b in BINOPS:
    HOL_FORMS[f"Binop {_b}"] = HOL_FORMS[f"BinopImm {_b}"] = {_b}
for _n, _c in enumerate(CONDITIONS):
    HOL_FORMS[f"Jcc {_n}w"] = {f"J{_c}"}
    HOL_FORMS[f"Cmov {_n}w"] = {f"CMOV{_c}"}
    HOL_FORMS[f"Setcc {_n}w"] = {f"SET{_c}"}

for _o in BT_OPS:
    HOL_FORMS[f"Bt {_o}"] = HOL_FORMS[f"BtImm {_o}"] = {_o}
for _o in FLAG_OPS:
    HOL_FORMS[f"FlagOp {_o}"] = {_o}
for _o in LOOPS:
    HOL_FORMS[f"Loop {_o}"] = HOL_FORMS[f"Loop F {_o}"] = {_o}
    HOL_FORMS[f"Loop T {_o}"] = {"JECXZ" if _o == "JRCXZ" else _o}  # 32-bit address size
for _o in STRING_OPS:
    for _size, _w in zip(("S8", "S16", "S32", "S64"), "BWDQ"):
        for _rep, _r in (("NoRep", ""), ("RepE", "REP_" if _o in ("MOVS", "STOS", "LODS")
                                         else "REPE_"), ("RepNE", "REPNE_")):
            HOL_FORMS[f"StringOp {_o} {_size} {_rep}"] = {f"{_r}{_o}{_w}"}
for _p in PBINOPS:
    HOL_FORMS[f"Pbinop {_p}"] = PBINOP_CLASSES.get(_p, {_p})
    HOL_FORMS[f"PshiftImm {_p}"] = {_p}
    HOL_FORMS[f"MmxPacked {_p}"] = {_p}
    HOL_FORMS[f"MmxShift {_p}"] = {_p}
for _p in PIMMS:
    HOL_FORMS[f"PbinopImm {_p}"] = {_p}


def vex_classes(classes: set[str]) -> set[str]:
    return {f"V{iclass.removesuffix('_XMM').removesuffix('_SSE4')}" for iclass in classes}


for _v in ("V128", "V256"):
    for _p in PBINOPS:
        HOL_FORMS[f"VPbinop {_v} {_p}"] = vex_classes(HOL_FORMS[f"Pbinop {_p}"])
    for _p in PIMMS:
        HOL_FORMS[f"VPbinopImm {_v} {_p}"] = {f"V{_p}"}
    for _sh in ("Srlw", "Srld", "Srlq", "Sraw", "Srad", "Sllw", "Slld", "Sllq", "Srldq", "Slldq"):
        HOL_FORMS[f"VPshiftImm {_v} {_sh}"] = {f"VP{_sh.upper()}"}
    for _sz in ("S8", "S32", "S64"):
        HOL_FORMS[f"VBlendv {_v} {_sz}"] = vex_classes(HOL_FORMS[f"Pblendvb {_sz}"])
    for _width, _suffix in (("D", "PS"), ("Q", "PD")):
        HOL_FORMS[f"VPermil {_v} Permil{_width}"] = {f"VPERMIL{_suffix}"}
        HOL_FORMS[f"VPermilImm {_v} Permil{_width}"] = {f"VPERMIL{_suffix}"}
        HOL_FORMS[f"VTest {_v} Test{_width}"] = {f"VTEST{_suffix}"}
        for _access in ("Load", "Store"):
            HOL_FORMS[f"VMask{_access} {_v} Mask{_width}"] = {f"VMASKMOV{_suffix}", f"VPMASKMOV{_width}"}
    for _width, _classes in (("B", {"VPBROADCASTB"}), ("W", {"VPBROADCASTW"}),
                             ("D", {"VPBROADCASTD", "VBROADCASTSS"}), ("Q", {"VPBROADCASTQ", "VBROADCASTSD"})):
        HOL_FORMS[f"VBroadcast {_v} Broadcast{_width}"] = _classes
    for _shift, _iclass in (("ShlvD", "VPSLLVD"), ("ShlvQ", "VPSLLVQ"), ("ShrvD", "VPSRLVD"),
                            ("ShrvQ", "VPSRLVQ"), ("SarvD", "VPSRAVD")):
        HOL_FORMS[f"VShiftVar {_v} {_shift}"] = {_iclass}
for _sz in ("S8", "S32", "S64"):
    HOL_FORMS[f"VMovmsk {_sz}"] = vex_classes(HOL_FORMS[f"Movmsk {_sz}"])
    HOL_FORMS[f"Movmsk {_sz}"] |= HOL_FORMS[f"VMovmsk {_sz}"]
for _op in ("AESENC", "AESENCLAST", "AESDEC", "AESDECLAST"):
    for _vl in ("V128", "V256"):
        HOL_FORMS[f"VAesRound {_vl} {_op}"] = {f"V{_op}"}
for _op in ("SHA1NEXTE", "SHA1MSG1", "SHA1MSG2", "SHA1RNDS4", "SHA256MSG1",
            "SHA256MSG2", "SHA256RNDS2"):
    HOL_FORMS[f"Sha {_op}"] = {_op}
for _op in ("GF2P8MULB", "GF2P8AFFINEQB", "GF2P8AFFINEINVQB"):
    HOL_FORMS[f"Gfni {_op}"] = {_op}
    for _vl in ("V128", "V256"):
        HOL_FORMS[f"VGfni {_vl} {_op}"] = {f"V{_op}"}
for _op in ("VPDPBUSD", "VPDPBUSDS", "VPDPWSSD", "VPDPWSSDS"):
    for _vl in ("V128", "V256"):
        HOL_FORMS[f"Vnni {_vl} {_op}"] = {_op}
for _widths, _fp in (("DD", "DPS"), ("DQ", "DPD"), ("QD", "QPS"), ("QQ", "QPD")):
    for _length in (128, 256):
        HOL_FORMS[f"VGather Gather{_widths}{_length}"] = {f"VGATHER{_fp}", f"VPGATHER{_widths}"}
for _key in ("VecLoad", "VecStore", "VecMov", "Ptest", "MovdXmm S32", "MovdXmm S64",
             "Pinsr S8", "Pinsr S16", "Pinsr S32", "Pinsr S64"):
    HOL_FORMS[f"V{_key}"] = vex_classes(HOL_FORMS[_key])
HOL_FORMS["VMaskmovdqu"] = {"VMASKMOVDQU"}
for _sz in ("S8", "S16", "S32", "S64"):
    HOL_FORMS[f"Pextr {_sz}"] |= vex_classes(HOL_FORMS[f"Pextr {_sz}"])
for _length, _legacy in (("VImplicit", "NONE"), ("VExplicit32", "S32"), ("VExplicit64", "S64")):
    for _index in ("T", "F"):
        HOL_FORMS[f"VPcmpstr {_length} {_index}"] = vex_classes(HOL_FORMS[f"Pcmpstr {_legacy} {_index}"])

for _key in ("Ldmxcsr", "Stmxcsr", "Comis F T", "Comis T T", "Comis F F", "Comis T F"):
    HOL_FORMS[_key] |= vex_classes(HOL_FORMS[_key])
for _fmt in ("VPs128", "VPs256", "VPd128", "VPd256", "VSs", "VSd"):
    _suffix = _fmt[1:3].upper()
    for _op in ("Add", "Sub", "Mul", "Div", "Sqrt"):
        HOL_FORMS[f"VFpArith {_fmt} {_op}SD"] = {f"V{_op.upper()}{_suffix}"}
    for _op in ("Min", "Max"):
        HOL_FORMS[f"VFpMinMax {_fmt} V{_op}"] = {f"V{_op.upper()}{_suffix}"}
    HOL_FORMS[f"VFpCmp {_fmt}"] = {f"VCMP{_suffix}"}
    HOL_FORMS[f"VFpRound {_fmt}"] = {f"VROUND{_suffix}"}
for _fmt, _suffix in (("VDotPs128", "PS"), ("VDotPs256", "PS"), ("VDotPd128", "PD")):
    HOL_FORMS[f"VFpDot {_fmt}"] = {f"VDP{_suffix}"}
for _fmt, _suffix in (("VApproxPs128", "PS"), ("VApproxPs256", "PS"), ("VApproxSs", "SS")):
    for _op in ("Rcp", "Rsqrt"):
        HOL_FORMS[f"VFpApprox {_fmt} {_op}"] = {f"V{_op.upper()}{_suffix}"}
for _v in ("V128", "V256"):
    for _wide, _fmt in (("F", "PS"), ("T", "PD")):
        for _op in ("AddSub", "Hadd", "Hsub"):
            HOL_FORMS[f"VFpHorizontal {_v} {_wide} V{_op}"] = {f"V{_op.upper()}{_fmt}"}
    for _op in ("PS2PD", "PD2PS", "DQ2PS", "DQ2PD", "PS2DQ", "TPS2DQ", "PD2DQ", "TPD2DQ"):
        HOL_FORMS[f"VFpConvert {_v} VCvt{_op}"] = {f"VCVT{_op}"}
HOL_FORMS["VCvtPH2PS"] = {"VCVTPH2PS"}
HOL_FORMS["VCvtPS2PH"] = {"VCVTPS2PH"}
HOL_FORMS["VFpConvertScalar T"] = {"VCVTSS2SD"}
HOL_FORMS["VFpConvertScalar F"] = {"VCVTSD2SS"}
for _order in (132, 213, 231):
    for _op, _mnemonic in (("Add", "FMADD"), ("Sub", "FMSUB"), ("NegAdd", "FNMADD"),
                           ("NegSub", "FNMSUB"), ("AddSub", "FMADDSUB"), ("SubAdd", "FMSUBADD")):
        for _wide, _fmt in (("F", "S"), ("T", "D")):
            for _v in ("V128", "V256"):
                HOL_FORMS[f"VFmaPacked {_v} {_wide} Fma{_op} Fma{_order}"] = {f"V{_mnemonic}{_order}P{_fmt}"}
            if _op not in ("AddSub", "SubAdd"):
                HOL_FORMS[f"VFmaScalar {_wide} FmaScalar{_op} Fma{_order}"] = {f"V{_mnemonic}{_order}S{_fmt}"}
for _wide, _fmt in (("F", "SS"), ("T", "SD")):
    HOL_FORMS[f"VCvtSI2Fp {_wide}"] = {f"VCVTSI2{_fmt}"}
    for _int64 in ("F", "T"):
        for _truncate, _t in (("F", ""), ("T", "T")):
            HOL_FORMS[f"VCvtFp2SI {_wide} {_int64} {_truncate}"] = {f"VCVT{_t}{_fmt}2SI"}


HOL_KEY_WORDS = {
    constructor: count
    for count, names in (
        (2, "X87ArithMem X87ArithInt X87StoreInt CvtPi2Xmm ScalarSD CvtSD2SI CvtSS2SI "
            "CvtPD2DQ ReadSegBase WriteSegBase VFpCmp VFpRound VFpDot VFpConvertScalar VCvtSI2Fp VMovmsk"),
        (3, "X87Arith X87CompareMem X87CompareInt X87StoreFloat X87SaveEnv X87RestoreEnv CvtXmm2Pi "
            "VAesRound VGfni Vnni "
            "VPbinop VPbinopImm VPshiftImm VBlendv VPcmpstr VPermil VPermilImm "
            "VBroadcast VShiftVar VTest VMaskLoad VMaskStore VFpArith VFpMinMax VFpApprox VFpConvert"),
        (4, "X87Compare StringOp VFpHorizontal VCvtFp2SI VFmaScalar"),
        (5, "VFmaPacked"),
    )
    for constructor in names.split()
}


def hol_classes(instruction: str) -> set[str]:
    # VEX opmask instructions also occur in the original prefix sweep.
    if instruction.startswith("EVEX "):
        return {instruction.split()[1].upper()}
    return HOL_FORMS.get(hol_key(instruction), set())


def hol_key(instruction: str) -> str:
    words = instruction.split()
    if words[0] == "SimdExt":
        words = words[1:]
        words[0] = words[0].removeprefix("(")
    if words[0] == "Loop" and words[1] in ("T", "F"):  # the address size, then the kind
        return " ".join(words[:3])
    count = HOL_KEY_WORDS.get(words[0])
    if count is not None:
        return " ".join(words[:count])
    if words[0] == "FpArithmetic":
        op = words[2].lstrip("(")
        arity = 4 if op in ("FpArith", "FpHorizontal") else 3
        return " ".join(word.strip("()") for word in words[:arity])
    if words[0] == "FpConvert":
        arity = 3 if words[1] == "(CvtPS2DQ" else 2
        return " ".join(word.strip("()") for word in words[:arity])
    if words[0] in ("FpBinary", "FpApprox", "Comis"):
        return " ".join((words[0], words[1], words[2].lstrip("(")))
    if words[0] == "Pcmpstr":  # the length registers (NONE: implicit), then the index form
        explicit = words[1] != "NONE"
        return f"Pcmpstr {words[2].rstrip(')') if explicit else 'NONE'} {words[3 if explicit else 2]}"
    if words[0] in KEYED or words[0] in SIZED and words[1] in ("S8", "S16", "S32", "S64"):
        return " ".join(words[:2])
    return words[0]


# ---------------------------------------------------------------------------
# The encoding space.

ESCAPES = {0x0F, 0xC4, 0xC5}
LEGACY = {0x66, 0x67, 0xF2, 0xF3, 0xF0, 0x2E, 0x3E, 0x26, 0x36, 0x64, 0x65}
# Every order of at most one each of 66, F2 or F3, and a null segment
# override; 67 alone and after 66 or F3; a REX byte before a legacy prefix,
# which the CPU ignores; and the prefixes of the rows below alone.
PREFIX_SETS = [list(order)
               for choice in itertools.product([None, 0x66], [None, 0xF2, 0xF3],
                                               [None, 0x2E, 0x3E, 0x26, 0x36])
               for order in itertools.permutations(b for b in choice if b is not None)]
PREFIX_SETS += [[0x67], [0x66, 0x67], [0xF3, 0x67], [0x48, 0x66], [0x44, 0xF2], [0x41, 0xF3], [0x4C, 0x2E],
                [0x48, 0x67], [0xF0], [0x64], [0x65]]
REXES = [None, *range(0x40, 0x50)]
# A word's row: the prefixes that keep it from counting towards its iform.
ROWS = {0xF0: "LOCK", 0x64: "FS/GS segment", 0x65: "FS/GS segment", 0xD5: "REX2 (APX)"}
BEFORE_VEX = "REX, 66, F2 or F3 before VEX"
# Prefix orders swept before VEX words: segment and 67 prefixes are allowed
# there, REX, 66, F2, F3 and LOCK make the word #UD.
VEX_PREFIXES = [[0x2E], [0x67], [0x2E, 0x67], [0x40], [0x48], [0x66], [0xF2], [0xF3], [0xF0],
                [0x40, 0x2E], [0x2E, 0x40], [0x2E, 0x66]]


def heads() -> list[bytes]:
    """Every encoding up to the byte the sweep varies (ModRM for most opcodes)."""
    out = []
    for prefixes in PREFIX_SETS:
        for rex in REXES:
            pre = bytes(prefixes + ([rex] if rex is not None else []))
            for op in range(256):
                if op not in LEGACY and op not in ESCAPES and op & 0xF0 != 0x40:
                    out.append(pre + bytes([op]))
            for escape in (b"\x0f", b"\x0f\x38", b"\x0f\x3a"):
                for op in range(256):
                    if escape != b"\x0f" or op not in (0x38, 0x3A):
                        out.append(pre + escape + bytes([op]))
    for prefixes in VEX_PREFIXES:
        for pp in range(4):
            for op in range(256):
                for length in (0, 1):
                    out.append(bytes(prefixes + [0xC5, 0xF8 | length << 2 | pp, op]))
                for mmmmm in (1, 2, 3):
                    for w in (0, 1):
                        out.append(bytes(prefixes + [0xC4, 0xE0 | mmmmm, w << 7 | 0xF << 3 | pp,
                                                     op]))
    for rxb in range(8):
        for vvvv in (0xF, 0x0, 0x5):
            for length in (0, 1):
                for pp in range(4):
                    for op in range(256):
                        if rxb in (7, 0):  # C5 has only VEX.R
                            out.append(bytes([0xC5, rxb >> 2 << 7 | vvvv << 3 | length << 2 | pp,
                                              op]))
                        for mmmmm in (1, 2, 3):
                            for w in (0, 1):
                                out.append(bytes([0xC4, rxb << 5 | mmmmm,
                                                  w << 7 | vvvv << 3 | length << 2 | pp, op]))
    return out


def row_of(word: bytes, iform: Iform) -> str:
    for i, b in enumerate(word):
        if b in ROWS and not (b == 0xF0 and iform.iclass.endswith("_LOCK")):
            return ROWS[b]
        if b in (0xC4, 0xC5):
            return BEFORE_VEX if any(p in (0x66, 0xF2, 0xF3) or p & 0xF0 == 0x40
                                     for p in word[:i]) else ""
        if b not in LEGACY and b & 0xF0 != 0x40:
            return ""
    return ""


# Intel ignores a 66 prefix on near branches in 64-bit mode; AMD truncates
# the target to 16 bits.
NEAR_BRANCHES = {"JMP", "CALL_NEAR", "RET_NEAR", "JRCXZ", "JECXZ", "LOOP", "LOOPE", "LOOPNE"} | {
    f"J{c}" for c in CONDITIONS}


def vendor_defined(iclass: str, word: bytes) -> bool:
    """Whether Intel and AMD CPUs execute the word differently."""
    prefixes = word[:next(i for i, b in enumerate(word) if b not in LEGACY and b & 0xF0 != 0x40)]
    return iclass in NEAR_BRANCHES and 0x66 in prefixes


# ---------------------------------------------------------------------------
# XED.

def xed_kit(cache: Path) -> Path:
    """An installed XED kit at XED_COMMIT, built into cache on first use."""
    kit = cache / f"xed-{XED_COMMIT[:12]}"
    if (kit / "lib" / "libxed.a").exists():
        return kit
    src = Path(tempfile.mkdtemp(prefix="xed-src-", dir=cache))
    for name, commit in (("xed", XED_COMMIT), ("mbuild", MBUILD_COMMIT)):
        repo = src / name
        repo.mkdir()
        for cmd in (["init", "-q"], ["fetch", "-q", "--depth", "1",
                                     f"https://github.com/intelxed/{name}.git", commit],
                    ["checkout", "-q", "FETCH_HEAD"]):
            subprocess.run(["git", "-C", str(repo), *cmd], check=True)
    # Install beside the kit and rename it into place, so that an interrupted
    # or concurrent install never leaves a partial kit at its path.
    staged = Path(tempfile.mkdtemp(prefix="xed-kit-", dir=cache))
    subprocess.run([sys.executable, "mfile.py", f"--jobs={os.cpu_count() or 4}", "--static",
                    f"--install-dir={staged}", "install"], cwd=src / "xed", check=True,
                   stdout=subprocess.DEVNULL)
    shutil.rmtree(src)
    try:
        staged.rename(kit)
    except OSError:
        if not (kit / "lib" / "libxed.a").exists():
            raise
        shutil.rmtree(staged)  # another run installed the kit first
    return kit


def build_probe(kit: Path, out: Path) -> Path:
    probe = out / "xed_probe"
    subprocess.run(["cc", "-O2", f"-I{kit / 'include'}", "-o", str(probe),
                    str(REPO / "tools" / "xed_probe.c"), str(kit / "lib" / "libxed.a")],
                   check=True)
    return probe


@dataclass
class Iform:
    name: str
    iclass: str
    isa_set: str
    tier: str
    why: str
    words: int = 0
    groups: dict[tuple, list[bytes]] = field(default_factory=dict)
    seen: Counter = field(default_factory=Counter)


GROUP_SAMPLES = 4


def sweep(probe: Path, rng: random.Random, iforms: dict[str, Iform]) -> None:
    """Decode the encoding space, keeping a few words per (iform, row, group)."""
    hs = heads()
    tails = [rng.randbytes(14) for _ in hs]
    text = "".join(f"{h.hex()} {t.hex()}\n" for h, t in zip(hs, tails))
    with tempfile.TemporaryFile("w+") as feed:
        feed.write(text)
        feed.seek(0)
        with subprocess.Popen([str(probe), "sweep"], stdin=feed, stdout=subprocess.PIPE,
                              text=True) as proc:
            for line in proc.stdout:
                index, byte, length, name = line.split()
                head = hs[int(index)]
                if int(length) <= len(head) and byte != "00":
                    continue  # the same word as with byte 00
                word = (head + bytes([int(byte, 16)]) + tails[int(index)])[:int(length)]
                iform = iforms[name]
                row = row_of(word, iform)
                iform.words += not row
                group = (row, head[:-1], int(byte, 16) >> 6)
                n = iform.seen[group]
                iform.seen[group] += 1
                kept = iform.groups.setdefault(group, [])
                if len(kept) < GROUP_SAMPLES:
                    kept.append(word)
                elif (k := rng.randrange(n + 1)) < GROUP_SAMPLES:
                    kept[k] = word
    if proc.returncode != 0:
        raise SystemExit(f"xed_probe sweep exited with {proc.returncode}")


def samples(iform: Iform, row: str, count: int, rng: random.Random) -> list[bytes]:
    """Up to count words of iform in row, one group at a time."""
    pools = [list(words) for group, words in iform.groups.items() if group[0] == row]
    rng.shuffle(pools)
    out: list[bytes] = []
    while pools and len(out) < count:
        out += [pool.pop() for pool in pools[:count - len(out)]]
        pools = [pool for pool in pools if pool]
    return out


def rejected_words(probe: Path, rng: random.Random, count: int) -> list[bytes]:
    """Up to count random words of the swept space that XED rejects."""
    hs = heads()
    candidates = [(rng.choice(hs) + rng.randbytes(15))[:15] for _ in range(8 * count)]
    run = subprocess.run([str(probe), "decode"], input="".join(w.hex() + "\n" for w in candidates),
                         capture_output=True, text=True, check=True)
    verdicts = run.stdout.splitlines()
    return [w for w, v in zip(candidates, verdicts) if v.startswith("- ")][:count]


# ---------------------------------------------------------------------------
# HOL4 and llvm-objdump.

HOL_SCRIPT = r"""
val _ = app load ["x86IsaCvTheory", "cv_transLib", "wordsLib"];
open HolKernel boolLib bossLib wordsLib x86IsaTheory x86IsaCvTheory cv_transLib;
val _ = new_theory "x86_coverage";
(* Words arrive as numbers, least significant byte first: cv_eval reads
   numerals faster than byte lists. *)
Definition word_bytes_def:
  word_bytes 0 (n:num) = [] : word8 list ∧
  word_bytes (SUC k) n = n2w (n MOD 256) :: word_bytes k (n DIV 256)
End
Definition x86_decodes_def:
  x86_decodes [] = [] ∧
  x86_decodes (n::ns) = decode (word_bytes 15 n) :: x86_decodes ns
End
val _ = cv_trans word_bytes_def;
val _ = cv_trans x86_decodes_def;
val _ = Globals.linewidth := 1000000;
val words = map (fn s => numSyntax.mk_numeral (Arbnum.fromString s))
  (String.tokens Char.isSpace (TextIO.inputAll (TextIO.openIn "WORDS")));
val out = TextIO.openOut "RESULT";
fun instruction_leaf i =
  case strip_comb i of
    (c, [payload]) =>
      if List.exists (same_const c) [``X87Instr``, ``SseInstr``, ``AvxInstr``]
      then payload else i
  | _ => i;
fun constant t = fst (dest_const t);
val uint = wordsSyntax.uint_of_word;
fun width w =
  case constant w of
    "Evex128" => 128 | "Evex256" => 256 | "Evex512" => 512
  | _ => raise Fail "unknown EVEX width";
fun mask t =
  case strip_comb t of
    (c, [k]) => (uint k, if constant c = "EvexZero" then 1 else 0)
  | _ => (0, 0);
fun evex_raw_disp code len =
  let
    fun bytes n =
      if n = 0 then [] else
        IntInf.toInt (IntInf.mod (n, 256)) :: bytes (IntInf.div (n, 256))
    val encoded = bytes (valOf (IntInf.fromString (Arbnum.toString (numSyntax.dest_numeral code)))) @ [0,0,0,0,0,0]
    fun modrm_index (0x62::_) = 5
      | modrm_index (0xC4::_) = 4
      | modrm_index (0xC5::_) = 3
      | modrm_index (_::rest) = 1 + modrm_index rest
      | modrm_index [] = raise Fail "missing EVEX or VEX prefix"
    val index = modrm_index encoded
    val modrm = List.nth (encoded, index)
    val sib = if modrm mod 8 = 4 then 1 else 0
  in 8 * (len - index - 1 - sib) end;
fun signed_displacement t =
  let val n = valOf (IntInf.fromString (Arbnum.toString (wordsSyntax.dest_word_literal t)))
  in if n < 0x8000000000000000 then IntInf.toString n
     else "-" ^ IntInf.toString (0x10000000000000000 - n) end;
fun gpr bits n =
  if n >= 8 then "r" ^ Int.toString n ^ (if bits = 32 then "d" else "")
  else
    let val stem = List.nth (["ax","cx","dx","bx","sp","bp","si","di"], n)
    in (if bits = 32 then "e" else "r") ^ stem end;
fun evex_address raw size element_bits a =
  let
    fun display a seg bits =
      let
        fun reg t = if optionSyntax.is_some t then gpr bits (uint (optionSyntax.dest_some t)) else "INVALID"
        fun encode base index scale disp = String.concatWith ","
          ["m", seg, base, index, Int.toString scale, signed_displacement disp,
           Int.toString raw, Int.toString bits, Int.toString size, Int.toString element_bits]
      in
        case strip_comb a of
          (c, [sr, off]) => if constant c = "Segment" then display off (constant sr) bits
                            else raise Fail "unknown EVEX segment operand"
        | (c, [v]) =>
            if constant c = "Addr32" then display v seg 32
            else encode (if bits = 32 then "eip" else "rip") "INVALID" 0 v
        | (_, [b,i,sc,d]) => encode (reg b) (reg i) (List.nth ([1,2,4,8], uint sc)) d
        | _ => raise Fail "unknown EVEX memory operand"
      end
  in display a "INVALID" 64 end;
fun opmask_show code len instr =
  let
    fun bits sz =
      case constant sz of
        "S8" => 8 | "S16" => 16 | "S32" => 32 | "S64" => 64
      | _ => raise Fail "unknown opmask width"
    fun suffix sz =
      case constant sz of
        "S8" => "b" | "S16" => "w" | "S32" => "d" | "S64" => "q"
      | _ => raise Fail "unknown opmask suffix"
    fun mask_reg n r = "r,k" ^ Int.toString (uint r) ^ "," ^ Int.toString n
    val k = mask_reg 1
    fun rm sz t =
      let
        val (c,arg) = dest_comb t
        val n = bits sz
        val g = Int.max (32, n)
      in
        case constant c of
          "RmReg" => "r," ^ gpr g (uint arg) ^ "," ^ Int.toString g
        | "RmMem" => evex_address (evex_raw_disp code len) n n arg
        | _ => raise Fail "unknown opmask move operand"
      end
    fun emit name sz args =
      String.concatWith " " ("EVEX" :: (name ^ suffix sz) :: "0 0 0 0 0 0" :: args)
    fun binary bin sz =
      if constant bin = "KUnpack" then
        (case constant sz of "S16" => "kunpckb" | "S32" => "kunpckw" | _ => "kunpckd")
      else String.map Char.toLower (constant bin)
  in
    case strip_comb instr of
      (c, [sz,d,r]) =>
        (case constant c of
           "KMove" => emit "kmov" sz [k d, mask_reg (bits sz) r]
         | "KLoad" => emit "kmov" sz [k d, rm sz r]
         | "KStore" => emit "kmov" sz [rm sz d, k r]
         | "KNot" => emit "knot" sz [k d, k r]
         | _ => raise Fail "unknown opmask instruction")
    | (c, [test,sz,a,b]) => emit (if aconv test T then "kortest" else "ktest") sz [k a, k b]
    | (c, [opn,sz,d,v,r]) =>
        if constant c = "KShift" then
          emit (if aconv opn T then "kshiftl" else "kshiftr") sz [k d, k v, "i," ^ Int.toString (uint r)]
        else emit (binary opn sz) sz [k d, k v, k r]
    | _ => raise Fail "unknown opmask instruction"
  end;
fun evex_show code len instr =
  let
    fun emit name w wide pred rc operands =
      let
        val element = if aconv wide T then 64 else 32
        val (k,z) = mask pred
        val prefix = if w = 128 then "xmm" else if w = 256 then "ymm" else "zmm"
        fun reg r = "r," ^ prefix ^ Int.toString (uint r) ^ "," ^ Int.toString element
        val broadcast = List.exists (fn (tag, _) => tag = "EvexBroadcast") operands
        fun field ("EvexReg", r) = reg r
          | field (kind, addr) =
              evex_address (evex_raw_disp code len) (if kind = "EvexBroadcast" then element else w)
                element addr
        val controls = [w, k, z, if broadcast then w div element else 0, rc, if rc = 0 then 0 else 1]
      in String.concatWith " " ("EVEX" :: name :: map Int.toString controls @ map field operands) end
    fun source t =
      let val (c, arg) = dest_comb t in (constant c, arg) end
    fun add_name fp wide =
      if fp then (if aconv wide T then "vaddpd" else "vaddps")
      else if aconv wide T then "vpaddq" else "vpaddd"
    fun move_name aligned = if aconv aligned T then "vmovdqa32" else "vmovdqu32"
  in
    case strip_comb instr of
      (c, [a,b,d,e,f,g]) =>
        if constant c = "EvexAddER" then
          emit (add_name true a) 512 a b (1 + uint g)
            [("EvexReg",d), ("EvexReg",e), ("EvexReg",f)]
        else
          emit (add_name (constant c = "EvexAddF") b) (width a) b d 0
            [("EvexReg",e), ("EvexReg",f), source g]
    | (c, [w,aligned,pred,d,src]) =>
        if constant c = "EvexMove" orelse constant c = "EvexStore" then
          emit (move_name aligned) (width w) F pred 0
            (if constant c = "EvexMove" then [("EvexReg",d), source src]
             else [("EvexMem",d), ("EvexReg",src)])
        else opmask_show code len instr
    | _ => opmask_show code len instr
  end;
fun show code t =
  case strip_comb t of
    (_, [i, n]) =>
      let
        val len = numSyntax.int_of_term n
        val text = case strip_comb i of
                     (c, [instr]) => if same_const c ``Avx512Instr``
                                    then evex_show code len instr
                                    else term_to_string (instruction_leaf i)
                   | _ => term_to_string i
      in Int.toString len ^ " " ^ text end
  | (c, _) => constant c;
fun chunks [] = ()
  | chunks ws =
      let val (now, later) = (List.take (ws, 256), List.drop (ws, 256))
            handle Subscript => (ws, [])
          val result = cv_eval ``x86_decodes ^(listSyntax.mk_list (now, ``:num``))``
      in ListPair.appEq (fn (code,t) => TextIO.output (out, show code t ^ "\n"))
           (now, fst (listSyntax.dest_list (rhs (concl result))));
         chunks later
      end;
val _ = chunks words;
val _ = TextIO.closeOut out;
"""

WINDOW = 15


@dataclass(frozen=True)
class Reading:
    """A decoder's reading of a word: its length, or None if it rejects it."""
    length: int | None
    text: str


def hol_decodes(words: list[bytes]) -> list[Reading]:
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        padded = (w + b"\xcc" * (WINDOW - len(w)) for w in words)
        (tmp / "words").write_text("".join(f"{int.from_bytes(p, 'little')}\n" for p in padded))
        script = (HOL_SCRIPT.replace("WORDS", str(tmp / "words"))
                  .replace("RESULT", str(tmp / "result")))
        (tmp / "decodes.sml").write_text(script)
        run = subprocess.run(["holbuild", "run", str(tmp / "decodes.sml")], cwd=REPO,
                             stdin=subprocess.DEVNULL, capture_output=True, text=True)
        if run.returncode != 0:
            raise SystemExit("holbuild run failed:\n" + (run.stdout + run.stderr)[-3000:])
        lines = (tmp / "result").read_text().splitlines()
    if len(lines) != len(words):
        raise SystemExit(f"HOL4 returned {len(lines)} results for {len(words)} words")
    readings = []
    for line in lines:
        length, _, text = line.partition(" ")
        readings.append(Reading(int(length), text) if text else Reading(None, line))
    return readings


SLOT = 32
LISTING = re.compile(r"^\s*([0-9a-f]+):\s+(.*)$")


def llvm_decodes(words: list[bytes], llvm: Path | None, *, intel: bool = False) -> list[Reading]:
    """llvm-objdump's reading of each word, padded with INT3 to resynchronize."""
    tool = (lambda name: str(llvm / name)) if llvm else (lambda name: name)
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        (tmp / "words.bin").write_bytes(b"".join(w + b"\xcc" * (SLOT - len(w)) for w in words))
        subprocess.run([tool("llvm-objcopy"), "-I", "binary", "-O", "elf64-x86-64",
                        str(tmp / "words.bin"), str(tmp / "words.o")], check=True)
        syntax = ["--x86-asm-syntax=intel"] if intel else []
        listing = subprocess.run([tool("llvm-objdump"), "-D", "-j", ".data", "--no-show-raw-insn",
                                  *syntax, str(tmp / "words.o")], capture_output=True, text=True,
                                 check=True).stdout
    starts: dict[int, str] = {}
    order: list[int] = []
    for line in listing.splitlines():
        m = LISTING.match(line)
        if m:
            address = int(m[1], 16)
            starts[address] = m[2].strip()
            order.append(address)
    following = dict(zip(order, order[1:] + [len(words) * SLOT]))
    readings = []
    for start in range(0, len(words) * SLOT, SLOT):
        text = starts.get(start)
        if text is None:
            raise SystemExit(f"llvm-objdump does not start an instruction at word {start // SLOT}")
        end = following[start]
        if text == "lock":
            text = starts[end]
            end = following[end]
        readings.append(Reading(None if text == "<unknown>" else end - start, text))
    return readings


# ---------------------------------------------------------------------------

STATES = ("covered", "partial", "missing", "unsampled", "unreached")

# The LOCK forms with opcode 82 are invalid in 64-bit mode.
TIER3_UNREACHABLE = {
    f"{op}_LOCK_MEMb_IMMb_82r{digit}": "82 is invalid in 64-bit mode"
    for digit, op in enumerate(("ADD", "OR", "ADC", "SBB", "AND", "SUB", "XOR"))
}

# Tier-1 and tier-3 iforms absent from the 64-bit Diamond Rapids sweep.
UNREACHABLE = {
    **TIER3_UNREACHABLE,
    **{f"{op}_{form}_IMMb_82r{digit}": "82 is invalid in 64-bit mode"
       for digit, op in enumerate(["ADD", "OR", "ADC", "SBB", "AND", "SUB", "XOR", "CMP"])
       for form in ("GPR8", "MEMb")},
    "INC_GPRv_40": "40..4F are REX prefixes in 64-bit mode",
    "DEC_GPRv_48": "40..4F are REX prefixes in 64-bit mode",
    **{f"{branch}_RELBRz": "16/32-bit displacement outside 64-bit mode (RELBRd there)"
       for branch in ["JMP", "CALL_NEAR"] + [f"J{c}" for c in CONDITIONS]},
    "JCXZ_RELBRb": "16-bit address size, which 64-bit mode lacks",
    "PUSHFD": "32-bit operand size, which 64-bit mode lacks for PUSHF",
    "POPFD": "32-bit operand size, which 64-bit mode lacks for POPF",
    "MOVSX_GPRv_MEMw": "form outside 64-bit mode (GPR16/32/64 forms there)",
    "MOVZX_GPRv_MEMw": "form outside 64-bit mode (GPR16/32/64 forms there)",
    "NOP_MEMv_0F18r4": "Diamond Rapids reports PREFETCHRST2",
    "NOP_MEMv_0F18r6": "Diamond Rapids reports PREFETCHIT1",
    "NOP_MEMv_0F18r7": "Diamond Rapids reports PREFETCHIT0",
}


@dataclass(frozen=True)
class IformReport:
    iform: str
    iclass: str
    isa_set: str
    tier: str
    excluded: str
    words: int
    samples: int
    in_scope: int
    decoded: int
    state: str

    def coverage_gap(self) -> str:
        if self.excluded:
            return f"left out ({self.excluded}), but covered" if self.state == "covered" else ""
        if self.state == "covered":
            return ""
        return f"{self.state}, {self.decoded}/{self.in_scope}, NOT EXPECTED"


def print_stateless_gate(report: list[IformReport]) -> int:
    forms = [form for form in report if form.tier == "C"]
    totals = Counter(form.isa_set for form in forms)
    covered = Counter(form.isa_set for form in forms if form.state == "covered")
    for name in sorted(STATELESS_ISA_SETS):
        print(f"{name}: {covered[name]}/{totals[name]} iforms")
    failures = len(STATELESS_ISA_SETS - totals.keys())
    for form in forms:
        if reason := form.coverage_gap():
            print(f"  {form.iform}: {reason}")
            failures += 1
    return failures


def print_coverage_gates(report: list[IformReport]) -> dict[str, int]:
    gaps = [r for r in report if r.tier == "1" and r.state not in ("covered", "unreached")]
    if gaps:
        print(f"tier 1 iforms not covered: {len(gaps)}")
        for r in gaps:
            print(f"  {r.iform} ({r.state}, {r.decoded}/{r.in_scope})")
    unreached = {r.iform for r in report if r.tier == "1" and r.state == "unreached"}
    print(f"tier 1 iforms unreached: {len(unreached)}")
    for name in sorted(unreached):
        print(f"  {name}: {UNREACHABLE.get(name, 'NOT EXPECTED')}")
    for name in sorted(UNREACHABLE.keys() - TIER3_UNREACHABLE.keys() - unreached):
        print(f"  {name}: expected unreached, but reached")

    failures = {"2": 0, "3": 0, "4": 0}
    for tier in failures:
        forms = [r for r in report if r.tier == tier]
        left_out = Counter(r.excluded for r in forms if r.excluded)
        print(f"tier {tier} iforms left out: " + ", ".join(
            f"{n} {why}" for why, n in sorted(left_out.items())))
        allowed_unreached = TIER3_UNREACHABLE if tier == "3" else {}
        unreached = {r.iform for r in forms if r.state == "unreached"}
        for name, reason in sorted(allowed_unreached.items()):
            if name in unreached:
                print(f"  {name}: {reason}")
            else:
                print(f"  {name}: expected unreached, but reached")
                failures[tier] += 1
        for r in forms:
            if r.iform not in allowed_unreached and (reason := r.coverage_gap()):
                print(f"  {r.iform}: {reason}")
                failures[tier] += 1
    failures["C"] = print_stateless_gate(report)
    return failures


def evex_coverage(probe: Path, llvm: Path | None, json_out: Path | None, *, pinned: bool) -> None:
    start = perf_counter()
    objdump = llvm / "llvm-objdump" if llvm else "llvm-objdump"
    version = subprocess.check_output([str(objdump), "--version"], text=True).splitlines()[1].strip()
    report = run_evex_gate(probe, REPO / "tests", hol_decodes,
                           lambda words: llvm_decodes(words, llvm, intel=True),
                           ENABLED_EVEX_FAMILIES)
    counts = Counter(report.forms.values())
    pin = XED_COMMIT[:12] if pinned else "unverified external kit"
    print(f"x86-64-v4: XED {pin}, {version}, seed {report.seed}")
    print(f"{report.words} words in {sum(report.groups.values())} form/operand groups, "
          f"{counts['enabled']} enabled, {counts['unimplemented']} unimplemented, "
          f"{counts['unreached']} unreached forms")
    print(f"{sum(report.adjudicated.values())} adjudicated differences "
          f"in {len(report.adjudicated)} groups, {perf_counter() - start:.2f}s")
    if json_out:
        json_out.write_text(json.dumps(asdict(report), indent=1) + "\n")
    report.require_pass()


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--xed", type=Path, help="installed XED kit (default: build the pinned one)")
    parser.add_argument("--cache", type=Path,
                        default=Path(os.environ.get("XDG_CACHE_HOME", Path.home() / ".cache"))
                        / "x86-hol", help="where the pinned XED is built")
    parser.add_argument("--llvm", type=Path, help="directory of llvm-objcopy and llvm-objdump")
    parser.add_argument("--samples", type=int, default=64,
                        help="words per tier-1 iform (an eighth of that for the others)")
    parser.add_argument("--rejected", type=int, default=4096,
                        help="random words XED rejects, checked to be rejected by HOL4")
    parser.add_argument("--json", type=Path, help="write the per-iform report here")
    parser.add_argument("--evex", action="store_true", help="run the separate x86-64-v4 gate")
    args = parser.parse_args()

    if args.xed:
        kit = args.xed
    else:
        args.cache = args.cache.resolve()
        args.cache.mkdir(parents=True, exist_ok=True)
        kit = xed_kit(args.cache)
    rng = random.Random(1)
    with tempfile.TemporaryDirectory() as tmp:
        probe = build_probe(kit, Path(tmp))
        if args.evex:
            evex_coverage(probe, args.llvm, args.json, pinned=not args.xed)
            return
        iforms = {}
        for line in subprocess.run([str(probe), "iforms"], capture_output=True, text=True,
                                   check=True).stdout.splitlines():
            name, iclass, isa_set = line.split()
            iforms[name] = Iform(name, iclass, isa_set, *tier_of(name, iclass, isa_set))
        sweep(probe, rng, iforms)
        rejected = rejected_words(probe, rng, args.rejected)

    rows = sorted({"", BEFORE_VEX} | set(ROWS.values()))
    # HOL4 decodes about 150 words a second, so iforms outside tier 1, and
    # the prefix rows, get an eighth of the samples.
    picked = [(iform, row, word) for iform in iforms.values() for row in rows
              for word in samples(iform, row, args.samples if iform.tier == "1" and not row
                                  else max(1, args.samples // 8), rng)]
    picked += [(None, "", word) for word in rejected]
    words = [word for _, _, word in picked]
    hol = hol_decodes(words)
    llvm = llvm_decodes(words, args.llvm)

    per_iform: dict[str, Counter] = defaultdict(Counter)
    per_row: dict[str, Counter] = defaultdict(Counter)
    mismatches = []
    disagreements = []
    for (iform, row, word), h, l in zip(picked, hol, llvm):
        xed_length = len(word) if iform else None
        allowed = hol_classes(h.text) if h.length else set()
        xed_class_matches = iform is not None and iform.iclass.removesuffix("_LOCK") in allowed
        if h.length is not None:
            reasons = [why for why, bad in (
                ("XED rejects", xed_length is None),
                ("llvm-objdump rejects", l.length is None),
                ("XED length", xed_length is not None and h.length != xed_length),
                ("llvm-objdump length", l.length is not None and h.length != l.length),
                ("class", iform is not None and not xed_class_matches),
                ("vendor-defined", iform is not None and vendor_defined(iform.iclass, word)))
                if bad]
            llvm_only = {"llvm-objdump rejects", "llvm-objdump length"}
            if reasons and set(reasons) <= llvm_only:
                disagreements.append({"word": word.hex(), "hol": h.text, "xed": iform and iform.name,
                                      "llvm": l.text})
            elif reasons:
                mismatches.append({"word": word.hex(), "hol": h.text, "length": h.length,
                                   "xed": iform and iform.name, "llvm": l.text,
                                   "reasons": reasons})
        if iform is None:
            continue
        if row:
            per_row[row]["words"] += 1
            per_row[row]["decoded"] += h.length is not None
            continue
        counts = per_iform[iform.name]
        counts["samples"] += 1
        if not vendor_defined(iform.iclass, word):
            counts["in scope"] += 1
            counts["decoded"] += h.length == xed_length and xed_class_matches

    report = []
    for iform in iforms.values():
        c = per_iform[iform.name]
        state = ("unreached" if not iform.words else "unsampled" if not c["in scope"] else "covered" if c["decoded"] == c["in scope"]
                 else "partial" if c["decoded"] else "missing")
        report.append(IformReport(iform.name, iform.iclass, iform.isa_set, iform.tier,
                                  iform.why, iform.words, c["samples"], c["in scope"], c["decoded"], state))

    reached = sum(r.state != "unreached" for r in report)
    xed_commit = None if args.xed else XED_COMMIT
    xed = f"XED @ {xed_commit[:12]}" if xed_commit else f"XED from {args.xed} (unpinned)"
    print(f"{xed}: {reached} of {len(iforms)} iforms reached, "
          f"{len(words)} words decoded by HOL4 and llvm-objdump")
    tiers = {tier: Counter(r.state for r in report if r.tier == tier)
             for tier in ("1", "2", "3", "4", "C", "out")}
    print(f"{'tier':6} {'iforms':>7}" + "".join(f" {s:>9}" for s in STATES))
    for tier, t in tiers.items():
        print(f"{tier:6} {sum(t.values()):7}" + "".join(f" {t[s]:9}" for s in STATES))
    coverage_failures = print_coverage_gates(report)
    for row in rows[1:]:
        print(f"{row if row == BEFORE_VEX else row + ' prefix'}: {per_row[row]['words']} words, "
              f"{per_row[row]['decoded']} decoded by HOL4")
    print(f"words HOL4 decodes that the references reject or read otherwise: {len(mismatches)}")
    for m in mismatches[:20]:
        print(f"  {m['word']} {m['hol']} ({m['length']} bytes): {', '.join(m['reasons'])}; "
              f"XED {m['xed']}, llvm-objdump {m['llvm']}")
    print(f"words XED and HOL4 read alike that llvm-objdump rejects or reads otherwise: "
          f"{len(disagreements)}")
    for d in disagreements[:5]:
        print(f"  {d['word']} {d['hol']}: XED {d['xed']}, llvm-objdump {d['llvm']}")
    if args.json:
        args.json.write_text(json.dumps({"xed_commit": xed_commit,
                                         "tiers": {t: {s: c[s] for s in STATES}
                                                   for t, c in tiers.items()},
                                         "iforms": [asdict(r) for r in report],
                                         "rows": per_row, "mismatches": mismatches,
                                         "reference_disagreements": disagreements},
                                        indent=1) + "\n")
    for tier, failures in coverage_failures.items():
        if failures:
            raise SystemExit(f"{failures} unexpected tier-{tier} iforms")


if __name__ == "__main__":
    main()
