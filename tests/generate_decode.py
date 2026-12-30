#!/usr/bin/env python3
"""Disassemble the decode vectors of cases.py with llvm-objdump and write the
instructions and lengths it reports to x86DecodeCasesScript.sml.

Each single-instruction execution case is given to the decoder as its
15-byte fetch window, padded with int3. The encodings in cases.REJECTED
must be rejected by the model. LLVM must read each as one instruction
of its length, or as one <unknown> for the over-long nop. The model also
rejects the encodings in cases.UNDECODED, which
llvm-objdump reports as <unknown> at their first byte, and every proper
prefix of those in cases.TRUNCATED, each read whole by llvm-objdump as one
instruction, which the model must find truncated. The windows in
cases.REJECTED_EARLY end at the byte that rules a rejected encoding out,
which the model must reject. llvm-objdump's AT&T output is parsed into the
model's instruction syntax; a form outside the slice stops the script.
"""
import argparse
import re
import subprocess
import tempfile
from dataclasses import dataclass, replace
from itertools import chain
from pathlib import Path

from avx_cases import avx_cases, gather_cases
from f16c_cases import f16c_cases
from cases import (
    DECODED,
    REG8,
    REG16,
    REG32,
    REG64,
    REJECTED,
    REJECTED_EARLY,
    TRUNCATED,
    UNDECODED,
    exec_cases,
)
from fp_cases import fp_cases
from mmx_cases import mmx_cases
from generated import check_generated

WINDOW = 15
CONDITIONS = ["o", "no", "b", "ae", "e", "ne", "be", "a", "s", "ns", "p", "np", "l", "ge", "le", "g"]
BINOPS = {"add": "ADD", "or": "OR", "adc": "ADC", "sbb": "SBB", "and": "AND", "sub": "SUB",
          "xor": "XOR", "cmp": "CMP", "test": "TEST"}
UNARY = {"not": "Not", "neg": "Neg", "inc": "Inc", "dec": "Dec"}
SHIFTS = {"shl": "SHL", "shr": "SHR", "sar": "SAR"}
ROTATES = {"rol": "ROL", "ror": "ROR", "rcl": "RCL", "rcr": "RCR"}
BT_OPS = {"bt": "BT", "bts": "BTS", "btr": "BTR", "btc": "BTC"}
VEX_SHIFTS = {"shlx": "SHL", "shrx": "SHR", "sarx": "SAR"}
BLS = {"blsr": "BLSR", "blsi": "BLSI", "blsmsk": "BLSMSK"}
STRING_OPS = {"movs": "MOVS", "cmps": "CMPS", "stos": "STOS", "lods": "LODS", "scas": "SCAS"}
FLAG_OPS = {"clc": "CLC", "stc": "STC", "cmc": "CMC", "cld": "CLD", "std": "STD"}
LOOPS = {"loop": "LOOP", "loope": "LOOPE", "loopne": "LOOPNE", "jrcxz": "JRCXZ", "jecxz": "JRCXZ"}
SIZES = {"b": "S8", "w": "S16", "l": "S32", "q": "S64"}
LEGACY_PREFIXES = {0x66, 0x67, 0xF0, 0xF2, 0xF3, 0x2E, 0x3E, 0x26, 0x36, 0x64, 0x65}
BITS = {"S8": 8, "S16": 16, "S32": 32, "S64": 64}
HIGH = ["ah", "ch", "dh", "bh"]
# The Pbinop ops by mnemonic, the PS and PD forms by the integer op they
# share; MOVQ, MOVSS and MOVSD, also Pbinops, are told apart by their
# operands.
PS_PD = {"andps": "PAND", "andpd": "PAND", "andnps": "PANDN", "andnpd": "PANDN", "orps": "POR",
         "orpd": "POR", "xorps": "PXOR", "xorpd": "PXOR", "unpcklps": "PUNPCKLDQ",
         "unpckhps": "PUNPCKHDQ", "unpcklpd": "PUNPCKLQDQ", "unpckhpd": "PUNPCKHQDQ"}
PBINOPS = {**PS_PD, **{n.lower(): n for n in [
    "PXOR", "PADDD", "PADDQ", "PAND", "POR", "PCMPEQB", "PMULLD", "PMINUD",
    "PMAXUD", "PSUBD", "PSUBQ", "PABSD", "PHADDD", "PCMPGTQ", "PMULUDQ", "PMULDQ",
    "PMINSD", "PMAXSD", "PACKUSDW", "PACKSSDW", "PMADDWD", "PMADDUBSW", "PACKUSWB", "PSADBW",
    "PAVGB", "PAVGW", "PADDUSB", "PSUBUSB", "PHMINPOSUW", "PADDB", "PADDW", "PSUBB",
    "PSUBW", "PADDSB", "PADDSW", "PSUBSB", "PSUBSW", "PADDUSW", "PSUBUSW", "PCMPEQW",
    "PCMPEQD", "PCMPGTB", "PCMPGTW", "PCMPGTD", "PMINUB", "PMAXUB", "PMINSW", "PMAXSW",
    "PANDN", "PMULLW", "PMULHW", "PMULHUW", "PACKSSWB", "PUNPCKLBW", "PUNPCKLWD", "PUNPCKLDQ",
    "PUNPCKLQDQ", "PUNPCKHBW", "PUNPCKHWD", "PUNPCKHDQ", "PUNPCKHQDQ", "PSLLW", "PSLLD", "PSLLQ",
    "PSRLW", "PSRLD", "PSRLQ", "PSRAW", "PSRAD", "PSLLDQ", "PSRLDQ", "PSHUFB",
    "AESIMC", "PMOVSXBW", "PMOVSXBD", "PMOVSXDQ", "PMOVZXBW", "PMOVZXBD", "PMOVZXDQ",
    "MOVHLPS", "MOVLHPS", "MOVDDUP", "MOVSLDUP", "MOVSHDUP", "PABSB", "PABSW", "PSIGNB", "PSIGNW",
    "PSIGND", "PMULHRSW", "PHADDW", "PHADDSW", "PHSUBW", "PHSUBD", "PHSUBSW", "PCMPEQQ", "PMINSB",
    "PMAXSB", "PMINUW", "PMAXUW", "PMOVSXBQ", "PMOVSXWD", "PMOVSXWQ", "PMOVZXBQ", "PMOVZXWD",
    "PMOVZXWQ"]}}
PIMMS = {"pshufd": "PSHUFD", "pshuflw": "PSHUFLW", "pshufhw": "PSHUFHW", "palignr": "PALIGNR",
         "pclmulqdq": "PCLMULQDQ", "aeskeygenassist": "AESKEYGENASSIST", "shufps": "SHUFPS",
         "shufpd": "SHUFPD", "blendps": "BLENDPS", "blendpd": "BLENDPD", "pblendw": "PBLENDW",
         "mpsadbw": "MPSADBW", "insertps": "INSERTPS"}
# The 16-byte moves, and those of them that require alignment.
VECTOR_MOVES = ("movups", "movupd", "movaps", "movapd", "movdqu", "movdqa", "lddqu", "movntps",
                "movntpd", "movntdq", "movntdqa")
ALIGNED_MOVES = ("movaps", "movapd", "movdqa", "movntps", "movntpd", "movntdq", "movntdqa")
BLENDV = {"pblendvb": "S8", "blendvps": "S32", "blendvpd": "S64"}
FP_FORMATS = ("ps", "pd", "ss", "sd")
CMP_PREDICATES = ("eq", "lt", "le", "unord", "neq", "nlt", "nle", "ord")
LANE_SIZES = {"b": "S8", "w": "S16", "d": "S32", "q": "S64"}


@dataclass
class Vector:
    comment: str
    window: bytes
    expected: str  # HOL term of type x86_instr decoded


@dataclass
class Disassembled:
    offset: int
    length: int
    mnemonic: str
    operands: list[str]
    target: int | None  # branch target address
    raw: bytes  # the encoding, for forms LLVM prints alike (LEAVE and ENTER with 66)
    # A 32-bit address size: llvm-objdump prints addr32 where no operand shows
    # it; instruction() also sets it from the operands.
    addr32: bool = False


def register(text: str) -> tuple[int, str]:
    name = text.removeprefix("%")
    for names, size in [(REG64, "S64"), (REG32, "S32"), (REG16, "S16"), (REG8, "S8")]:
        if name in names:
            return names.index(name), size
    raise ValueError(f"unexpected register {text}")


def vector_reg(text: str) -> int:
    match = re.fullmatch(r"%[xy]mm(\d+)", text)
    if not match:
        raise ValueError(f"unexpected vector register {text}")
    return int(match.group(1))


def number(text: str) -> int:
    return int(text.removeprefix("$"), 0)


def signed(value: int, bits: int) -> int:
    """value as a 64-bit word, sign-extended from the low `bits` bits."""
    value &= (1 << bits) - 1
    if value >> (bits - 1):
        value -= 1 << bits
    return value & (1 << 64) - 1


MEMORY = re.compile(r"(%[cdefgs]s:)?(-?0x[0-9a-f]+|-?\d+)?(\((%\w+)?(?:,(%\w+)(?:,(\d))?)?\))?")
A32 = "a32:"  # marks a memory operand under a 32-bit address size


def is_memory(text: str) -> bool:
    match = MEMORY.fullmatch(text.removeprefix(A32))
    return bool(match and (match.group(2) or match.group(3)))


def memory(text: str, *, ignore_segment: bool = False) -> str:
    """The model's address for an AT&T memory operand, marked with A32 under
    a 32-bit address size."""
    a32 = text.startswith(A32)
    match = MEMORY.fullmatch(text.removeprefix(A32))
    if not is_memory(text) or not match:
        raise ValueError(f"unexpected memory operand {text}")
    seg, disp, _, base, index, scale = match.groups()
    if index == ("%eiz" if a32 else "%riz"):
        index = None  # llvm-objdump's name for a SIB byte with no index
    displacement = signed(int(disp, 0) if disp else 0, 32 if a32 else 64)
    if base in ("%rip", "%eip"):
        if (base == "%eip") != a32:
            raise ValueError(f"unexpected address register in {text}")
        address = f"(RipRel 0x{displacement:x}w)"
    else:
        for r in (base, index):
            if r is not None and register(r)[1] != ("S32" if a32 else "S64"):
                raise ValueError(f"unexpected address register in {text}")
        base_term = "NONE" if base is None else f"(SOME {register(base)[0]}w)"
        index_term = "NONE" if index is None else f"(SOME {register(index)[0]}w)"
        log_scale = {None: 0, "1": 0, "2": 1, "4": 2, "8": 3}[scale]
        address = f"(Mem {base_term} {index_term} {log_scale}w 0x{displacement:x}w)"
    if a32:
        address = f"(Addr32 {address})"
    if not ignore_segment and seg in ("%fs:", "%gs:"):
        address = f"(Segment {seg[1:3].upper()} {address})"
    return address


def operand(text: str) -> tuple[str, str | None]:
    """The model's rm term for a register or memory operand, and the
    register's size (None for memory)."""
    if text.removeprefix("%") in HIGH:
        return f"(RmHigh {HIGH.index(text.removeprefix('%'))}w)", "S8"
    if not is_memory(text):
        reg, size = register(text)
        return f"(RmReg {reg}w)", size
    return f"(RmMem {memory(text)})", None


def rm(text: str) -> str:
    return operand(text)[0]


def vector_source(text: str) -> str:
    """The rm term of a vector register or memory operand."""
    return f"(RmReg {vector_reg(text)}w)" if text.startswith(("%xmm", "%ymm")) else f"(RmMem {memory(text)})"


def reg(text: str) -> str:
    return f"{register(text)[0]}w"


def sized(m: str, bases: dict[str, str] | tuple[str, ...]) -> tuple[str, str] | None:
    """The base and size of a mnemonic with an AT&T size suffix."""
    if m[:-1] in bases and m[-1] in SIZES:
        return m[:-1], SIZES[m[-1]]
    return None


def immediate(text: str, size: str) -> str:
    """An immediate held sign-extended to 64 bits from the operand size."""
    return f"0x{signed(number(text), BITS[size]):x}w"


def relative(d: Disassembled) -> str:
    return f"0x{(d.target - d.offset - d.length) & (1 << 64) - 1:x}w"


def address_size_32(d: Disassembled) -> bool:
    """Whether llvm-objdump reads a 32-bit address size: it prints addr32, a
    32-bit address register, EIP or EIZ, or a 4-byte offset of MOV A0..A3 (8
    bytes, and named movabs, otherwise)."""
    registers = [r for o in d.operands if is_memory(o.removeprefix("*"))
                 for r in re.findall(r"%(\w+)", o) if not re.fullmatch(r"[cdefgs]s", r)]
    opcode = d.raw[prefix_length(d.raw)]
    return (d.addr32 or any(r in ("eip", "eiz") or r in REG32 for r in registers)
            or d.mnemonic in ("xlatb", "maskmovdqu", "maskmovq") and 0x67 in d.raw[:prefix_length(d.raw)]
            or 0xA0 <= opcode <= 0xA3 and not d.mnemonic.startswith("movabs"))


def sse_arithmetic_instruction(m: str, ops: list[str]) -> str | None:
    op, form = m[:-2], m[-2:].upper()
    if form in ("PS", "SS") and op in ("rcp", "rsqrt"):
        return f"FpApprox {op.capitalize()} {flag(form == 'SS')} {vector_reg(ops[1])}w {vector_source(ops[0])}"
    if form.lower() in FP_FORMATS and op in ("add", "sub", "mul", "div", "sqrt"):
        arith = f"{op.capitalize()}SD"
        suffix = f"{vector_reg(ops[1])}w {vector_source(ops[0])}"
        return f"ScalarSD {arith} {suffix}" if form == "SD" else f"FpArithmetic {form} (FpArith {arith}) {suffix}"
    if form in ("PS", "PD") and op in ("addsub", "hadd", "hsub"):
        arith = "FpAddSub" if op == "addsub" else f"(FpHorizontal {flag(op == 'hsub')})"
        return f"FpArithmetic {form} {arith} {vector_reg(ops[1])}w {vector_source(ops[0])}"
    if form.lower() in FP_FORMATS and op in ("round", "dp"):
        arith = "FpRound" if op == "round" else "FpDot"
        return (f"FpArithmetic {form} ({arith} 0x{number(ops[0]):x}w) "
                f"{vector_reg(ops[2])}w {vector_source(ops[1])}")
    return sse_conversion_instruction(m, ops)


def sse_conversion_instruction(m: str, ops: list[str]) -> str | None:
    mnemonic = m.rstrip("lq")
    if mnemonic in ("cvtsi2sd", "cvtsi2ss"):
        src, size = operand(ops[0])
        if size is None:
            size = "S64" if m.endswith("q") else "S32"
        return f"CvtSI2{mnemonic[-2:].upper()} {size} {vector_reg(ops[1])}w {src}"
    if mnemonic in ("cvtsd2si", "cvttsd2si", "cvtss2si", "cvttss2si"):
        dst, size = register(ops[1])
        return (f"Cvt{mnemonic[-5:-3].upper()}2SI {flag(m.startswith('cvtt'))} "
                f"{size} {dst}w {vector_source(ops[0])}")
    if m in ("cvtpd2dq", "cvttpd2dq"):
        return f"CvtPD2DQ {flag(m.startswith('cvtt'))} {vector_reg(ops[1])}w {vector_source(ops[0])}"
    if m == "cvtdq2pd":
        return f"CvtDQ2PD {vector_reg(ops[1])}w {vector_source(ops[0])}"
    if m in ("cvtps2dq", "cvttps2dq"):
        return f"FpConvert (CvtPS2DQ {flag(m.startswith('cvtt'))}) {vector_reg(ops[1])}w {vector_source(ops[0])}"
    if m in ("cvtps2pd", "cvtpd2ps", "cvtss2sd", "cvtsd2ss", "cvtdq2ps"):
        return f"FpConvert Cvt{m[3:].upper()} {vector_reg(ops[1])}w {vector_source(ops[0])}"
    return None


def vex_scalar_move(d: Disassembled, m: str) -> str | None:
    ops = d.operands
    if m in ("movss", "movsd") and len(ops) == 2:
        size = "S32" if m == "movss" else "S64"
        if is_memory(ops[0]):
            return f"AvxInstr (VMovdXmm {size} {vector_reg(ops[1])}w {vector_source(ops[0])})"
        return f"SseInstr (Pextr {size} {vector_source(ops[1])} {vector_reg(ops[0])}w 0x0w)"
    if m in ("movlps", "movlpd", "movhps", "movhpd"):
        lane = 1 if m[3] == "h" else 0
        if len(ops) == 3:
            return (f"AvxInstr (VPinsr S64 {vector_reg(ops[2])}w {vector_reg(ops[1])}w "
                    f"{vector_source(ops[0])} 0x{lane}w)")
        return f"SseInstr (Pextr S64 {vector_source(ops[1])} {vector_reg(ops[0])}w 0x{lane}w)"
    if m not in ("movd", "movq"):
        return None
    size = "S32" if m == "movd" else "S64"
    if not ops[1].startswith("%xmm"):
        return f"SseInstr (Pextr {size} {rm(ops[1])} {vector_reg(ops[0])}w 0x0w)"
    vex_start = prefix_length(d.raw)
    vex_last = vex_start + (1 if d.raw[vex_start] == 0xC5 else 2)
    if ops[0].startswith("%xmm") or d.raw[vex_last] & 3 == 2:
        return f"AvxInstr (VPbinop V128 MOVQ {vector_reg(ops[1])}w 0w {vector_source(ops[0])})"
    return f"AvxInstr (VMovdXmm {size} {vector_reg(ops[1])}w {rm(ops[0])})"


def vex_moves(d: Disassembled, m: str, vl: str) -> str | None:
    ops = d.operands
    if m in VECTOR_MOVES:
        aligned = flag(m in ALIGNED_MOVES)
        if is_memory(ops[0]):
            return f"AvxInstr (VVecLoad {vl} {aligned} {vector_reg(ops[1])}w {memory(ops[0])})"
        if is_memory(ops[1]):
            return f"AvxInstr (VVecStore {vl} {aligned} {memory(ops[1])} {vector_reg(ops[0])}w)"
        return f"AvxInstr (VVecMov {vl} {vector_reg(ops[1])}w {vector_reg(ops[0])}w)"
    if m[:-1] in ("pinsr", "pextr") and m[-1] in LANE_SIZES:
        size = LANE_SIZES[m[-1]]
        if m.startswith("pinsr"):
            return (f"AvxInstr (VPinsr {size} {vector_reg(ops[3])}w {vector_reg(ops[2])}w "
                    f"{rm(ops[1])} 0x{number(ops[0]):x}w)")
        return f"SseInstr (Pextr {size} {rm(ops[2])} {vector_reg(ops[1])}w 0x{number(ops[0]):x}w)"
    if m == "extractps":
        return f"SseInstr (Pextr S32 {rm(ops[2])} {vector_reg(ops[1])}w 0x{number(ops[0]):x}w)"
    if m in ("pmovmskb", "movmskps", "movmskpd"):
        size = {"pmovmskb": "S8", "movmskps": "S32", "movmskpd": "S64"}[m]
        args = f"{size} {reg(ops[1])} {vector_reg(ops[0])}w"
        return f"AvxInstr (VMovmsk {args})" if vl == "V256" else f"SseInstr (Movmsk {args})"
    if m == "maskmovdqu":
        offset = memory(f"{A32}(%edi)" if d.addr32 else "(%rdi)")
        segment = implicit_segment_register(d)
        address = f"(Segment {segment} {offset})" if segment else offset
        return f"AvxInstr (VMaskmovdqu {address} {vector_reg(ops[1])}w {vector_reg(ops[0])}w)"
    return vex_scalar_move(d, m)


def vex_lane_immediate(m: str, ops: list[str], vl: str) -> str | None:
    if m in ("extractf128", "extracti128"):
        return f"VExtract128 {vector_source(ops[2])} {vector_reg(ops[1])}w 0x{number(ops[0]):x}w"
    if m in ("perm2f128", "perm2i128", "insertf128", "inserti128", "pblendd"):
        head = ("VPerm2" if m.startswith("perm") else f"VPblendd {vl}" if m == "pblendd" else "VInsert128")
        imm, src, vvvv, dst = ops
        return f"{head} {vector_reg(dst)}w {vector_reg(vvvv)}w {vector_source(src)} 0x{number(imm):x}w"
    if m in ("permq", "permpd"):
        return f"VPerm64 {vector_reg(ops[2])}w {vector_source(ops[1])} 0x{number(ops[0]):x}w"
    if m in ("permilps", "permilpd"):
        width = "PermilD" if m.endswith("ps") else "PermilQ"
        return f"VPermilImm {vl} {width} {vector_reg(ops[2])}w {vector_source(ops[1])} 0x{number(ops[0]):x}w"
    return None


def vex_lanes(m: str, ops: list[str], vl: str) -> str | None:
    if ops and ops[0].startswith("$"):
        return vex_lane_immediate(m, ops, vl)
    if m in ("maskmovps", "maskmovpd", "pmaskmovd", "pmaskmovq"):
        width = "MaskD" if m in ("maskmovps", "pmaskmovd") else "MaskQ"
        mask = f"{vector_reg(ops[1])}w"
        if is_memory(ops[2]):
            return f"VMaskStore {vl} {width} {memory(ops[2])} {mask} {vector_reg(ops[0])}w"
        return f"VMaskLoad {vl} {width} {vector_reg(ops[2])}w {mask} {memory(ops[0])}"
    if m in ("broadcastf128", "broadcasti128"):
        return f"VBroadcast128 {vector_reg(ops[1])}w {memory(ops[0])}"
    widths = {"broadcastss": "D", "broadcastsd": "Q", "pbroadcastb": "B",
              "pbroadcastw": "W", "pbroadcastd": "D", "pbroadcastq": "Q"}
    if m in widths:
        return f"VBroadcast {vl} Broadcast{widths[m]} {vector_reg(ops[1])}w {vector_source(ops[0])}"
    if m in ("testps", "testpd"):
        width = "TestD" if m == "testps" else "TestQ"
        return f"VTest {vl} {width} {vector_reg(ops[1])}w {vector_source(ops[0])}"
    if m in ("permd", "permps"):
        head = "VPerm32"
    elif m in ("permilps", "permilpd"):
        head = f"VPermil {vl} Permil{'D' if m == 'permilps' else 'Q'}"
    elif m in ("psllvd", "psllvq", "psrlvd", "psrlvq", "psravd"):
        shift = {"psllvd": "ShlvD", "psllvq": "ShlvQ", "psrlvd": "ShrvD", "psrlvq": "ShrvQ", "psravd": "SarvD"}
        head = f"VShiftVar {vl} {shift[m]}"
    else:
        return None
    src, vvvv, dst = ops
    return f"{head} {vector_reg(dst)}w {vector_reg(vvvv)}w {vector_source(src)}"


GATHER_SHAPES = {"vgatherdps": "DD", "vgatherdpd": "DQ", "vgatherqps": "QD", "vgatherqpd": "QQ",
                 "vpgatherdd": "DD", "vpgatherdq": "DQ", "vpgatherqd": "QD", "vpgatherqq": "QQ"}


def vex_gather(d: Disassembled, widths: str) -> str:
    mask, src, dst = d.operands
    match = MEMORY.fullmatch(src.removeprefix(A32))
    if not match or match[5] is None:
        raise ValueError(f"expected a VSIB operand, got {src}")
    seg, disp, _, base, index, scale = match.groups()
    base_term = "NONE" if base is None else f"(SOME {register(base)[0]}w)"
    seg_term = {"%fs:": "(SOME FS)", "%gs:": "(SOME GS)"}.get(seg, "NONE")
    log_scale = {None: 0, "1": 0, "2": 1, "4": 2, "8": 3}[scale]
    displacement = signed(int(disp, 0) if disp else 0, 32)
    vl = 256 if any("%ymm" in operand for operand in d.operands) else 128
    addr = (f"vsib_address {base_term} {vector_reg(index)}w {log_scale}w "
            f"0x{displacement:x}w {flag(d.addr32)} {seg_term}")
    return f"VGather Gather{widths}{vl} {vector_reg(dst)}w ({addr}) {vector_reg(mask)}w"


def vex_f16c(m: str, ops: list[str], vl: str) -> str | None:
    if m == "cvtph2ps":
        src, dst = ops
        return f"VCvtPH2PS {vl} {vector_reg(dst)}w {vector_source(src)}"
    if m == "cvtps2ph":
        imm, src, dst = ops
        return f"VCvtPS2PH {vl} {vector_reg(src)}w {vector_source(dst)} 0x{number(imm):x}w"
    return None


def avx_instruction(m: str, ops: list[str], vl: str) -> str:
    if special := vex_f16c(m, ops, vl) or vex_lanes(m, ops, vl):
        return special
    if m in BLENDV:
        mask, src, vvvv, dest = ops
        return (f"VBlendv {vl} {BLENDV[m]} {vector_reg(dest)}w {vector_reg(vvvv)}w "
                f"{vector_source(src)} {vector_reg(mask)}w")
    if m.rstrip("q") in ("pcmpestri", "pcmpestrm", "pcmpistri", "pcmpistrm"):
        lsz = "VImplicit" if "pcmpi" in m else "VExplicit64" if m.endswith("q") else "VExplicit32"
        index = flag(m.rstrip("q").endswith("i"))
        return f"VPcmpstr {lsz} {index} {vector_reg(ops[2])}w {vector_source(ops[1])} 0x{number(ops[0]):x}w"
    if m == "ptest":
        return f"VPtest {vl} {vector_reg(ops[1])}w {vector_source(ops[0])}"
    if m in PIMMS:
        vvvv = vector_reg(ops[2]) if len(ops) == 4 else 0
        return (f"VPbinopImm {vl} {PIMMS[m]} {vector_reg(ops[-1])}w {vvvv}w "
                f"{vector_source(ops[1])} 0x{number(ops[0]):x}w")
    if m in PBINOPS or m in ("movss", "movsd"):
        if ops[0].startswith("$"):
            return (f"VPshiftImm {vl} {m[1:].capitalize()} {vector_reg(ops[2])}w "
                    f"{vector_reg(ops[1])}w 0x{number(ops[0]):x}w")
        vvvv = vector_reg(ops[1]) if len(ops) == 3 else 0
        selector = PBINOPS[m] if m in PBINOPS else m.upper()
        return f"VPbinop {vl} {selector} {vector_reg(ops[-1])}w {vvvv}w {vector_source(ops[0])}"
    raise ValueError(f"unexpected VEX vector instruction v{m} {ops}")


def vex_instruction(d: Disassembled) -> str:
    m, ops = d.mnemonic.removeprefix("v"), d.operands
    if m in ("zeroupper", "zeroall"):
        return f"AvxInstr {d.mnemonic.capitalize()}"
    vl = "V256" if any(op.startswith("%ymm") for op in ops) else "V128"
    if moves := vex_moves(d, m, vl):
        return moves
    if m in ("aesenc", "aesenclast", "aesdec", "aesdeclast"):
        return f"SimdExt (VAesRound {vl} {m.upper()} {vector_reg(ops[2])}w {vector_reg(ops[1])}w {vector_source(ops[0])})"
    return f"AvxInstr ({avx_instruction(m, ops, vl)})"


def instruction(d: Disassembled) -> str:
    """The model's instruction for llvm-objdump's mnemonic and operands."""
    if address_size_32(d):
        mark = lambda o: ("*" + A32 + o[1:] if o.startswith("*") else A32 + o)
        d = replace(d, addr32=True, operands=[mark(o) if is_memory(o.removeprefix("*")) else o
                                              for o in d.operands])
    if d.mnemonic == "fld1":
        return "X87Instr (X87LoadConst X87One)"
    if d.mnemonic in GATHER_SHAPES:
        return f"AvxInstr ({vex_gather(d, GATHER_SHAPES[d.mnemonic])})"
    if d.mnemonic.startswith("v"):
        return vex_instruction(d)
    return legacy_instruction(d)


X87_ARITH = {
    "fadd": "Add", "fmul": "Mul", "fsub": "Sub", "fsubr": "SubR",
    "fdiv": "Div", "fdivr": "DivR",
}
X87_ATT_REVERSE = {"Sub": "SubR", "SubR": "Sub", "Div": "DivR", "DivR": "Div"}

X87_MEMORY = {
    "fldt": "X87Load80", "fstpt": "X87Store80", "fldcw": "X87LoadCW", "fnstcw": "X87StoreCW",
}
X87_STACK = {
    "fld": "X87LoadStack", "fst": "X87StoreStack X87Copy",
    "fstp": "X87StoreStack X87CopyPop", "fxch": "X87Exchange",
    "ffree": "X87Free F", "ffreep": "X87Free T",
}
X87_CONTROL = {
    "fincstp": "X87IncTop", "fdecstp": "X87DecTop", "fninit": "X87Init",
    "fnclex": "X87Clear", "wait": "X87Wait", "fnop": "X87Nop",
}


def mmx_reg(text: str) -> str:
    return f"{text.removeprefix('%mm')}w"


def mmx_operand(text: str) -> str:
    return f"(RmReg {mmx_reg(text)})" if text.startswith("%mm") else rm(text)


def mmx_move(d: Disassembled) -> str:
    src, dst = d.operands
    opcode = d.raw[prefix_length(d.raw) + 1]
    width = "S32" if d.mnemonic == "movd" else "S64"
    if opcode == 0x6E:
        return f"MmxLoad {width} {mmx_reg(dst)} {rm(src)}"
    if opcode == 0x7E:
        return f"MmxStore {width} {rm(dst)} {mmx_reg(src)}"
    if opcode == 0x6F:
        return f"MmxLoadQ {mmx_reg(dst)} {mmx_operand(src)}"
    return f"MmxStoreQ {mmx_operand(dst)} {mmx_reg(src)}"


def mmx_transfer(d: Disassembled) -> str:
    m, ops = d.mnemonic, d.operands
    if m in ("movd", "movq"):
        return mmx_move(d)
    if m == "movntq":
        return f"MmxStoreQ {rm(ops[1])} {mmx_reg(ops[0])}"
    if m == "movdq2q":
        return f"Movdq2q {mmx_reg(ops[1])} {vector_reg(ops[0])}w"
    if m == "movq2dq":
        return f"Movq2dq {vector_reg(ops[1])}w {mmx_reg(ops[0])}"
    if m in ("cvtpi2ps", "cvtpi2pd"):
        return f"CvtPi2Xmm {flag(m.endswith('pd'))} {vector_reg(ops[1])}w {mmx_operand(ops[0])}"
    if m in ("cvtps2pi", "cvttps2pi", "cvtpd2pi", "cvttpd2pi"):
        return (f"CvtXmm2Pi {flag('pd' in m)} {flag(m.startswith('cvtt'))} "
                f"{mmx_reg(ops[1])} {vector_source(ops[0])}")
    raise ValueError(f"unexpected MMX move or conversion {m} {ops}")


def mmx_instruction(d: Disassembled) -> str:
    m, ops = d.mnemonic, d.operands
    if m.startswith(("mov", "cvt")):
        return mmx_transfer(d)
    if m == "pinsrw":
        return f"MmxInsert {mmx_reg(ops[2])} {rm(ops[1])} 0x{number(ops[0]):x}w"
    if m == "pextrw":
        return f"MmxExtract {reg(ops[2])} {mmx_reg(ops[1])} 0x{number(ops[0]):x}w"
    if m == "pmovmskb":
        return f"MmxMovmsk {reg(ops[1])} {mmx_reg(ops[0])}"
    if m == "maskmovq":
        return f"MmxMaskmov {flag(d.addr32)} {implicit_segment(d)} {mmx_reg(ops[1])} {mmx_reg(ops[0])}"
    if m in ("pshufw", "palignr"):
        return f"MmxPackedImm {m.upper()} {mmx_reg(ops[2])} {mmx_operand(ops[1])} 0x{number(ops[0]):x}w"
    if m in PBINOPS:
        if ops[0].startswith("$"):
            return f"MmxShift {PBINOPS[m]} {mmx_reg(ops[1])} 0x{number(ops[0]):x}w"
        return f"MmxPacked {PBINOPS[m]} {mmx_reg(ops[1])} {mmx_operand(ops[0])}"
    raise ValueError(f"unexpected MMX instruction {m} {ops}")


X87_TRANS = {
    "fsin": "Sin", "fcos": "Cos", "fsincos": "SinCos", "fptan": "Tan",
    "fpatan": "Atan", "f2xm1": "Exp2m1", "fyl2x": "Log2", "fyl2xp1": "Log2p1",
}


def x87_extended_instruction(d: Disassembled) -> str | None:
    m, ops = d.mnemonic, d.operands
    if m == "fsqrt":
        return "X87Sqrt"
    if m in X87_TRANS:
        return f"X87Trans X87{X87_TRANS[m]}"
    if m in ("fbstp", "fbld"):
        return f"{'X87StoreBCD' if m == 'fbstp' else 'X87LoadBCD'} {memory(ops[0])}"
    if m in ("fldenv", "fnstenv", "frstor", "fnsave"):
        short = 0x66 in d.raw[:prefix_length(d.raw)]
        full = m in ("frstor", "fnsave")
        action = "Restore" if m in ("fldenv", "frstor") else "Save"
        return f"X87{action}Env {flag(short)} {flag(full)} {memory(ops[0])}"
    if m in ("fxsave", "fxsave64", "fxrstor", "fxrstor64"):
        action = "Save" if m.startswith("fxsave") else "Restore"
        return f"Fx{action} {flag(m.endswith('64'))} {memory(ops[0])}"
    return None


def legacy_instruction(d: Disassembled) -> str:
    m, ops = d.mnemonic, d.operands
    if x87 := x87_extended_instruction(d):
        return f"X87Instr ({x87})"
    if (arith := X87_ARITH.get(m[:-1])) and m[-1] in ("s", "l"):
        return f"X87Instr (X87ArithMem F80{arith} {flag(m[-1] == 'l')} {memory(ops[0])})"
    if arith := X87_ARITH.get(m.removesuffix("p")):
        src, dst = ops
        if dst == "%st":
            form = "X87ToTop"
            operand = src
        else:
            form = "X87ToStackPop" if m.endswith("p") else "X87ToStack"
            operand = dst
            arith = X87_ATT_REVERSE.get(arith, arith)
        return f"X87Instr (X87Arith F80{arith} {form} {operand.removeprefix('%st(').removesuffix(')')}w)"
    if m in X87_MEMORY:
        return f"X87Instr ({X87_MEMORY[m]} {memory(ops[0])})"
    if m in X87_STACK:
        operand = ops[0].removeprefix("%st(").removesuffix(")") if ops else "1"
        return f"X87Instr ({X87_STACK[m]} {operand}w)"
    if m in X87_CONTROL:
        return f"X87Instr (X87Control {X87_CONTROL[m]})"
    if m == "fnstsw":
        return f"X87Instr (X87StoreSW {rm(ops[0])})"
    if m == "emms":
        return "X87Instr (Emms)"
    if m in ("cvtpi2ps", "cvtpi2pd") or any(o.startswith("%mm") for o in ops):
        return f"X87Instr ({mmx_instruction(d)})"
    # 0F 18 /4 and /7 with a memory operand are hint NOPs that newer CPUs
    # read as PREFETCHRST2 and PREFETCHIT0.
    if m.startswith("nop") or m in ("pause", "endbr64", "endbr32", "prefetchrst2", "prefetchit0",
                                    "prefetchnta", "prefetcht0", "prefetcht1", "prefetcht2",
                                    "lfence", "mfence", "sfence"):
        return "Nop"
    if m in VECTOR_MOVES and ops[0].startswith("%xmm") and ops[1].startswith("%xmm"):
        return f"SseInstr (VecMov {vector_reg(ops[1])}w {vector_reg(ops[0])}w)"
    if m in VECTOR_MOVES and ops[1].startswith("%xmm"):
        return f"SseInstr (VecLoad {flag(m in ALIGNED_MOVES)} {vector_reg(ops[1])}w {memory(ops[0])})"
    if m in VECTOR_MOVES:
        return f"SseInstr (VecStore {flag(m in ALIGNED_MOVES)} {memory(ops[1])} {vector_reg(ops[0])}w)"
    if m in ("movss", "movsd") and ops[0].startswith("%xmm") and ops[1].startswith("%xmm"):
        return f"SseInstr (Pbinop {m.upper()} {vector_reg(ops[1])}w (RmReg {vector_reg(ops[0])}w))"
    if m in ("movss", "movsd") and ops[1].startswith("%xmm"):
        return f"SseInstr (MovdXmm {'S32' if m == 'movss' else 'S64'} {vector_reg(ops[1])}w (RmMem {memory(ops[0])}))"
    if m in ("movss", "movsd"):
        return f"SseInstr (Pextr {'S32' if m == 'movss' else 'S64'} (RmMem {memory(ops[1])}) {vector_reg(ops[0])}w 0x0w)"
    if m in ("movlps", "movlpd", "movhps", "movhpd"):
        lane = 1 if m[3] == "h" else 0
        if ops[1].startswith("%xmm"):
            return f"SseInstr (Pinsr S64 {vector_reg(ops[1])}w (RmMem {memory(ops[0])}) 0x{lane}w)"
        return f"SseInstr (Pextr S64 (RmMem {memory(ops[1])}) {vector_reg(ops[0])}w 0x{lane}w)"
    if m in ("movntil", "movntiq"):
        number_, size = register(ops[0])
        return f"Mov {size} (RmMem {memory(ops[1])}) (RmReg {number_}w)"
    if m in ("movd", "movq") and any(o.startswith("%xmm") for o in ops):
        size = "S32" if m == "movd" else "S64"
        n = prefix_length(d.raw)
        f3_load = 0xF3 in d.raw[:n] and d.raw[n + 1] == 0x7E  # F3 0F 7E: MOVQ xmm, xmm/m64
        if ops[0].startswith("%xmm") and ops[1].startswith("%xmm") or f3_load:
            return f"SseInstr (Pbinop MOVQ {vector_reg(ops[1])}w {vector_source(ops[0])})"
        if ops[1].startswith("%xmm"):
            return f"SseInstr (MovdXmm {size} {vector_reg(ops[1])}w {rm(ops[0])})"
        return f"SseInstr (Pextr {size} {rm(ops[1])} {vector_reg(ops[0])}w 0x0w)"
    if m in BLENDV:
        if ops[0] != "%xmm0":
            raise ValueError(f"unexpected {m} mask {ops[0]}")
        return f"SseInstr (Pblendvb {BLENDV[m]} {vector_reg(ops[2])}w {vector_source(ops[1])})"
    if m.rstrip("q") in ("pcmpestri", "pcmpestrm", "pcmpistri", "pcmpistrm"):
        lsz = "NONE" if "pcmpi" in m else "(SOME S64)" if m.endswith("q") else "(SOME S32)"
        index = "T" if m.rstrip("q").endswith("i") else "F"
        return f"SseInstr (Pcmpstr {lsz} {index} {vector_reg(ops[2])}w {vector_source(ops[1])} 0x{number(ops[0]):x}w)"
    if m in ("ldmxcsr", "stmxcsr"):
        return f"SseInstr ({m.capitalize()} {memory(ops[0])})"
    if m[:-1] in ("comis", "ucomis") and m[-1] in ("s", "d"):
        return f"SseInstr (Comis {flag(m.endswith('d'))} {flag(m.startswith('c'))} {vector_reg(ops[1])}w {vector_source(ops[0])})"
    fp_arithmetic = sse_arithmetic_instruction(m, ops)
    if fp_arithmetic is not None:
        return f"SseInstr ({fp_arithmetic})"
    if m[-2:] in FP_FORMATS:
        fmt = m[-2:].upper()
        if m[:-2] in ("min", "max"):
            return f"SseInstr (FpBinary {fmt} Fp{m[:-2].capitalize()} {vector_reg(ops[1])}w {vector_source(ops[0])})"
        if m.startswith("cmp"):
            if len(ops) == 3:
                imm, src, dst = number(ops[0]), ops[1], ops[2]
            else:
                imm, src, dst = CMP_PREDICATES.index(m[3:-2]), ops[0], ops[1]
            return f"SseInstr (FpBinary {fmt} (FpCmp 0x{imm:x}w) {vector_reg(dst)}w {vector_source(src)})"
    if m == "extractps":
        return f"SseInstr (Pextr S32 {rm(ops[2])} {vector_reg(ops[1])}w 0x{number(ops[0]):x}w)"
    if m in PBINOPS and len(ops) == 2 and ops[0].startswith("$"):
        return f"SseInstr (PshiftImm {PBINOPS[m]} {vector_reg(ops[1])}w 0x{number(ops[0]):x}w)"
    if m in PBINOPS:
        return f"SseInstr (Pbinop {PBINOPS[m]} {vector_reg(ops[1])}w {vector_source(ops[0])})"
    if m in ("aesenc", "aesenclast", "aesdec", "aesdeclast"):
        return f"SseInstr (AesRound {m.upper()} {vector_reg(ops[1])}w {vector_source(ops[0])})"
    if m == "ptest":
        return f"SseInstr (Ptest {vector_reg(ops[1])}w {vector_source(ops[0])})"
    if m in PIMMS:
        return f"SseInstr (PbinopImm {PIMMS[m]} {vector_reg(ops[2])}w {vector_source(ops[1])} 0x{number(ops[0]):x}w)"
    if m[:-1] in ("pinsr", "pextr") and m[-1] in LANE_SIZES:
        size = LANE_SIZES[m[-1]]
        if m.startswith("pinsr"):
            return f"SseInstr (Pinsr {size} {vector_reg(ops[2])}w {rm(ops[1])} 0x{number(ops[0]):x}w)"
        return f"SseInstr (Pextr {size} {rm(ops[2])} {vector_reg(ops[1])}w 0x{number(ops[0]):x}w)"
    if m in ("pmovmskb", "movmskps", "movmskpd"):
        size = {"pmovmskb": "S8", "movmskps": "S32", "movmskpd": "S64"}[m]
        return f"SseInstr (Movmsk {size} {reg(ops[1])} {vector_reg(ops[0])}w)"
    if m == "maskmovdqu":
        return f"SseInstr (Maskmov {flag(d.addr32)} {implicit_segment(d)} {vector_reg(ops[1])}w {vector_reg(ops[0])}w)"
    return integer_instruction(d)


def prefix_length(raw: bytes) -> int:
    """The number of legacy prefix and REX bytes before the opcode."""
    n = 0
    while raw[n] in LEGACY_PREFIXES or raw[n] & 0xF0 == 0x40:
        n += 1
    return n


def implicit_segment_register(d: Disassembled) -> str | None:
    # LLVM omits segment text for some implicit addresses.
    for prefix in reversed(d.raw[:prefix_length(d.raw)]):
        if prefix == 0x64:
            return "FS"
        if prefix == 0x65:
            return "GS"
    return None


def implicit_segment(d: Disassembled) -> str:
    segment = implicit_segment_register(d)
    return f"(SOME {segment})" if segment else "NONE"


def stack_size(raw: bytes) -> str:
    """The operand size of LEAVE and ENTER: 16 bits with a 66 prefix and no
    REX.W in the REX byte right before the opcode, else 64."""
    n = prefix_length(raw)
    rex_w = n > 0 and raw[n - 1] & 0xF8 == 0x48
    return "S16" if 0x66 in raw[:n] and not rex_w else "S64"


def integer_instruction(d: Disassembled) -> str:
    """The model's general-purpose instruction for llvm-objdump's text."""
    m, ops = d.mnemonic, d.operands
    if m in ("rep", "repe", "repne"):  # a prefix printed as its own mnemonic
        inner, *rest = ops[0].split(None, 1)
        inner_ops = split_operands(rest[0]) + ops[1:] if rest else ops[1:]
        d = replace(d, mnemonic=inner, operands=inner_ops)
        if inner[:-1] in STRING_OPS and inner[-1] in SIZES:
            op = STRING_OPS[inner[:-1]]
            rep = "RepNE" if m == "repne" and op in ("CMPS", "SCAS") else "RepE"
            seg = "NONE" if op in ("STOS", "SCAS") else implicit_segment(d)
            return f"StringOp {op} {SIZES[inner[-1]]} {rep} {flag(address_size_32(d))} {seg}"
        return instruction(d)
    if m[:-1] in STRING_OPS and m[-1] in SIZES and len(m) == 5:
        op = STRING_OPS[m[:-1]]
        seg = "NONE" if op in ("STOS", "SCAS") else implicit_segment(d)
        return f"StringOp {op} {SIZES[m[-1]]} NoRep {flag(d.addr32)} {seg}"
    stack = stack_size(d.raw)
    if m in ("leave", "leaveq", "leavew"):
        return f"Leave {stack}"
    if m in ("enter", "enterq", "enterw"):
        return f"Enter {stack} 0x{number(ops[0]):x}w 0x{number(ops[1]):x}w"
    if m in ("ret", "retq"):
        return f"Ret 0x{number(ops[0]) if ops else 0:x}w"
    if m in ("jmp", "jmpq", "call", "callq") and ops and ops[0].startswith("*"):
        return f"{'Call' if m.startswith('call') else 'Jmp'}Ind {rm(ops[0][1:])}"
    if m in ("jmp", "jmpq"):
        return f"Jmp {relative(d)}"
    if m in ("call", "callq"):
        return f"Call {relative(d)}"
    if m in LOOPS:
        return f"Loop {flag(d.addr32 or m == 'jecxz')} {LOOPS[m]} {relative(d)}"
    if m.startswith("j") and m[1:] in CONDITIONS:
        return f"Jcc {CONDITIONS.index(m[1:])}w {relative(d)}"
    if m in FLAG_OPS:
        return f"FlagOp {FLAG_OPS[m]}"
    if m == "xlatb":
        return f"Xlat {flag(d.addr32)} {implicit_segment(d)}"
    segbase = re.fullmatch(r"(rd|wr)(fs|gs)base[lq]", m)
    if segbase:
        kind = "ReadSegBase" if segbase[1] == "rd" else "WriteSegBase"
        register_number, size = register(ops[0])
        return f"{kind} {segbase[2].upper()} {flag(size == 'S64')} {register_number}w"
    simple = {"lahf": "Lahf", "sahf": "Sahf", "pushfq": "Pushf S64",
              "pushfw": "Pushf S16", "popfq": "Popf S64", "popfw": "Popf S16",
              "cbtw": "Cbw S16", "cwtl": "Cbw S32", "cltq": "Cbw S64",
              "cwtd": "Cwd S16", "cltd": "Cwd S32", "cqto": "Cwd S64"}
    if m in simple:
        return simple[m]
    if (p := sized(m, ("push", "pop"))):
        base, size = p
        if ops[0].startswith("$"):
            return f"PushImm {size} {immediate(ops[0], size)}"
        return f"{base.capitalize()} {size} {rm(ops[0])}"
    if m in ("cmpxchg8b", "cmpxchg16b"):
        return f"Cmpxchg2 {'T' if m == 'cmpxchg16b' else 'F'} {memory(ops[0])}"
    if m == "movabsq" and ops[0].startswith("$"):
        return f"MovImm S64 {rm(ops[1])} 0x{number(ops[0]) & (1 << 64) - 1:x}w"
    if (p := sized(m, ("mov", "movabs"))):
        size = p[1]
        if ops[0].startswith("$"):
            bits = 32 if size == "S64" else BITS[size]  # REX.W C7: imm32
            return f"MovImm {size} {rm(ops[1])} 0x{signed(number(ops[0]), bits):x}w"
        return f"Mov {size} {rm(ops[1])} {rm(ops[0])}"
    movx = re.fullmatch(r"mov([zs])([bwl])([wlq])", m)
    if movx:
        signed_, src, dst = movx.groups()
        if src == "l":  # MOVSXD; LLVM names it movslq at every destination size
            dst_size = register(ops[1])[1]
            return (f"Movx T {dst_size} {'S32' if dst_size == 'S64' else dst_size} "
                    f"{reg(ops[1])} {rm(ops[0])}")
        return (f"Movx {'T' if signed_ == 's' else 'F'} {SIZES[dst]} {SIZES[src]} "
                f"{reg(ops[1])} {rm(ops[0])}")
    if (p := sized(m, ("lea",))):
        return f"Lea {p[1]} {reg(ops[1])} {memory(ops[0], ignore_segment=True)}"
    if (p := sized(m, ("mul", "imul", "div", "idiv"))) and len(ops) == 1:
        base, size = p
        kind = "MulWide" if base.endswith("mul") else "Div"
        return f"{kind} {'T' if base.startswith('i') else 'F'} {size} {rm(ops[0])}"
    if (p := sized(m, ("imul",))):
        size = p[1]
        if len(ops) == 3:
            return f"Imul {size} {reg(ops[2])} {rm(ops[1])} (SOME {immediate(ops[0], size)})"
        return f"Imul {size} {reg(ops[1])} {rm(ops[0])} NONE"
    if (p := sized(m, UNARY)):
        return f"{UNARY[p[0]]} {p[1]} {rm(ops[0])}"
    if (p := sized(m, SHIFTS | ROTATES)):
        base, size = p
        count = ("(SOME 0x1w)" if len(ops) == 1 else "NONE" if ops[0] == "%cl"
                 else f"(SOME 0x{number(ops[0]) & 0xFF:x}w)")
        kind = f"Shift {SHIFTS[base]}" if base in SHIFTS else f"Rotate {ROTATES[base]}"
        return f"{kind} {size} {rm(ops[-1])} {count}"
    if (p := sized(m, ("shld", "shrd"))):
        base, size = p
        count = "NONE" if ops[0] == "%cl" else f"(SOME 0x{number(ops[0]) & 0xFF:x}w)"
        return f"ShiftDouble {'T' if base == 'shld' else 'F'} {size} {rm(ops[2])} {reg(ops[1])} {count}"
    if (p := sized(m, ("bswap",))):
        return f"Bswap {p[1]} {reg(ops[0])}"
    if (p := sized(m, ("xchg",))):
        first, second = (ops[1], ops[0]) if is_memory(ops[1]) else (ops[0], ops[1])
        return f"Xchg {p[1]} {rm(first)} {rm(second)}"
    if (p := sized(m, ("xadd", "cmpxchg"))):
        return f"{'Xadd' if p[0] == 'xadd' else 'Cmpxchg'} {p[1]} {rm(ops[1])} {rm(ops[0])}"
    if (p := sized(m, BT_OPS)):
        base, size = p
        if ops[0].startswith("$"):
            return f"BtImm {BT_OPS[base]} {size} {rm(ops[1])} 0x{number(ops[0]) & 0xFF:x}w"
        return f"Bt {BT_OPS[base]} {size} {rm(ops[1])} {reg(ops[0])}"
    if (p := sized(m, ("bsf", "bsr"))):
        return f"BitScan {'T' if p[0] == 'bsr' else 'F'} {p[1]} {reg(ops[1])} {rm(ops[0])}"
    if (p := sized(m, ("tzcnt", "lzcnt", "popcnt"))):
        return f"BitCount {p[0].upper()} {p[1]} {reg(ops[1])} {rm(ops[0])}"
    if (p := sized(m, ("crc32",))):
        return f"Crc32 {p[1]} {reg(ops[1])} {rm(ops[0])}"
    if (p := sized(m, ("movbe",))):
        return f"Movbe {p[1]} {rm(ops[1])} {rm(ops[0])}"
    if (p := sized(m, ("adcx", "adox"))):
        return f"Adx {'T' if p[0] == 'adox' else 'F'} {p[1]} {reg(ops[1])} {rm(ops[0])}"
    if (p := sized(m, ("mulx",))):
        return f"Mulx {p[1]} {reg(ops[2])} {reg(ops[1])} {rm(ops[0])}"
    if (p := sized(m, ("rorx",))):
        return f"Rorx {p[1]} {reg(ops[2])} {rm(ops[1])} 0x{number(ops[0]):x}w"
    if (p := sized(m, VEX_SHIFTS)):
        return f"ShiftX {VEX_SHIFTS[p[0]]} {p[1]} {reg(ops[2])} {rm(ops[1])} {reg(ops[0])}"
    if (p := sized(m, ("andn",))):
        return f"Andn {p[1]} {reg(ops[2])} {reg(ops[1])} {rm(ops[0])}"
    if (p := sized(m, ("bzhi", "bextr"))):
        return f"{p[0].capitalize()} {p[1]} {reg(ops[2])} {rm(ops[1])} {reg(ops[0])}"
    if (p := sized(m, BLS)):
        return f"Bls {BLS[p[0]]} {p[1]} {reg(ops[1])} {rm(ops[0])}"
    if (p := sized(m, ("pdep", "pext"))):
        return f"Pdep {p[0].upper()} {p[1]} {reg(ops[2])} {reg(ops[1])} {rm(ops[0])}"
    if m.startswith("cmov") and m[4:-1] in CONDITIONS:
        dst, size = register(ops[1])
        return f"Cmov {CONDITIONS.index(m[4:-1])}w {size} {dst}w {rm(ops[0])}"
    if m.startswith("set") and m[3:] in CONDITIONS:
        return f"Setcc {CONDITIONS.index(m[3:])}w {rm(ops[0])}"
    if (p := sized(m, BINOPS)):
        op, size = BINOPS[p[0]], p[1]
        if ops[0].startswith("$"):
            return f"BinopImm {op} {size} {rm(ops[1])} {immediate(ops[0], size)}"
        return f"Binop {op} {size} {rm(ops[1])} {rm(ops[0])}"
    raise ValueError(f"no model instruction for {m} {','.join(ops)}")


def flag(b: bool) -> str:
    return "T" if b else "F"


def split_operands(text: str) -> list[str]:
    """Operands separated by commas outside parentheses."""
    operands, depth, current = [], 0, ""
    for char in text:
        depth += {"(": 1, ")": -1}.get(char, 0)
        if char == "," and depth == 0:
            operands.append(current.strip())
            current = ""
        else:
            current += char
    return [o for o in operands + [current.strip()] if o]


def disassemble(symbols: dict[str, bytes], zig: str, objdump: str) -> dict[str, list[Disassembled]]:
    source = [".text"]
    for name, code in symbols.items():
        source += [f".globl {name}", f"{name}:", ".byte " + ", ".join(map(str, code))]
    with tempfile.TemporaryDirectory(prefix="x86-decode-") as temporary:
        assembly, obj = Path(temporary) / "vectors.s", Path(temporary) / "vectors.o"
        assembly.write_text("\n".join(source) + "\n")
        subprocess.run([zig, "cc", "--target=x86_64-linux-gnu", "-c", str(assembly), "-o", str(obj)],
                       check=True)
        listing = subprocess.run([objdump, "-d", str(obj)], capture_output=True, text=True,
                                 check=True).stdout
    result: dict[str, list[Disassembled]] = {}
    current: list[Disassembled] = []
    for line in listing.splitlines():
        header = re.fullmatch(r"[0-9a-f]+ <(\w+)>:", line)
        if header:
            current = result.setdefault(header.group(1), [])
            continue
        row = re.fullmatch(r"\s*([0-9a-f]+):\s+([0-9a-f]{2}(?: [0-9a-f]{2})*)\s+(\S+)\s*([^#<]*)(?:<.*>)?\s*(?:#.*)?", line)
        if not row:
            continue
        offset, raw, mnemonic, operands = row.groups()
        addr32 = mnemonic == "addr32"  # a prefix printed as its own mnemonic
        if addr32:
            mnemonic, *rest = operands.split(None, 1)
            operands = rest[0] if rest else ""
        operands = split_operands(operands)
        target = None
        if (mnemonic.startswith(("j", "call", "loop")) and operands
                and re.fullmatch(r"(0x)?[0-9a-f]+", operands[0])):
            target = int(operands[0], 16)
            operands = []
        address = int(offset, 16)
        encoded = bytes.fromhex(raw)
        if current and current[-1].mnemonic == "lock":
            prefix = current.pop()
            address, encoded = prefix.offset, prefix.raw + encoded
        current.append(Disassembled(address, len(encoded), mnemonic, operands, target,
                                    encoded, addr32))
    return result


def window(code: bytes) -> bytes:
    """The bytes from an instruction's start that step fetches, int3-padded."""
    return code[:WINDOW] + b"\xcc" * (WINDOW - len(code[:WINDOW]))


def vectors(zig: str, objdump: str) -> list[Vector]:
    singles = {}
    for case in exec_cases():
        if case.single:
            singles.setdefault(case.code, case.name)
    for name, code in DECODED.items():
        singles.setdefault(code, name)
    case_families = (fp_cases, avx_cases, gather_cases, f16c_cases, mmx_cases)
    for case in chain.from_iterable(make_cases() for make_cases in case_families):
        if case.single:
            singles.setdefault(case.code, case.name)
    symbols = {f"v{i}": code for i, code in enumerate(singles)}
    rejected = {f"r{i}": (name, code) for i, (name, code) in enumerate(REJECTED.items())}
    undecoded = {f"u{i}": (name, code) for i, (name, code) in enumerate(UNDECODED.items())}
    truncated = {f"t{i}": (name, code) for i, (name, code) in enumerate(TRUNCATED.items())}
    listing = disassemble(symbols | {s: code for s, (_, code) in
                                     (rejected | undecoded | truncated).items()}, zig, objdump)
    result = []
    for name, code in symbols.items():
        label = singles[code]
        rows = listing[name]
        if len(rows) != 1 or rows[0].length != len(code):
            raise SystemExit(f"{label}: llvm-objdump does not read one instruction of {len(code)} bytes")
        row = rows[0]
        text = f"{'addr32 ' * row.addr32}{row.mnemonic} {','.join(row.operands)}".strip()
        result.append(Vector(f"{label}: {text}", window(code),
                             f"Decoded ({instruction(row)}) {row.length}"))
    for symbol, (name, code) in rejected.items():
        rows = listing[symbol]
        if len(rows) != 1 or rows[0].length != len(code):
            raise SystemExit(f"rejected {name}: llvm-objdump does not read one instruction")
        text = f"{'addr32 ' * rows[0].addr32}{rows[0].mnemonic} {','.join(rows[0].operands)}".strip()
        # Whole, so the 16-byte nop reaches the decoder's 15-byte limit.
        padded = code + b"\xcc" * max(0, WINDOW - len(code))
        result.append(Vector(f"rejected: {name}: {text}", padded, "Rejected"))
        if name in REJECTED_EARLY:
            n = REJECTED_EARLY[name]
            result.append(Vector(f"rejected: {name}: first {n} bytes", code[:n], "Rejected"))
    for symbol, (name, code) in undecoded.items():
        if listing[symbol][0].mnemonic != "<unknown>":
            raise SystemExit(f"undecoded {name}: llvm-objdump decodes it")
        padded = code + b"\xcc" * (WINDOW - len(code))
        result.append(Vector(f"rejected: {name}: <unknown>", padded, "Rejected"))
    for symbol, (name, code) in truncated.items():
        rows = listing[symbol]
        if len(rows) != 1 or rows[0].length != len(code):
            raise SystemExit(f"truncated {name}: llvm-objdump does not read one instruction")
        instruction(rows[0])
        for n in range(1, len(code)):
            result.append(Vector(f"truncated: {name}: first {n} bytes", code[:n], "Truncated"))
    return result


def render(vectors: list[Vector]) -> str:
    entries = []
    for v in vectors:
        window_term = "[" + "; ".join(f"0x{b:02x}w" for b in v.window) + "]"
        entries.append(f"    (* {v.comment} *)\n    ({window_term},\n     {v.expected})")
    return "\n".join([
        "(* Generated by generate_decode.py from cases.py and llvm-objdump. *)",
        "Theory x86DecodeCases", "Ancestors x86Isa", "",
        "(* A 15-byte fetch window, and the instruction and length llvm-objdump",
        "   reads there, or Rejected for an encoding outside the modelled slice. *)",
        "Definition decode_cases_def:",
        "  decode_cases : (word8 list # x86_instr decoded) list = [",
        ";\n".join(entries), "  ]", "End", ""])


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--zig", default="python-zig", help="zig executable, used as assembler")
    parser.add_argument("--objdump", default="llvm-objdump", help="llvm-objdump executable")
    parser.add_argument("--check", action="store_true",
                        help="fail if the committed theory differs instead of writing it")
    args = parser.parse_args()
    directory = Path(__file__).resolve().parent
    rebuilt = render(vectors(args.zig, args.objdump))
    output = directory / "x86DecodeCasesScript.sml"
    if args.check:
        check_generated(output, rebuilt, "llvm-objdump")
        print("decode vectors match llvm-objdump")
    else:
        output.write_bytes(rebuilt.encode())


if __name__ == "__main__":
    main()
