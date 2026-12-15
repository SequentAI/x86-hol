"""Native replay inputs for the CPUID-gated stateless SIMD operations."""

from collections.abc import Iterable
from dataclasses import dataclass, replace
from random import Random

from cases import DATA_BASE, FLAG_MASK, RDI, RSP, STACK_TOP, AvxState, CpuFeature, ExecCase, lanes32, vex


@dataclass(frozen=True)
class Encoding:
    name: str
    feature: CpuFeature
    opcode: int
    opcode_map: int = 2
    pp: int = 1
    w: int = 0
    width: int = 0
    immediates: tuple[int | None, ...] = (None,)

    def code(self, *, memory: bool, imm: int | None) -> bytes:
        # XMM9 or YMM9 is the destination, 10 the VEX.vvvv source, and 12 the
        # r/m source for register forms. The memory form reads [rdi].
        if self.width:
            prefix = vex(self.opcode_map, self.pp, self.w, v=10, r=9, x=0,
                         b=RDI if memory else 12, l=int(self.width == 256))
        else:
            mandatory = (0x66,) if self.pp else ()
            prefix = (*mandatory, 0x44 if memory else 0x45,
                      0x0F, 0x38 if self.opcode_map == 2 else 0x3A)
        return bytes((*prefix, self.opcode, 0x0F if memory else 0xCC,
                      *((imm,) if imm is not None else ())))

    def cases(self, rng: Random) -> Iterable[ExecCase]:
        for imm in self.immediates:
            for memory in (False, True):
                vec = [rng.getrandbits(128) for _ in range(16)]
                upper = [rng.getrandbits(128) for _ in range(16)]
                data = rng.randbytes(32)
                if self.feature == CpuFeature.AVX_VNNI:
                    vec[9] = upper[9] = lanes32([0x7FFFFFFF, 0x80000000, 0x7FFFFFFF, 0x80000000])
                    vec[10] = upper[10] = 0x7FFF7FFF7FFF7FFF7FFF7FFF7FFF7FFF
                    vec[12] = lanes32([0x7FFF7FFF, 0x80008000, 0x80008000, 0x7FFF7FFF])
                    upper[12] = lanes32([0x80008000, 0x7FFF7FFF, 0x7FFF7FFF, 0x80008000])
                    data = vec[12].to_bytes(16, "little") + upper[12].to_bytes(16, "little")
                regs = [rng.getrandbits(64) for _ in range(16)]
                regs[RSP] = STACK_TOP
                offset = int(bool(self.width))
                regs[RDI] = DATA_BASE + offset
                source = "memory" if memory else "register"
                label = f"{self.name} {self.width or 128} {source}"
                if imm is not None:
                    label += f" {imm:#04x}"
                yield ExecCase(label, self.code(memory=memory, imm=imm), regs, FLAG_MASK,
                               data=bytes(offset) + data if memory else b"",
                               mxcsr=0x1FBF, xmm=vec, stack_watch=8,
                               avx=AvxState(tuple(upper)) if self.width else None,
                               setup_segments=False, required_features=self.feature)


def _unaligned(case: ExecCase) -> ExecCase:
    regs = case.regs.copy()
    regs[RDI] += 1
    return replace(case, name=f"{case.name} unaligned", regs=regs, expected_fault="alignment")


def is_sha_alignment_probe(case: ExecCase) -> bool:
    return case.required_features == CpuFeature.SHA and case.expected_fault == "alignment"


def stateless_cases() -> list[ExecCase]:
    rng = Random(0xB17)
    encodings = [
        *(Encoding(name, CpuFeature.SHA, op, pp=0) for op, name in enumerate(
          ("sha1nexte", "sha1msg1", "sha1msg2", "sha256rnds2", "sha256msg1", "sha256msg2"), 0xC8)),
        Encoding("sha1rnds4", CpuFeature.SHA, 0xCC, 3, pp=0, immediates=(0xFC, 0xFD, 0xFE, 0xFF)),
        *(Encoding(name, CpuFeature.VAES, op, width=256) for op, name in enumerate(
          ("vaesenc", "vaesenclast", "vaesdec", "vaesdeclast"), 0xDC)),
        Encoding("vpclmulqdq", CpuFeature.VPCLMULQDQ, 0x44, 3, width=256,
                 immediates=(0xEE, 0xEF, 0xFE, 0xFF)),
        *(enc for width, prefix in ((0, ""), (128, "v"), (256, "v")) for enc in (
            Encoding(f"{prefix}gf2p8mulb", CpuFeature.GFNI, 0xCF, width=width),
            Encoding(f"{prefix}gf2p8affineqb", CpuFeature.GFNI, 0xCE, 3, w=1, width=width, immediates=(0x69,)),
            Encoding(f"{prefix}gf2p8affineinvqb", CpuFeature.GFNI, 0xCF, 3, w=1, width=width, immediates=(0x96,)))),
        *(Encoding(name, CpuFeature.AVX_VNNI, op, width=width) for width in (128, 256)
          for op, name in enumerate(("vpdpbusd", "vpdpbusds", "vpdpwssd", "vpdpwssds"), 0x50)),
    ]
    cases = [case for enc in encodings for case in enc.cases(rng)]
    legacy_reads = [case for case in cases if case.data and case.avx is None]
    for feature in (CpuFeature.SHA, CpuFeature.GFNI):
        cases.append(_unaligned(next(case for case in legacy_reads if case.required_features == feature)))
        vec = next(case for case in cases if case.required_features == feature and not case.data)
        cases.append(replace(vec, name=f"{vec.name} preserves YMM upper bits",
                             avx=AvxState(tuple(rng.getrandbits(128) for _ in range(16)))))
    wide = next(case for case in cases if case.required_features == CpuFeature.VAES and case.data)
    regs = wide.regs.copy()
    regs[RDI] = DATA_BASE + 4096 - 16
    cases.append(replace(wide, name=f"{wide.name} crosses the data boundary", regs=regs,
                         expected_fault="load"))
    extra_probes = ("sha1msg1", "sha1msg2", "sha256rnds2", "sha256msg1", "sha256msg2", "sha1rnds4",
                    "gf2p8affineqb", "gf2p8affineinvqb")
    cases.extend(_unaligned(next(case for case in legacy_reads if case.name.split()[0] == mnemonic))
                 for mnemonic in extra_probes)
    return cases
