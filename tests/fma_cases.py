"""Inputs for native FMA3 conformance tests."""

from avx_fp_cases import packed
from cases import CpuFeature, AvxState, CF, DATA_BASE, ExecCase, MXCSR_RESET, OF, RDI, RSP, STACK_TOP, vex


__all__ = ["fma_cases"]


def _case(name: str, opcode: int, bits: int, operands: tuple[int, int, int], *,
          width: int = 128, memory_bytes: int = 0, mxcsr: int = MXCSR_RESET,
          fault: str | None = None) -> ExecCase:
    dst, vvvv, rm = operands
    low_mask = (1 << 128) - 1
    regs = [0] * 16
    regs[RSP], regs[RDI] = STACK_TOP, DATA_BASE
    # Memory forms use [rdi+1], including for 256-bit operands.
    code = vex(2, 1, int(bits == 64), 1, 0, 0, 0, int(width == 256))
    code += bytes((opcode,)) + (b"\x47\x01" if memory_bytes else b"\xc2")
    data = b"\x00" + rm.to_bytes(32, "little")[:memory_bytes] if memory_bytes else b""
    xmm = [dst & low_mask, vvvv & low_mask, rm & low_mask] + [0] * 13
    dst_high = dst >> 128 if width == 256 else 0xBAD
    avx = AvxState((dst_high, vvvv >> 128, rm >> 128) + (0,) * 13)
    return ExecCase(name, code, regs, CF | OF, data=data, xmm=xmm, mxcsr=mxcsr,
                    avx=avx, required_features=CpuFeature.FMA, expected_fault=fault)


def fma_cases() -> list[ExecCase]:
    cases = []
    orders = (132, 213, 231)
    for bits, precision in ((32, "s"), (64, "d")):
        operands = tuple(packed(bits, *(base + i for i in range(256 // bits))) for base in (1, 10, 30))
        for index, order in enumerate(orders):
            base = 0x90 + 16 * index
            for mnemonic, opcode in (("vfmaddsub", 6), ("vfmsubadd", 7), ("vfmadd", 8),
                                     ("vfmsub", 10), ("vfnmadd", 12), ("vfnmsub", 14)):
                stem = f"{mnemonic}{order}"
                for width in (128, 256):
                    name = f"{stem}p{precision} {width}"
                    cases.append(_case(f"{name} register", base + opcode, bits, operands, width=width))
                    cases.append(_case(f"{name} memory", base + opcode, bits, operands, width=width,
                                       memory_bytes=width // 8))
                if opcode >= 8:
                    name = f"{stem}s{precision}"
                    cases.append(_case(f"{name} register", base + opcode + 1, bits, operands))
                    cases.append(_case(f"{name} memory", base + opcode + 1, bits, operands,
                                       memory_bytes=bits // 8))

        sign = 1 << (bits - 1)
        frac_bits = 23 if bits == 32 else 52
        exponent = sign - (1 << frac_bits)
        quiet = 1 << (frac_bits - 1)
        qnan = exponent | quiet
        one = packed(bits, 1.0)
        dst_upper = packed(bits, 0.0, *([13.0] * (128 // bits - 1)))
        vvvv_upper = packed(bits, 0.0, *([17.0] * (128 // bits - 1)))

        def scalar(name: str, opcode: int, dst: int, vvvv: int, rm: int, *,
                   mxcsr: int = MXCSR_RESET, fault: str | None = None) -> None:
            cases.append(_case(name, opcode, bits, (dst_upper | dst, vvvv_upper | vvvv, rm),
                               mxcsr=mxcsr, fault=fault))

        for index, order in enumerate(orders):
            op = 0x99 + 16 * index
            for finite in range(3):
                nans = (qnan | 1, sign | qnan | 2, qnan | 3)
                scalar(f"vfmadd{order}s{precision} NaN priority with finite operand {finite + 1}",
                       op, *(one if i == finite else value for i, value in enumerate(nans)))
            scalar(f"vfmadd{order}s{precision} quiet and signaling NaNs",
                   op, qnan | 1, qnan | 2, exponent | 3)

        op = 0x99  # dst * rm + vvvv
        scalar(f"vfmadd132s{precision} zero times infinity plus QNaN", op, 0, qnan | 2, exponent)
        scalar(f"vfmadd132s{precision} zero times infinity plus zero", op, 0, 0, exponent)
        scalar(f"vfmadd132s{precision} unmasked invalid", op, 0, 0, exponent,
               mxcsr=MXCSR_RESET & ~(1 << 7), fault="simd")
        scalar(f"vfnmsub132s{precision} NaN retains its sign", 0x9F, one, sign | qnan | 2, one)
        scalar(f"vfmadd132s{precision} opposite infinite terms", op, exponent, sign | exponent, one)
        scalar(f"vfmadd132s{precision} NaN with denormal factor", op, 1, qnan | 2, one)
        scalar(f"vfmadd132s{precision} denormal factor raises DE", op, 1, 0, one)
        scalar(f"vfmadd132s{precision} DAZ makes zero times infinity", op, 1, 0, exponent,
               mxcsr=MXCSR_RESET | (1 << 6))
        delta = 2 ** -frac_bits
        scalar(f"vfmadd132s{precision} fused cancellation", op, packed(bits, 1 + delta),
               sign | one, packed(bits, 1 - delta))
        scalar(f"vfmadd132s{precision} FTZ flushes exact tiny result", op, sign | (1 << frac_bits),
               0, packed(bits, 0.25), mxcsr=MXCSR_RESET | (1 << 15))
        for mode, name in enumerate(("nearest", "down", "up", "toward zero")):
            mxcsr = MXCSR_RESET | (mode << 13)
            scalar(f"vfmadd132s{precision} half ulp rounds {name}", op, one,
                   packed(bits, 2 ** -(frac_bits + 1)), one, mxcsr=mxcsr)
            scalar(f"vfmadd132s{precision} negative underflow rounds {name}", op,
                   sign | (1 << frac_bits), 0, packed(bits, 2 ** -(frac_bits + 1)), mxcsr=mxcsr)
            scalar(f"vfmadd132s{precision} exact zero rounds {name}", op, one, sign | one, one,
                   mxcsr=mxcsr)
    return cases
