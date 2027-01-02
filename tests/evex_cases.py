"""AVX-512 execution inputs shared by the native recorder and replay gates."""

from cases import DATA_BASE, RDI, RSP, STACK_TOP, AvxState, CpuFeature, EvexState, ExecCase

__all__ = ["evex_cases"]


def _case(name: str, encoding: str, *, mask: int = 1, mxcsr: int = 0x1F80,
          src1: int | None = None, src2: int | None = None,
          address: int = DATA_BASE + 64, fault: str | None = None,
          vl: bool = False, initial_components: bool = False, project_fault: bool = False) -> ExecCase:
    regs = [0x1020304050607080 + i for i in range(16)]
    regs[RDI], regs[RSP] = address, STACK_TOP
    zmm = [int.from_bytes(bytes(range(i + 1, i + 65)), "little") for i in range(32)]
    if src1 is not None:
        zmm[1] = src1
    if src2 is not None:
        zmm[2] = src2
    masks = tuple(mask if i == 1 else 0x8000000100000000 + i for i in range(8))
    vectors = EvexState() if initial_components else EvexState(tuple(zmm), masks)
    data = bytearray(4096)
    data[:128] = bytes(range(128))
    data[-64:] = bytes(range(64, 128))
    low = [value & ((1 << 128) - 1) for value in vectors.zmm[:16]]
    return ExecCase(name, bytes.fromhex(encoding), regs, 0x895, bytes(data), xmm=low,
                    expected_fault=fault, mxcsr=mxcsr, evex=vectors, evex_project_fault=project_fault,
                    avx=AvxState(fs_base=DATA_BASE, gs_base=DATA_BASE + 128),
                    required_features=CpuFeature.AVX512F | (CpuFeature.AVX512VL if vl else CpuFeature(0)))


def evex_cases() -> list[ExecCase]:
    end = DATA_BASE + 4096
    return [
        _case("initial XSAVE components", "62f1744858c2", initial_components=True),
        _case("vaddps zmm24 with high source and zeroing", "620164c958c3", mask=0xC101),
        _case("vpaddd zmm16 merges using its old value", "62a17d41fec2", mask=0x8101),
        _case("vpaddd xmm16 zeroes masked lanes and upper bits", "62a17589fec2", vl=True),
        _case("vpaddd ymm16 clears above vector length", "62a17528fec2", vl=True),
        _case("vpaddq ymm broadcasts using scaled negative displacement", "62f1f539d447ff", vl=True),
        _case("vaddps embedded rounding suppresses invalid", "62f1747958c2",
              src1=0x7F800001, src2=0, mxcsr=0),
        _case("vaddps faults on active unmasked invalid", "62f1744958c2",
              src1=0x7F800001, src2=0, mxcsr=0, fault="simd", project_fault=True),
        _case("vaddps suppresses masked invalid", "62f1744958c2",
              src1=0x7F800001, src2=0, mxcsr=0, mask=2),
        _case("vaddpd embedded rounding rounds up", "62f1f55958c2",
              src1=0x3FF0000000000000, src2=0x3CA0000000000000, mxcsr=0),
        _case("vaddps faults on unmasked exact underflow", "62f1744958c2",
              src1=0x00C00000, src2=0x80800000, mxcsr=0x1780, fault="simd", project_fault=True),
        _case("vaddpd faults on unmasked exact underflow", "62f1f54958c2",
              src1=0x0018000000000000, src2=0x8010000000000000, mxcsr=0x1780, fault="simd", project_fault=True),
        _case("vaddps keeps an exact subnormal", "62f1744958c2",
              src1=0x00C00000, src2=0x80800000),
        _case("vaddps flushes an exact subnormal with FTZ", "62f1745958c2",
              src1=0x00C00000, src2=0x80800000, mxcsr=0x9780),
        _case("vmovdqu32 masked store ends at page boundary", "62f17e497f07", address=end - 4),
        _case("vmovdqu32 active lane faults across page boundary", "62f17e497f07",
              address=end - 4, mask=3, fault="store", project_fault=True),
        _case("vmovdqu32 zero mask avoids a load", "62f17ec96f07", address=end, mask=0),
        _case("vmovdqa32 active lane faults on alignment", "62f17d497f07",
              address=end - 4, fault="alignment"),
        _case("vmovdqa32 aligned masked load", "62f17d496f07", address=end - 64),
        _case("vmovdqa32 zero mask avoids misalignment", "62f17dc96f07", address=end - 4, mask=0),
        _case("vmovdqa32 zero mask leaves memory untouched", "62f17d497f07", address=end - 4, mask=0),
        _case("vmovdqa32 ignores high mask bits in xmm merge", "62f17d096f07",
              address=end - 4, mask=0x10, vl=True),
        _case("vmovdqa32 ignores high mask bits in ymm store", "62f17d297f07",
              address=end - 4, mask=0x100, vl=True),
        _case("vmovdqa32 low active bit still checks alignment", "62f17d096f07",
              address=end - 4, mask=0x11, vl=True, fault="alignment"),
        _case("vpaddd active broadcast reads only a dword", "62f17599fe07", address=end - 4, mask=8, vl=True),
        _case("vpaddd inactive broadcast avoids inaccessible page", "62f17599fe4701",
              address=end - 4, mask=0x10, vl=True),
        _case("vaddps zeroing without a mask faults", "62f174c858c2", fault="unsupported"),
        _case("vaddps reserved vector length faults", "62f1746858c2", fault="unsupported"),
    ]
