"""AVX-512 execution inputs shared by the native recorder and replay gates."""

from cases import DATA_BASE, RDI, RSP, STACK_TOP, AvxState, CpuFeature, EvexState, ExecCase

__all__ = ["evex_cases"]


def _case(name: str, encoding: str, *, mask: int = 1, mxcsr: int = 0x1F80,
          src1: int | None = None, src2: int | None = None,
          address: int = DATA_BASE + 64, fault: str | None = None,
          feature: CpuFeature = CpuFeature(0), vl: bool = False,
          initial_components: bool = False, project_fault: bool = False) -> ExecCase:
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
    features = CpuFeature.AVX512F | feature
    if vl:
        features |= CpuFeature.AVX512VL
    return ExecCase(name, bytes.fromhex(encoding), regs, 0x895, bytes(data), xmm=low,
                    expected_fault=fault, mxcsr=mxcsr, evex=vectors, evex_project_fault=project_fault,
                    avx=AvxState(fs_base=DATA_BASE, gs_base=DATA_BASE + 128),
                    required_features=features)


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
    ] + _opmask_cases() + _integer_cases()


def _opmask_cases() -> list[ExecCase]:
    end = DATA_BASE + 4096
    dq, bw = CpuFeature.AVX512DQ, CpuFeature.AVX512BW
    return [
        _case("kmovb narrows k0 and clears high bits", "c5f990c1", mask=0xABCDEF01, feature=dq),
        _case("kmovq treats k0 as data", "c4e1f890c8", feature=bw),
        _case("kmovd reads r11d", "c4c17b92c3", feature=bw),
        _case("kmovq writes r10", "c461fb93d1", mask=0xFA35BA9876543210, feature=bw),
        _case("kmovb zero extends into r11", "c57993d9", mask=0xF180, feature=dq),
        _case("kmovw loads the last two bytes", "c5f89007", address=end - 2),
        _case("kmovd store uses unscaled disp8", "c4e1f9914fff", address=end - 3,
              mask=0xFDECA001, feature=bw),
        _case("kmovq load crosses page boundary", "c4e1f89007", address=end - 7,
              fault="load", feature=bw),
        _case("kmovw store crosses page boundary", "c5f8910f", address=end - 1, fault="store"),
        _case("kaddb wraps in an aliased destination", "c5f54aca", mask=0xFE, feature=dq),
        _case("kandw writes k0", "c5f441c2", mask=0xF003),
        _case("kandnd complements the first source", "c4e1f542da", mask=0x55, feature=bw),
        _case("knotb clears high bits", "c5f944c1", mask=0xABCD, feature=dq),
        _case("korq keeps the top bit", "c4e1f445c2", mask=0x200, feature=bw),
        _case("kxnorw limits the complemented result", "c5f446c2", mask=0x1234),
        _case("kxorq reads k0", "c4e1fc47ca", feature=bw),
        _case("kunpckbw concatenates low bytes", "c5f54bc2", mask=0xABCD),
        _case("kunpckwd concatenates low words", "c5f44bc2", mask=0xABCDEF01, feature=bw),
        _case("kunpckdq concatenates low dwords", "c4e1f44bc2", mask=0x12345678ABCDEF01, feature=bw),
        _case("kshiftlb clears at the width", "c4e37932c108", feature=dq),
        _case("kshiftrw drops bits above the source", "c4e3f930c10f", mask=0x18000),
        _case("kshiftld keeps bit 31", "c4e37933c11f", feature=bw),
        _case("kshiftrq count 64 does not wrap", "c4e3f931c140", mask=0xFFFFFFFFFFFFFFFF, feature=bw),
        _case("ktestb disjoint low bits", "c5f999ca", mask=0x8000000100000001, feature=dq),
        _case("ktestw second operand is a subset", "c5f899ca", mask=0x42, feature=dq),
        _case("kortestd ignores bits above dword", "c4e1f998c9", mask=0xFFFFFFFF00000000, feature=bw),
        _case("kortestq combines to all ones", "c4e1f898ca", mask=0x7FFFFFFEFFFFFFFD, feature=bw),
    ]


def _integer_cases() -> list[ExecCase]:
    end = DATA_BASE + 4096
    signed = 0x800000007FFFFFFFFFFFFFFFFFFFFFFF8000000180000000
    counts = (64 << 192) | (32 << 128) | (1 << 64) | 31
    fixed = _case("vpsrlq uses the low count of a fixed 16-byte tuple", "62f1ed49d34fff", address=end)
    fixed.data = fixed.data[:-16] + (5).to_bytes(8, "little") + (13).to_bytes(8, "little")
    return [
        _case("vpsubd high destination merges sparse lanes", "62e17549faea",
              src1=0, src2=1, mask=0x8181),
        _case("vpsubq broadcast uses negative disp8 and zeroes", "62f1f5b9fb57ff",
              address=end, mask=5, vl=True),
        _case("vpabsd preserves the most negative dword", "62e27d091ec9",
              src1=0x80000000, vl=True),
        _case("vpabsq clears inactive lanes and preserves signed minimum", "62f2fdc91fc2",
              src2=1 << 63),
        _case("vpandd merges into a source", "62f17549dbd2", mask=0xA5A5),
        _case("vpandnq inverts the first input", "62f1f589dfd2", vl=True),
        _case("vpord aliases its second input", "62f16d29ebc9", vl=True, mask=0x62),
        _case("vpxorq inactive broadcast skips the unmapped page", "6261f5d9ef07", address=end, mask=0),
        _case("vpmaxsd compares opposite signs", "62f275493dda", src1=signed, mask=0x17),
        _case("vpminsq compares signed qwords", "62f2f52939da", src1=signed, mask=0xF, vl=True),
        _case("vpmaxuq keeps the unsigned high bit", "62f2f5893fda", src1=signed, vl=True),
        _case("vpminud compares unsigned dwords", "62f275493bda", src1=signed, mask=0xA),
        _case("vpmulld discards the upper product", "62f2754940da", src1=0x40000001, src2=5),
        _case("vpmuldq sign extends the low dword per qword", "62f2f559285fff",
              src1=signed, address=end, mask=5),
        _case("vpmuludq multiplies even dwords only", "62f1f5a9f4da", src1=signed, mask=5, vl=True),
        _case("vpternlogd uses the old destination as input", "62f3754925c296", mask=0x8841),
        _case("vpternlogq truth table distinguishes source order", "62f3f58925c2e2", vl=True),
        _case("vpcmpeqd writes k0 and clears inactive bits", "62f1754976c2",
              src1=1, src2=1, mask=0x8101),
        _case("vpcmpgtq signed comparison into k2", "62f2f52937d2",
              src2=signed, mask=0xD, vl=True),
        _case("vpcmpd reads k1 before overwriting it", "62f375491fca01", src1=signed, mask=0xB),
        _case("vpcmpuq result clears bits above the xmm width", "62f3f5091ec206",
              src1=signed, mask=0xFF, vl=True),
        _case("vpcmpud true predicate keeps only enabled bits", "62f375591e5f0107",
              mask=0xAAA5, address=end - 8),
        _case("vpcmpq inactive lanes suppress a fault", "62f3f5491f0f00", address=end - 8),
        _case("vpcmpq next active lane faults", "62f3f5491f0f00", address=end - 8, mask=3, fault="load"),
        _case("vptestmd aliases its writemask", "62f2754927ca", mask=0xDEAD),
        _case("vptestnmq unmasked broadcast", "62f2f6582717", address=end - 8),
        _case("vprold wraps an immediate count", "62f1754972ca21", src2=signed),
        _case("vprorq clears the upper register", "62f1f58972c241", src2=signed, vl=True),
        _case("vprolvd rotates lanes independently", "62f2752915da", src2=counts, vl=True, mask=0xFF),
        _case("vprorvq wraps per-lane counts", "62f2f54914da", src2=counts, mask=15),
        _case("vpslld clears at 32 bits", "62f165c972f220", mask=0xFFFF),
        _case("vpsraq replicates the sign above 64", "62f1e52972e244", src2=signed, mask=15, vl=True),
        fixed,
        _case("vpsllq uses one register count for all lanes", "62f1ed49f3c9",
              src1=(17 << 192) | (11 << 128) | (9 << 64) | 3, mask=0xC),
        _case("vpsrlq ignores an inaccessible count with no lanes", "62f1ed49d34fff",
              address=end + 16, mask=0),
        _case("vpsrad sign fills at a large count", "62f17549e2da", src1=signed, mask=0xF),
        _case("vpsllvd clears lanes at 32", "62f2754947da", src2=counts, mask=0xFF),
        _case("vpsravq arithmetic shift at the width", "62f2f54946da",
              src1=(1 << 255) | (1 << 192) | 7, src2=counts, mask=15),
        _case("vpsrlvq logical shift at the width", "62f2f52945da", src2=counts, mask=15, vl=True),
    ]
