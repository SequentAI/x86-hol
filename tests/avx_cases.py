"""Native-only AVX cases. Every register starts with distinct lower and upper halves."""
from dataclasses import replace
from random import Random

from cases import (
    AF,
    CF,
    DATA_BASE,
    MASK64,
    OF,
    PF,
    RAX,
    RBX,
    RDI,
    RDX,
    RSI,
    RSP,
    SF,
    STACK_TOP,
    ZF,
    CpuFeature,
    AvxState,
    ExecCase,
    lanes32,
    lanes64,
)

__all__ = ["avx_cases", "gather_cases"]

_XMM = tuple(int.from_bytes(bytes(range(16 * i, 16 * (i + 1))), "little") for i in range(16))
_AVX_STATE = AvxState(
    tuple(int.from_bytes(bytes((i * i + 7 * j + 128) % 256 for j in range(16)), "little")
          for i in range(16)),
    0x200008,
    0x200010,
)


def avx_cases() -> list[ExecCase]:
    xmm = list(_XMM)
    state = _AVX_STATE
    ymmh = state.ymmh
    data = bytes(range(33))  # starts at DATA_BASE; the VEX reads start one byte in
    counts = bytearray(data)
    counts[1:9] = (3).to_bytes(8, "little")
    counts[17:25] = (9).to_bytes(8, "little")
    negative_qword = 0x8000000000000000
    negative_low_dword = 0x80000000
    blend_mask_lo = negative_qword | (negative_low_dword << 64)
    blend_mask_hi = negative_low_dword | (negative_qword << 64)
    byte_mask = int.from_bytes(bytes((0, 0x80)) * 8, "little")
    blend_xmm = [*xmm[:11], byte_mask, *xmm[12:]]
    shuffle_control = int.from_bytes(bytes(15 - i if i % 2 else 0x80 for i in range(16)), "little")
    store_lo = xmm[2].to_bytes(16, "little")
    store_hi = ymmh[2].to_bytes(16, "little")

    def case(name: str, code: str, *, features: CpuFeature = CpuFeature(0),
             page_tail: int = 0, invalid: bool = False, string_lengths: bool = False) -> ExecCase:
        regs = [0] * 16
        regs[RSP] = STACK_TOP
        regs[RDI] = DATA_BASE + (4096 - page_tail if page_tail else 0)
        if string_lengths:
            regs[RAX], regs[RDX] = 0x100000002, 0x10000000C
        return ExecCase(name, bytes.fromhex(code), regs, CF | ZF | OF, xmm=xmm,
                        data=data, avx=state, required_features=features, single=not invalid)

    avx2, aes, pclmul = CpuFeature.AVX2, CpuFeature.AES, CpuFeature.PCLMUL
    fs_offset = replace(state, fs_base=8)
    fs_read = replace(state, fs_base=0x1234FEDCBA98)
    return [
        case("legacy pxor preserves upper halves", "660fefc1"),
        case("vpxor xmm clears its upper half (C5, extended destination)", "c569efcb"),
        case("vpxor ymm writes both halves (C4, three extended registers)", "c4412defcb", features=avx2),
        case("vpxor xmm reads unaligned memory", "c5e9ef4701"),
        case("vpxor ymm reads unaligned memory", "c5edef4701", features=avx2),
        case("vpxor ymm faults when the upper half is unreadable", "c5edef07", features=avx2, page_tail=16),
        case("vpblendw xmm reuses the immediate lane mask", "c4e3690ec3a5"),
        case("vpblendw ymm applies the immediate mask to both halves", "c4e36d0ec3a5", features=avx2),
        case("vzeroupper leaves the lower halves intact", "c5f877"),
        case("vzeroall clears both halves", "c5fc77"),
        case("vpaddw reads both source registers", "c5e9fdc3"),
        replace(case("vpshufb ymm shuffles and zeroes bytes within the upper lane", "c4e26d00c3", features=avx2),
                avx=replace(state, ymmh=(*ymmh[:3], shuffle_control, *ymmh[4:]))),
        replace(case("vpsrlw ymm uses the XMM count for both halves", "c5edd14701", features=avx2),
                data=bytes(counts)),
        case("vpsllw xmm takes its destination from vvvv", "c5e971f303"),
        case("vpslldq ymm shifts independently in both halves", "c5ed73fb04", features=avx2),
        # [RSP+6] reads the last two bytes of the stack page from its initial word.
        replace(case("vpmovsxbq xmm sign-extends two distinct bytes at the page boundary", "c4e27922442406"),
                ret_addr=0x2281000000000000, expected_xmm=(0, 0x22FFFFFFFFFFFFFF81)),
        case("vpmovzxbd ymm widens all eight bytes of one XMM", "c4e27d31c3", features=avx2),
        replace(case("vpmovzxbw ymm widens sixteen source bytes at the page boundary", "c4e27d304424f8",
                     features=avx2), ret_addr=0x8877665544332211),
        case("vpshuflw ignores the first source field", "c5fb70c335"),
        case("vmpsadbw ymm consumes different immediate bits in each lane", "c4e36d42c335", features=avx2),
        case("vblendps ymm consumes four immediate bits in each lane", "c4e36d0cc35a"),
        case("vblendpd ymm consumes two immediate bits in each lane", "c4e36d0dc306"),
        case("vshufpd ymm consumes two immediate bits in each lane", "c5edc6c306"),
        case("vinsertps from m32 ignores the source lane field", "c4e369214701e2"),
        replace(case("vpblendvb xmm takes mixed mask bits from is4", "c4e3694cc3b7"), xmm=blend_xmm),
        replace(case("vpblendvb ymm reads an unaligned memory source", "c4e36d4c4701b0", features=avx2),
                xmm=blend_xmm),
        replace(case("vblendvpd ymm uses the sign bit of each qword", "c4e36d4bc3b0"),
                xmm=[*xmm[:11], blend_mask_lo, *xmm[12:]],
                avx=replace(state, ymmh=(*ymmh[:11], blend_mask_hi, *ymmh[12:]))),
        case("vptest xmm accepts an unaligned memory source", "c4e279175701"),
        case("vpcmpestrm retains explicit length semantics and clears ymmh0", "c4e37960470140", string_lengths=True),
        case("vpcmpestri with W=1 uses full length registers", "c4e3f961c300", string_lengths=True),
        case("vpcmpistri writes ecx and preserves all vector registers", "c4e37963c300"),
        case("vmovdqa xmm accepts a 16-byte aligned address at offset 16", "c5f96f4710"),
        case("vmovdqa ymm loads from a 32-byte aligned address", "c5fd6f07"),
        case("vmovaps ymm rejects a 16-byte aligned source", "c5fc284710"),
        case("vmovdqu xmm accepts an unaligned source", "c5fa6f4701"),
        case("vmovdqu ymm accepts an unaligned source", "c5fe6f4701"),
        case("vmovntdqa ymm accepts aligned memory", "c4e27d2a07", features=avx2),
        case("vmovdqu xmm stores only the lower half", "c5fa7f5701"),
        case("vmovdqu ymm stores both halves", "c5fe7f5701"),
        case("vmovntdq ymm rejects a misaligned destination", "c5fde75710"),
        case("vmovups xmm clears the destination upper half", "c5f810c3"),
        case("vmovups ymm register store opcode reverses ModRM operands", "c5fc11da"),
        case("vmovd xmm takes a scalar from an integer register", "c5f96ec7"),
        case("vmovq xmm register form clears bits 255:64", "c5fa7ec3"),
        case("vmovss xmm register form merges from vvvv", "c5ea10c3"),
        case("vmovss xmm register store opcode merges from vvvv", "c5f211da"),
        case("vmovsd xmm memory form clears bits 255:64", "c5fb104701"),
        case("vmovsd to unaligned memory leaves vector registers alone", "c5fb115701"),
        case("vmovhps takes its low half from vvvv", "c5e8164701"),
        case("vmovhlps takes the high source lane into the low destination lane", "c5e812c3"),
        case("vmovddup ymm duplicates a qword independently in each half", "c5ff124701"),
        case("vpinsrb from memory takes the preserved bytes from vvvv", "c4e3692047010a"),
        replace(case("vpmovmskb xmm extracts mixed sign bits and clears the high GPR bits", "c5f9d7c3",
                     string_lengths=True), xmm=[*xmm[:3], byte_mask, *xmm[4:]],
                expected_reg=(RAX, 0xAAAA)),
        replace(case("vmovmskpd xmm extracts two sign bits", "c5f950c3"),
                xmm=[*xmm[:3], blend_mask_lo, *xmm[4:]]),
        replace(case("vmovmskpd ymm extracts four sign bits", "c5fd50c3", string_lengths=True),
                xmm=[*xmm[:3], blend_mask_lo, *xmm[4:]],
                avx=replace(state, ymmh=ymmh[:3] + (blend_mask_hi,) + ymmh[4:]),
                expected_reg=(RAX, 0x9)),
        replace(case("vmovmskps ymm extracts eight sign bits", "c5fc50c3", string_lengths=True),
                xmm=[*xmm[:3], blend_mask_lo, *xmm[4:]],
                avx=replace(state, ymmh=ymmh[:3] + (blend_mask_hi,) + ymmh[4:]),
                expected_reg=(RAX, 0x96)),
        replace(case("vpmovmskb ymm extracts 32 sign bits", "c5fdd7c3",
                     features=avx2, string_lengths=True),
                xmm=[*xmm[:3], ((1 << 128) - 1) ^ byte_mask, *xmm[4:]],
                avx=replace(state, ymmh=ymmh[:3] + (byte_mask,) + ymmh[4:]),
                expected_reg=(RAX, 0xAAAA5555)),
        replace(case("vptest ymm register checks CF in the upper half", "c4e27d17c1"),
                xmm=[0] * 16, avx=replace(state, ymmh=(0, 1) + ymmh[2:])),
        replace(case("vptest ymm unaligned memory checks ZF in the upper half", "c4e27d174701"),
                xmm=[0] * 16, avx=replace(state, ymmh=(1,) + ymmh[1:]),
                data=bytes(17) + b"\x01" + bytes(15)),
        replace(case("vptest ymm faults when the upper half is unreadable", "c4e27d1707", page_tail=16),
                expected_fault="load"),
        replace(case("vmaskmovdqu writes selected bytes at RDI", "c5f9f7d3"),
                xmm=[*xmm[:3], byte_mask, *xmm[4:]],
                expected_data=(0, bytes(store_lo[i] if i % 2 else data[i] for i in range(16)))),
        case("vpclmulqdq xmm selects different source qwords", "c4e36944c310", features=pclmul),
        case("vpclmulqdq xmm accepts an unaligned memory source", "c4e36944470101", features=pclmul),
        case("vaesimc register", "c4e279dbc3", features=aes),
        case("vaesimc unaligned memory", "c4e279db4701", features=aes),
        case("vaeskeygenassist register", "c4e379dfc301", features=aes),
        case("vaeskeygenassist unaligned memory", "c4e379df47011b", features=aes),
        case("vaesenc register", "c4e269dcc3", features=aes),
        case("vaesenc unaligned memory", "c4e269dc4701", features=aes),
        case("vaesenclast register", "c4e269ddc3", features=aes),
        case("vaesenclast unaligned memory", "c4e269dd4701", features=aes),
        case("vaesdec register", "c4e269dec3", features=aes),
        case("vaesdec unaligned memory", "c4e269de4701", features=aes),
        case("vaesdeclast register", "c4e269dfc3", features=aes),
        case("vaesdeclast unaligned memory", "c4e269df4701", features=aes),
        case("vaesimc with a non-reserved vvvv faults", "c4e269dbc3", features=aes, invalid=True),
        case("vaesimc with L set faults", "c4e27ddbc3", features=aes, invalid=True),
        case("vblendvpd with W set faults", "c4e3ed4bc3b0", invalid=True),
        case("vmovss memory store with a non-reserved vvvv faults", "c5ea115701", invalid=True),
        case("vpsllw immediate with a memory source faults", "c5e9713703", invalid=True),
        case("vmovdqa xmm rejects an unaligned source", "c5f96f4701"),
        replace(case("vmovdqa xmm stores at a 16-byte aligned address at offset 16", "c5f97f5710"),
                expected_data=(16, store_lo)),
        replace(case("vmovdqa ymm stores both halves at a 32-byte aligned address", "c5fd7f17"),
                expected_data=(0, store_lo + store_hi)),
        case("vmovdqa xmm rejects an unaligned destination", "c5f97f5701"),
        # LLVM reports DS for the first order and rejects 66-prefixed EAX.
        # Check those sequences against native execution.
        replace(case("DS after FS on MOV", "643e8a0790"),
                avx=fs_offset, single=False, expected_reg=(RAX, 8)),
        replace(case("DS before FS on MOV", "3e648a07"), avx=fs_offset, expected_reg=(RAX, 8)),
        replace(case("66-prefixed RDFSBASE writes EAX", "66f30faec090"),
                avx=fs_read, single=False, expected_reg=(RAX, 0xFEDCBA98)),
    ] + segment_cases() + lane_cases(xmm, state, data) + _arithmetic_cases()


def _arithmetic_cases() -> list[ExecCase]:
    rng = Random(25522)
    edges = (0, 1, (1 << 63) - 1, 1 << 63, MASK64)
    cases = []
    for index in range(32):
        regs = [rng.getrandbits(64) for _ in range(16)]
        regs[RSP] = STACK_TOP
        if index < len(edges):
            regs[RAX] = edges[index]
        xmm = [rng.getrandbits(128) for _ in range(16)]
        state = AvxState(tuple(rng.getrandbits(128) for _ in range(16)))
        data = bytes(rng.getrandbits(8) for _ in range(64))
        flags = rng.getrandbits(12) & (CF | PF | AF | ZF | SF | OF)
        cases.append(ExecCase(
            f"addq register arithmetic with full vector state {index}",
            bytes.fromhex("4801d8"), regs, flags, data=data,
            ret_addr=0x100200, stack_watch=8, xmm=xmm, avx=state,
            expected_reg=(RAX, (regs[RAX] + regs[RBX]) & MASK64),
        ))
    return cases


def lane_cases(xmm: list[int], state: AvxState, data: bytes) -> list[ExecCase]:
    regs = [0] * 16
    regs[RSP], regs[RDI] = STACK_TOP, DATA_BASE
    avx2 = CpuFeature.AVX2

    def case(name: str, code: str, *, features: CpuFeature = avx2) -> ExecCase:
        return ExecCase(name, bytes.fromhex(code), regs, CF | ZF | OF | PF | AF | SF,
                        data=data, xmm=xmm, avx=state, required_features=features)

    indices = [xmm[0], lanes32([7, 4, 0, 2]), *xmm[2:]]
    indices_hi = replace(state, ymmh=(state.ymmh[0], lanes32([2, 1, 6, 3]), *state.ymmh[2:]))
    pd_control = [*xmm[:2], lanes64([1, 2]), *xmm[3:]]
    pd_control_hi = replace(state, ymmh=(*state.ymmh[:2], lanes64([2, 1]), *state.ymmh[3:]))
    shift_data = lanes32([0x80000001, 0x7fffffff, 0xfffffff0, 0x11223344])
    shift_counts = lanes32([1, 33, 2, 0])
    shifts = [xmm[0], shift_data, shift_counts, *xmm[3:]]
    shifts_hi = replace(state, ymmh=(state.ymmh[0], shift_data, lanes32([32, 4, 0, 7]), *state.ymmh[3:]))
    count_data = b"\x00" + (8).to_bytes(8, "little") + (64).to_bytes(8, "little") + data[17:]
    test_ps = [xmm[0], 0x7fffffff, 0x7fffffff, *xmm[3:]]
    test_ps_hi = replace(state, ymmh=(state.ymmh[0], 1 << 31, (1 << 31) | (1 << 63), *state.ymmh[3:]))
    test_pd = [xmm[0], 1 << 31, 1 << 63, *xmm[3:]]
    mask = [xmm[0], (1 << 31) | (1 << 127), *xmm[2:]]
    mask_hi = replace(state, ymmh=(state.ymmh[0], (1 << 63) | (1 << 95), *state.ymmh[2:]))
    avx = CpuFeature.AVX
    return [
        case("vperm2f128 selects a high half and zeros the low half", "c4e37506c218", features=avx),
        case("vperm2i128 crosses the source halves and zeros the high half", "c4e37546c293"),
        replace(case("vpermd indexes all eight dwords", "c4e27536c2"), xmm=indices, avx=indices_hi),
        replace(case("vpermps reads all 32 bytes of an unaligned source", "c4e275164701"),
                xmm=indices, avx=indices_hi),
        case("vpermq reverses all four qwords", "c4e3fd00c21b"),
        case("vpermpd selects across unaligned memory halves", "c4e3fd01470127"),
        case("vpermilps immediate applies the same controls to both halves", "c4e37d04c21b", features=avx),
        case("vpermilpd immediate uses different high-half controls", "c4e37d05c206", features=avx),
        replace(case("vpermilps variable stays within each half", "c4e2750cc2", features=avx),
                xmm=[*xmm[:2], lanes32([3, 0, 2, 1]), *xmm[3:]],
                avx=replace(state, ymmh=(*state.ymmh[:2], lanes32([1, 3, 0, 2]), *state.ymmh[3:]))),
        replace(case("vpermilpd variable uses bit one of each qword", "c4e2750dc2", features=avx),
                xmm=pd_control, avx=pd_control_hi),
        case("vbroadcastss reads one dword from unaligned memory", "c4e279184701", features=avx),
        case("vbroadcastss takes the low dword of an XMM source", "c4e27d18c2"),
        case("vbroadcastsd takes the low qword of an XMM source", "c4e27d19c2"),
        case("vbroadcastf128 duplicates an unaligned 16-byte source", "c4e27d1a4701", features=avx),
        case("vbroadcasti128 duplicates sixteen bytes", "c4e27d5a4701"),
        case("vpbroadcastb uses only the low source byte", "c4e27d78c2"),
        case("vpbroadcastw reads a word from unaligned memory", "c4e279794701"),
        case("vpbroadcastd writes both destination halves", "c4e27d58c2"),
        case("vpbroadcastq writes a clean upper half in its XMM form", "c4e27959c2"),
        case("vinsertf128 replaces the upper half", "c4e37518c281", features=avx),
        case("vinserti128 replaces the low half from memory", "c4e37538470180"),
        case("vextractf128 selects the upper half and clears the destination upper half", "c4e37d19c881",
             features=avx),
        case("vextracti128 stores exactly the selected half", "c4e37d394f0101"),
        replace(case("vpsllvd uses unsigned per-dword counts in both halves", "c4e27547c2"),
                xmm=shifts, avx=shifts_hi),
        replace(case("vpsllvq reads two different qword counts", "c4e2f1474701"), data=count_data),
        replace(case("vpsrlvd shifts negative-looking dwords logically", "c4e27145c2"), xmm=shifts),
        replace(case("vpsrlvq uses the unmasked qword count", "c4e2f545c2"),
                xmm=[*xmm[:2], lanes64([8, 64]), *xmm[3:]],
                avx=replace(state, ymmh=(*state.ymmh[:2], lanes64([4, 65]), *state.ymmh[3:]))),
        replace(case("vpsravd copies the sign on large counts", "c4e27546c2"), xmm=shifts, avx=shifts_hi),
        case("vpblendd uses different immediate bits in each half", "c4e37502c2a5"),
        replace(case("vtestps uses the upper sign bits", "c4e27d0eca", features=avx),
                xmm=test_ps, avx=test_ps_hi),
        replace(case("vtestpd ignores dword signs and distinguishes CF and ZF", "c4e2790fca", features=avx),
                xmm=test_pd),
        replace(case("vmaskmovps load clears unselected dwords", "c4e2712c4701", features=avx), xmm=mask),
        replace(case("vmaskmovps store preserves unselected dwords in both halves", "c4e2752e5701",
                     features=avx), xmm=mask, avx=mask_hi),
        replace(case("vmaskmovpd load selects the qword sign bits", "c4e2752d4701", features=avx),
                xmm=mask, avx=mask_hi),
        replace(case("vmaskmovpd store leaves a qword with only its low dword sign set", "c4e2712f5701",
                     features=avx), xmm=mask),
        replace(case("vpmaskmovd load checks the upper mask independently", "c4e2758c4701"),
                xmm=mask, avx=mask_hi),
        replace(case("vpmaskmovd store leaves zero-mask dwords untouched", "c4e2718e5701"), xmm=mask),
        replace(case("vpmaskmovq load clears unselected qwords", "c4e2f18c4701"), xmm=mask),
        replace(case("vpmaskmovq store masks both halves", "c4e2f58e5701"), xmm=mask, avx=mask_hi),
    ]


def gather_cases() -> list[ExecCase]:
    xmm = _XMM
    state = _AVX_STATE
    regs = [0] * 16
    regs[RSP], regs[13] = STACK_TOP, DATA_BASE + 16
    data = bytes(range(64))
    cases = []
    for opcode, integer, floating in ((0x90, "vpgatherdd", "vgatherdps"),
                                      (0x90, "vpgatherdq", "vgatherdpd"),
                                      (0x91, "vpgatherqd", "vgatherqps"),
                                      (0x91, "vpgatherqq", "vgatherqpd")):
        wide_element = integer.endswith("q")
        pack_index = lanes64 if opcode == 0x91 else lanes32
        pack_data = lanes64 if wide_element else lanes32
        sign = 1 << (63 if wide_element else 31)
        lanes_per_half = 2 if wide_element else 4
        hi = (*state.ymmh[:11], pack_data([8, sign, 9, sign][:lanes_per_half]),
              pack_index([-1, 6, 1, 4] if opcode == 0x90 else [7, 0]), *state.ymmh[13:])
        for l in (0, 1):
            vex = 0x21 | (wide_element << 7) | (l << 2)
            first_mask = 3 if not l and (wide_element or opcode == 0x91) else sign | 3
            lo = [*xmm[:11], pack_data([first_mask, sign, 7, sign][:lanes_per_half]),
                  pack_index([3, -2] if opcode == 0x91 else [3, -2, 7, 0]), *xmm[13:]]
            for op, name in ((opcode, integer), (opcode + 2, floating)):
                code = bytes([0xC4, 0x02, vex, op, 0x54, 0xA5, 0xFD])
                cases.append(ExecCase(f"{name} VEX.{128 << l} with a partial mask and signed indices",
                                      code, regs, CF | ZF | OF, data=data, xmm=lo,
                                      avx=replace(state, ymmh=hi), required_features=CpuFeature.AVX2))

    gather = cases[0]
    assert gather.avx is not None
    wide_base = [*regs[:13], regs[13] + (1 << 32), *regs[14:]]
    cases.append(replace(gather, name="gather truncates the scaled effective address under 67",
                         code=b"\x67" + gather.code, regs=wide_base))
    cases.append(replace(gather, name="gather adds the FS segment base",
                         code=b"\x64" + gather.code, avx=replace(gather.avx, fs_base=8)))
    base_free = replace(gather, name="gather without a base uses vector index 4",
                        code=bytes.fromhex("c4e27192046510002000"),
                        xmm=[xmm[0], gather.xmm[11], *xmm[2:4], gather.xmm[12], *xmm[5:]])
    cases.append(base_free)
    cases.append(replace(base_free, name="gather faults on a selected unreadable element",
                         xmm=[*base_free.xmm[:4], lanes32([3, 4096, 7, 0]), *xmm[5:]]))
    return cases


def segment_cases() -> list[ExecCase]:
    state = AvxState(fs_base=8, gs_base=16)
    data = bytes(range(64))
    wide_base = 0x1234FEDCBA98
    dirty = 0xA00000000

    def case(name: str, code: str, *, rax: int = 0, rbx: int = 0,
             rdi: int = DATA_BASE, rsi: int = DATA_BASE) -> ExecCase:
        regs = [0] * 16
        regs[RAX], regs[RBX], regs[RDI], regs[RSI], regs[RSP] = rax, rbx, rdi, rsi, STACK_TOP
        return ExecCase(name, bytes.fromhex(code), regs, CF | ZF | OF, data=data, avx=state)

    cases = []
    for seg, prefix, offset in (("FS", "64", 8), ("GS", "65", 16)):
        bases = replace(state, fs_base=wide_base) if seg == "FS" else replace(state, gs_base=wide_base)
        rd = "c0" if seg == "FS" else "c8"
        wr = "d0" if seg == "FS" else "d8"
        mask_data = b"\xA5" * 16
        cases += [
            replace(case(f"{seg} ModRM load with 67", prefix + "678a07", rdi=dirty + DATA_BASE),
                    expected_reg=(RAX, offset)),
            replace(case(f"{seg} ModRM store", prefix + "8807", rax=0xE1),
                    expected_data=(offset, b"\xE1")),
            replace(case(f"{seg} moffs64 load", prefix + "a00000200000000000"),
                    expected_reg=(RAX, offset)),
            replace(case(f"{seg} moffs32 store", prefix + "67a200002000", rax=0xE2),
                    expected_data=(offset, b"\xE2")),
            replace(case(f"{seg} XLAT with 67", prefix + "67d7", rax=1, rbx=dirty + DATA_BASE),
                    expected_reg=(RAX, offset + 1)),
            replace(case(f"{seg} MOVS uses flat ES destination", prefix + "67a4",
                         rsi=dirty + DATA_BASE, rdi=dirty + DATA_BASE + 32),
                    expected_data=(32, bytes([offset]))),
            replace(case(f"{seg} MASKMOVDQU with 67", prefix + "67660ff7c1", rdi=dirty + DATA_BASE),
                    xmm=[int.from_bytes(mask_data, "little"), (1 << 128) - 1] + [0] * 14,
                    expected_data=(offset, mask_data)),
            replace(case(f"{seg} VMASKMOVDQU with 67", prefix + "67c5f9f7c1", rdi=dirty + DATA_BASE),
                    xmm=[int.from_bytes(mask_data, "little"),
                         int.from_bytes(bytes((0x00, 0x80)) * 8, "little")] + [0] * 14,
                    expected_data=(offset, bytes(mask_data[i] if i % 2 else data[offset + i]
                                                 for i in range(16)))),
            replace(case(f"RD{seg}BASE r32 zero-extends", "f30fae" + rd, rax=0xAAAA55555555AAAA),
                    avx=bases, expected_reg=(RAX, wide_base & 0xFFFFFFFF)),
            replace(case(f"RD{seg}BASE r64", "f3480fae" + rd),
                    avx=bases, expected_reg=(RAX, wide_base)),
            case(f"WR{seg}BASE r32 zero-extends", "f30fae" + wr, rax=0x40000000FEDCBA98),
            case(f"WR{seg}BASE r64", "f3480fae" + wr, rax=0xFFFF800012345678),
        ]
    cases += [
        replace(case("GS after FS on MOV", "64658a07"), expected_reg=(RAX, 16)),
        replace(case("FS after GS on MOV", "65648a07"), expected_reg=(RAX, 8)),
        replace(case("FS base is added after 32-bit address truncation", "64678a07",
                     rdi=dirty + DATA_BASE),
                avx=replace(state, fs_base=0x100000008)),
        replace(case("LEA ignores FS", "6467488d07", rdi=dirty + DATA_BASE),
                expected_reg=(RAX, DATA_BASE)),
        replace(case("STOS ignores FS", "64aa", rax=0xE3), expected_data=(0, b"\xE3")),
        case("SCAS ignores GS", "65ae"),
        replace(case("PUSH ignores FS", "6450", rax=0x1122334455667788), stack_watch=16),
        replace(case("FS BT wraps the bit-string offset before adding the base", "64670fa307",
                     rax=32, rdi=0xFFFFFFFC), avx=replace(state, fs_base=DATA_BASE),
                undefined=OF | SF | AF | PF),
        case("GS override before VEX", "6567c5e9ef4701", rdi=dirty + DATA_BASE),
        case("non-canonical WRFSBASE faults", "f3480faed0", rax=0x4000000000000000),
    ]
    return cases
