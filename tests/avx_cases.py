"""Native-only AVX cases. Every register starts with distinct lower and upper halves."""
from dataclasses import replace

from cases import CF, DATA_BASE, OF, RAX, RDI, RDX, RSP, STACK_TOP, ZF, AvxFeature, AvxState, ExecCase


def avx_cases() -> list[ExecCase]:
    xmm = [int.from_bytes(bytes(range(16 * i, 16 * (i + 1))), "little") for i in range(16)]
    ymmh = tuple(int.from_bytes(bytes((i * i + 7 * j + 128) % 256 for j in range(16)), "little")
                 for i in range(16))
    state = AvxState(ymmh, 0x200008, 0x200010)
    data = bytes(range(33))  # starts at DATA_BASE; the VEX reads start one byte in
    counts = bytearray(data)
    counts[1:9] = (3).to_bytes(8, "little")
    counts[17:25] = (9).to_bytes(8, "little")
    negative_qword = 0x8000000000000000
    negative_low_dword = 0x80000000
    blend_mask_lo = negative_qword | (negative_low_dword << 64)
    blend_mask_hi = negative_low_dword | (negative_qword << 64)

    def case(name: str, code: str, *, features: AvxFeature = AvxFeature(0),
             page_tail: int = 0, invalid: bool = False, string_lengths: bool = False) -> ExecCase:
        regs = [0] * 16
        regs[RSP] = STACK_TOP
        regs[RDI] = DATA_BASE + (4096 - page_tail if page_tail else 0)
        if string_lengths:
            regs[RAX], regs[RDX] = 0x100000002, 0x10000000C
        return ExecCase(name, bytes.fromhex(code), regs, CF | ZF | OF, xmm=xmm,
                        data=data, avx=state, avx_features=features, single=not invalid)

    avx2, aes, pclmul = AvxFeature.AVX2, AvxFeature.AES, AvxFeature.PCLMUL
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
        case("vpshufb ymm stays in each 128-bit lane", "c4e26d00c3", features=avx2),
        replace(case("vpsrlw ymm uses the XMM count for both halves", "c5edd14701", features=avx2),
                data=bytes(counts)),
        case("vpsllw xmm takes its destination from vvvv", "c5e971f303"),
        case("vpslldq ymm shifts independently in both halves", "c5ed73fb04", features=avx2),
        case("vpmovsxbq xmm needs just two source bytes", "c4e2792207", page_tail=2),
        case("vpmovzxbd ymm widens all eight bytes of one XMM", "c4e27d31c3", features=avx2),
        case("vpmovzxbw ymm needs just sixteen source bytes", "c4e27d3007", features=avx2, page_tail=16),
        case("vpshuflw ignores the first source field", "c5fb70c335"),
        case("vmpsadbw ymm consumes different immediate bits in each lane", "c4e36d42c335", features=avx2),
        case("vblendps ymm consumes four immediate bits in each lane", "c4e36d0cc35a"),
        case("vblendpd ymm consumes two immediate bits in each lane", "c4e36d0dc306"),
        case("vshufpd ymm consumes two immediate bits in each lane", "c5edc6c306"),
        case("vinsertps from m32 ignores the source lane field", "c4e369214701e2"),
        case("vpblendvb xmm takes the mask register from is4", "c4e3694cc3b7"),
        case("vpblendvb ymm reads an unaligned memory source", "c4e36d4c4701b0", features=avx2),
        replace(case("vblendvpd ymm uses the sign bit of each qword", "c4e36d4bc3b0"),
                xmm=[*xmm[:11], blend_mask_lo, *xmm[12:]],
                avx=replace(state, ymmh=(*ymmh[:11], blend_mask_hi, *ymmh[12:]))),
        case("vptest xmm accepts an unaligned memory source", "c4e279175701"),
        case("vpcmpestrm retains explicit length semantics and clears ymmh0", "c4e37960470140", string_lengths=True),
        case("vpcmpestri with W=1 uses full length registers", "c4e3f961c300", string_lengths=True),
        case("vpcmpistri writes ecx and preserves all vector registers", "c4e37963c300"),
        case("vmovdqa xmm loads from a 16-byte aligned address", "c5f96f07"),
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
        case("vmovss xmm register store opcode merges from vvvv", "c5ea11da"),
        case("vmovsd xmm memory form clears bits 255:64", "c5fb104701"),
        case("vmovsd to unaligned memory leaves vector registers alone", "c5fb115701"),
        case("vmovhps takes its low half from vvvv", "c5e8164701"),
        case("vmovhlps takes the high source lane into the low destination lane", "c5e812c3"),
        case("vmovddup ymm duplicates a qword independently in each half", "c5ff124701"),
        case("vpinsrb from memory takes the preserved bytes from vvvv", "c4e3692047010a"),
        case("vpmovmskb xmm clears the upper 32 destination bits", "c5f9d7c3", string_lengths=True),
        replace(case("vmovmskpd xmm extracts two sign bits", "c5f950c3"),
                xmm=[*xmm[:3], blend_mask_lo, *xmm[4:]]),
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
    ]
