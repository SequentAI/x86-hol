from cases import DATA_BASE, FLAG_MASK, MXCSR_RESET, RAX, RSP, STACK_TOP, ExecCase


def fp_cases() -> list[ExecCase]:
    cases: list[ExecCase] = []

    def add(name: str, code: str, a: int = 0, b: int = 0, *,
            mxcsr: int = MXCSR_RESET, data: bytes = b"", offset: int = 0,
            data_prot: str = "rw", single: bool = True) -> None:
        regs = [0] * 16
        regs[RAX], regs[RSP] = DATA_BASE + offset, STACK_TOP
        xmm = [a, b] + [0] * 14
        cases.append(ExecCase(name, bytes.fromhex(code), regs, FLAG_MASK, data=data,
                              xmm=xmm, mxcsr=mxcsr, data_prot=data_prot, single=single))

    control = (0xDFC5).to_bytes(4, "little")
    add("ldmxcsr from unaligned m32, then stmxcsr", "0f ae 10 0f ae 58 04",
        data=bytes(1) + control + bytes(4), offset=1, single=False)
    add("stmxcsr to unaligned m32 with masks clear", "0f ae 18",
        mxcsr=0xE045, data=bytes(5), offset=1)
    add("ldmxcsr from unreadable m32", "0f ae 10", data=control, data_prot="")
    add("stmxcsr to unwritable m32", "0f ae 18", data=control, data_prot="r")

    for suffix, prefix, bits, scalar in (
        ("ps", "", 32, False), ("pd", "66", 64, False),
        ("ss", "f3", 32, True), ("sd", "f2", 64, True),
    ):
        frac = 23 if bits == 32 else 52
        neg_zero = 1 << (bits - 1)
        infinity = neg_zero - (1 << frac)
        qnan = infinity | (1 << (frac - 1)) | 3
        snan = infinity | 5
        neg_sub = neg_zero | 1
        one = ((1 << (bits - frac - 2)) - 1) << frac
        upper = (0x123456789ABCDEF0123456789ABCDEF0 >> bits) << bits

        # Scalar forms must preserve the upper lanes. Packed forms also test
        # a denormal and an invalid operand in different lanes.
        left = upper | qnan if scalar else qnan | (1 << bits)
        right = 1 if scalar else 1 | (one << bits)
        normal_left = upper | neg_zero if scalar else neg_zero | (one << bits)
        normal_right = 0 if scalar else (neg_zero | (one - 1)) << bits
        for imm in range(8):
            add(f"cmp{suffix} predicate {imm} with NaN", f"{prefix} 0f c2 c1 {imm:02x}",
                left, right, mxcsr=MXCSR_RESET | 0x20)
            add(f"cmp{suffix} predicate {imm} on ordered operands", f"{prefix} 0f c2 c1 {imm:02x}",
                normal_left, normal_right)
            if scalar:
                for desc, a, b in (("less", neg_zero | one, one), ("greater", one, neg_zero | one)):
                    add(f"cmp{suffix} predicate {imm} with destination {desc}",
                        f"{prefix} 0f c2 c1 {imm:02x}", upper | a, b)
        src = (neg_sub | (snan << bits)) if not scalar else neg_sub
        add(f"cmp{suffix} memory source with DAZ", f"{prefix} 0f c2 00 04",
            normal_left, mxcsr=MXCSR_RESET | 0x40,
            data=bytes(1 if scalar else 0) + src.to_bytes(bits // 8 if scalar else 16, "little"),
            offset=1 if scalar else 0)

        for op, opcode in (("min", "5d"), ("max", "5f")):
            mnemonic = op + suffix
            register_code = f"{prefix} 0f {opcode} c1"
            add(f"{mnemonic} selects second signed zero", register_code,
                upper, neg_zero)
            add(f"{mnemonic} compares infinities", register_code,
                upper | (neg_zero | infinity), infinity)
            add(f"{mnemonic} selects second SNaN unchanged", register_code,
                upper | one, snan)
            add(f"{mnemonic} with NaN and a denormal", register_code,
                upper | qnan, neg_sub)
            add(f"{mnemonic} with NaN and a denormal under DAZ", register_code,
                upper | qnan, neg_sub, mxcsr=MXCSR_RESET | 0x40)
            add(f"{mnemonic} with denormal and normal", register_code,
                upper | neg_sub, one)
            if not scalar:
                add(f"{mnemonic} compares upper lanes from m128", f"{prefix} 0f {opcode} 00",
                    upper, data=(one << (128 - bits)).to_bytes(16, "little"))

        if scalar:
            comis_prefix = "" if bits == 32 else "66"
            for op, opcode in (("ucomis", "2e"), ("comis", "2f")):
                mnemonic = op + suffix[-1]
                for label, a, b in (
                    ("equal signed zeros", neg_zero, 0), ("less", neg_zero | one, one),
                    ("greater", infinity, one), ("QNaN with subnormal", qnan, 1),
                    ("SNaN second", one, snan), ("subnormal with zero", neg_sub, 0),
                ):
                    add(f"{mnemonic} {label}", f"{comis_prefix} 0f {opcode} c1", upper | a, b)
                add(f"{mnemonic} unaligned source under DAZ", f"{comis_prefix} 0f {opcode} 00",
                    0, data=b"\0" + neg_sub.to_bytes(bits // 8, "little"), offset=1,
                    mxcsr=MXCSR_RESET | 0x40)
        else:
            add(f"cmp{suffix} unaligned m128 faults", f"{prefix} 0f c2 00 00",
                data=bytes(17), offset=1)
            add(f"min{suffix} unreadable m128 faults", f"{prefix} 0f 5d 00",
                data=bytes(16), data_prot="")

    return cases
