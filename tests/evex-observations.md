# EVEX decode observations

The tier 5 coverage sweep exercises the full v4 AVX-512 XED inventory, including
VEX opmask instructions. It also runs the independent cases in
[evex-boundaries.tsv](evex-boundaries.tsv). APX may extend registers in otherwise
identical forms. The gate checks for those extensions before classifying a form.

XED reports decoded vector and operand element widths, the raw displacement
width, and the effective address width. The LLVM disassembly supplies printed
register identities and sizes, memory size and addressing, scaled displacement,
and decorators. The HOL decoder must also supply the widths in the XED
record when its mnemonic is enabled. In the HOL decoder output, prefix the
structured payload with `EVEX`, followed by the mnemonic, vector length,
mask, zeroing, broadcast factor, rounding code, SAE, and ordered operands.
The instruction length precedes `EVEX`. The remaining payload uses the
fields emitted by `xed_probe operands` with its iform and APX metadata omitted.

[evex-adjudications.tsv](evex-adjudications.tsv) identifies the encodings on
which the tools disagree, the engineering decision for each, and the Intel
manual clause behind it. A rule that drops an ignored bit still requires the
LLVM decode of the canonical encoding to match the raw XED operand record.
The CI check requires the representative case and the positive control to
have run on both Intel and AMD. Native logs provide the observed execution
or invalid-opcode fault alongside the CPU signature and OS-enabled state.

The AMD EPYC 9V74 and Intel Xeon 6973P-C recordings agree. The legal VADDPS
control executed. The two reserved VADDPS encodings faulted with #UD.
The forms with ignored W, rounding or B fields executed on both processors.

- [AMD recording](evex-observations/amd-epyc-9v74-00a10f11.txt)
- [Intel recording](evex-observations/intel-xeon-6973p-c-000a06d1.txt)
