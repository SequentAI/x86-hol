# x86-hol

An executable HOL4 model of x86-64 user-space instructions. It covers
the general-purpose integer instructions of 64-bit user mode (the
x86-64-v2 base with BMI1, BMI2, ADX, MOVBE and CRC32) and a subset of
SIMD and cryptographic instructions, and rejects unsupported encodings.

`x86Isa` defines instruction decoding and execution over a storage
interface. Its state includes general-purpose and vector registers, the
instruction pointer, six boolean status flags, the direction flag, MXCSR,
FS and GS bases, x87 state, and byte-addressed memory with read, write and execute
permissions.
Each step takes its undefined
flag values from an indexed stream. A REP string instruction does one
iteration per step, decrementing RCX and leaving the instruction pointer
on itself until it finishes.

The SSE floating-point subset includes LDMXCSR/STMXCSR, scalar and
packed binary32 and binary64 arithmetic, comparisons, min/max, ADDSUB,
HADD/HSUB, DPPS/DPPD, ROUND, and floating-point conversions including MMX operands.
HOL4 proves the executable finite arithmetic and integer conversion
routines against `binary_ieee` in all four MXCSR rounding modes.
The model applies denormals-are-zero and flush-to-zero where specified
and preserves sticky exception flags. Floating-point computation
that can raise an SSE exception returns `Fault Unsupported` when any
MXCSR exception mask is clear. RCP and RSQRT leave MXCSR and EFLAGS
untouched.
DPPS and DPPD also fault when a selected input or intermediate is NaN.

The x87 subset covers 80-bit loads and stores, stack and control
instructions, and EMMS. FADD, FSUB, FSUBR, FMUL, FDIV, and
FDIVR cover stack operands and binary32 and binary64 memory operands.
These operations and FSQRT use the precision and rounding controls in
FCW. Arithmetic records masked exceptions in FSW and returns
`Fault Unsupported` for an exception whose mask is clear.
The eight physical 80-bit registers are shared with MMX. The model
derives FSW bits 13:11 from TOP and draws undefined x87 condition
codes from the step's flag stream. Waiting forms return
`Fault Unsupported` for a pending unmasked x87 exception.
MMX packed integer instructions share the SSE lane operations at 64 bits.
An instruction accessing an MMX register checks for a pending unmasked x87
exception, resets TOP and marks all tags valid. A write to an MMX register
sets the high 16 bits to `0xffff`. The memory forms of `CVTPI2PS` and
`CVTPI2PD` preserve x87 state and run with a pending x87 exception.
`EMMS` resets TOP and empties all tags on success.
`FNENI`, `FNDISI`, and `FNSETPM` leave x87 state unchanged on success.
With an unmasked exception pending, hardware behavior varies by CPU.
The model returns `Fault Unsupported` in that state, and the hardware
probe records the observed CPU behavior.

The AVX subset covers VEX-encoded SSE integer operations, vector moves,
floating-point arithmetic, comparisons, conversions, rounding,
approximations and MXCSR operations. It also covers permutes, broadcasts,
128-bit insertion and extraction, variable lane shifts, VPBLENDD,
VTESTPS/PD, VPTEST, vector sign-mask extraction, masked moves, VEX.128 AES
and PCLMULQDQ, VZEROUPPER and VZEROALL.

Packed floating-point operations generally apply the SSE kernels to each
128-bit half. VEX compares use all 32 predicates. Scalar FP instructions
that write XMM merge untouched lanes from the first source register.
Legacy SSE preserves the upper YMM halves. VEX.128 register writes and VEX.256
conversions that narrow to an XMM destination clear the upper half.
Aligned vector loads and stores check the address at the vector width.
F16C widens half-precision inputs exactly, including subnormals with DAZ
set, and narrows single-precision inputs using the immediate's rounding
mode or MXCSR.RC. Narrowing honors DAZ for single-precision inputs and
preserves half-precision subnormal results with FTZ set.

FMA3 covers all three operand orders, with a single rounding of the exact
product and sum. Its scalar forms preserve untouched lanes from the old
destination and ignore the VEX.L bit. NaN priority follows arithmetic
operand order, before sign changes.

AVX2 gathers use signed vector indices and a per-element mask. They
preserve unselected destination elements and clear the mask on success.
The model requires readable memory for all participating lanes and
returns a load fault without a partial register update.

VMASKMOVPS/PD and VPMASKMOVD/Q require readable permissions across the
whole memory operand. Stores also require writable permissions and
preserve the unselected lanes. MASKMOVQ, MASKMOVDQU and VMASKMOVDQU
check the full 8-byte or 16-byte range at RDI or EDI, honor FS and GS
overrides, and write only the selected bytes. This models the faults permitted by
AMD's architecture manual. An access that crosses into a protected
page can fault in the model even when the mask would let it complete
on Intel hardware.

The AVX-512 vector subset covers EVEX VPADDD, VPADDQ, VADDPS, VADDPD,
VMOVDQA32 and VMOVDQU32 at all three vector widths. Register results
apply the write mask and clear bits above the selected width. Masked
memory operands check permissions only for active elements. Aligned moves
also require vector-width alignment whenever a lane is active. Packed FP
adds accumulate exception flags from active lanes. Embedded rounding
overrides MXCSR.RC and suppresses exception faults and updates to the
sticky flags.

VEX-encoded opmask instructions use K0 through K7 as data registers.
The model covers KMOV, KADD, logical operations, KUNPCK, KSHIFTL,
KSHIFTR, KTEST and KORTEST. Writes clear bits above the result width.
KMOV uses the operand width for memory accesses and an unscaled disp8.
KTEST and KORTEST set CF and ZF and clear the other arithmetic flags.

FS and GS overrides add the selected base after effective-address
calculation, including 32-bit truncation. LEA, the implicit stack access,
and ES string destinations retain their unsegmented addresses.
RDFSBASE, RDGSBASE, WRFSBASE, and WRGSBASE assume CR4.FSGSBASE is enabled.
REX.W selects the 64-bit forms. Base writes use 48-bit canonicality.

A run uses a single `x86_cpu` to supply results for zero-source BSF/BSR,
16-bit SHLD/SHRD with a masked count above 16, 16-bit BSWAP, and the
scalar and packed RCP and RSQRT approximations. A proof can assume the
CPU's result as a function of the instruction's operands. For
`F3 + REX.B + 90`, `pause_rexb` selects PAUSE (`SOME T`) or a
register exchange between RAX and R8 at the decoded size (`SOME F`).
The CPU profile also selects, per SHA opcode, whether an unaligned legacy
memory operand faults for alignment or proceeds to a permission-checked
load. Aligned and register SHA forms are independent of that policy.
`default_cpu` leaves the CPU-dependent results and alignment policy
unspecified, so those cases produce `Fault Unsupported`. Any successful
step under `default_cpu` has the same result for every `x86_cpu`.

RCP and RSQRT require a CPU answer for each active lane, with subnormal
inputs converted to signed zero. The model supplies the result for
special values and flushes subnormal RCP results to signed zero. For
ordinary values, the CPU answers carry whatever accuracy assumptions
the proof supplies.

x87 arithmetic and conversions use the binary80 register format. Loads
extend single and double values exactly and stores round to the memory
format under the x87 rounding control. The model records masked exceptions
in the x87 status word and reports unmasked exceptions at the instruction
that raises them. A waiting instruction faults when an unmasked exception
is pending. Comparisons that write RFLAGS preserve C1 with occupied operands
and clear it on masked stack underflow. NaNs take priority over denormal
exceptions in comparisons. `FPREM` and `FPREM1` execute when the exponent
difference is below 64. Larger differences use a CPU-supplied partial
remainder and set C2. Ordinary transcendental results, their rounding
direction and result-dependent exception flags use CPU entries. The model
handles specified special values, the trigonometric range check and x87
stack changes. FBLD converts valid packed decimal digits exactly and
uses a CPU result for invalid digits. FBSTP rounds to an 18-digit packed
decimal integer under FCW.RC.

FLDENV, FNSTENV, FRSTOR and FNSAVE support the 14- and 28-byte
environment formats. The tag word uses physical register order, and
registers in the save image begin at logical ST(0). FXSAVE and FXRSTOR
include XMM0–15 and MXCSR, require 16-byte alignment and preserve the
upper YMM halves. Restores can load a pending x87 exception. The
save-image FIP, FDP, FOP and FCS/FDS fields use CPU assumptions over the
restored pointers and selectors, the last x87 instruction address and
opcode, and the last x87 memory operand address. FXSAVE also takes its
saved MXCSR_MASK from the CPU profile. FXSAVE and FXRSTOR check access
to the full 512-byte operand. FXSAVE writes the first 416 bytes, leaving
the reserved tail and the software-use bytes unchanged. FXRSTOR uses
the same reserved-bit check as LDMXCSR.

`x86IsaCv` instantiates storage with sparse trees and translates `step_cv`
for `cv_eval`. The executable step takes a `finite_cpu` profile and refines
the functional step under `abstract_cpu` for that profile. `CpuFault`
corresponds to `default_cpu`. `CpuDeFacto` preserves the destination of
zero-source BSF/BSR and clears the low word on 16-bit BSWAP.
`CpuApprox` supplies finite lookup tables for RCP and RSQRT.
`CpuPauseRexB` supplies the PAUSE or exchange choice.
`CpuX87` supplies finite lookup tables for x87 CPU-dependent results and
image fields.
`CpuSha` supplies per-opcode unaligned SHA policies.

The conformance theories check decoded instructions and their lengths
against `llvm-objdump`, and check execution and fault outcomes against
observations from x86-64 hardware. `x86UndefinedFlags` records an audit
of undefined flag writes against [s2n-bignum](https://github.com/awslabs/s2n-bignum/blob/main/x86/proofs/x86.ml)
and the Intel instruction set reference.

## Build

With Poly/ML and holbuild on `PATH`, run

```sh
holbuild buildhol
holbuild -j2 --max-heap 4096 build x86HolTheory
holbuild --max-heap 4096 check x86IsaTheory x86IsaCvTheory
```

The execution suites pair each shard of up to 1,024 observations with
its own replay theory. CI audits every case and replay theory and logs
peak resident memory by theory.

To reproduce the observations, use x86-64 Linux with a C compiler and
a CPU supporting the instructions under test. Install `python-zig`
(`pipx install ziglang==0.17.0`) and put `llvm-objdump` on `PATH`.
CI uses the `llvm-tools` component of Rust 1.99.1.

```sh
python3 tests/generate_decode.py --check
python3 tests/generate_exec.py --check
python3 tests/generate_exec.py --fp --check
python3 tests/generate_exec.py --avx --check
python3 tests/generate_exec.py --avx-fp --check
python3 tests/generate_exec.py --f16c --check
python3 tests/generate_exec.py --fma --check
python3 tests/generate_exec.py --x87 --check
python3 tests/generate_exec.py --stateless --check
```

Omit `--check` to regenerate the case and replay theories. `--fp` checks
SSE floating point and requires native x86-64 execution. Both
generation and replay check the relative error of CPU-dependent RCP
and RSQRT lanes and render the committed AMD profile for those lanes.
Native CI compares the rest of each outcome bit-for-bit.
`--avx` checks AVX and AVX2 gathers in separate theories and records the
upper YMM halves and FS/GS bases.
It requires native x86-64 Linux with AVX, AVX2, AES, PCLMULQDQ, XSAVE
and user-mode FSGSBASE.
`--avx-fp` also checks the FP result, rounding, comparison flags,
MXCSR and unmasked SIMD faults on the native CPU. The separate
`--f16c` suite also checks both half-precision conversion instructions.
`--fma` requires FMA3 and checks each form, fused rounding, special values
and MXCSR. `--x87` checks 80-bit physical registers, TOP, tags, the
control word, defined status bits, and MXCSR preservation on native
x86-64 Linux. It exercises every arithmetic form, precision and rounding
control, pending exceptions, and masked stack faults. For an unmasked
arithmetic exception it checks that native FWAIT traps with the
corresponding flag set, then replays the model's fault at the arithmetic
instruction. The CPU-dependent x87 and save-image cases replay the
recorded AMD and Intel profiles. Native runners check their vendor's
results and the partial-remainder equation.

`--stateless` checks SHA, 256-bit VAES and VPCLMULQDQ, GFNI and AVX-VNNI.
It compares native results on x86-64 Linux for each case the CPU and OS
support and reports feature skips for the others. The HOL replay still
checks every case against the committed native observations. Unaligned
SHA replays check both observed CPU policies for each opcode and verify
that the default CPU faults on the instruction. Other cases require
agreement across all recorded CPUs that support them. Each observation
binds the instruction bytes and length, input state, defined output
fields and recording CPU's CPUID and XCR0 values to the native outcome.
Use `--stateless --recorded --check` to check the generated HOL sources
without running on x86-64 Linux. To capture observations for the sets a
runner supports, use `--stateless --record-native DIR`.

### Rattle reference replay

CI also compares the committed execution observations with the executable
[Rattle x86 model](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56/x86-model)
at revision `3237c1496bb7566637d2bacf51c67d8c984d4e56`. The HOL replay
theories check the same observations. Both the measured-chip and manual
profiles run with fixed responses to unspecified choices and the tests'
defined-field masks.

With Elan installed, check out the pinned Rattle dependency and run from
the x86-hol root:

```sh
git clone https://github.com/anthropics/rattle.git ../rattle
git -C ../rattle checkout --detach 3237c1496bb7566637d2bacf51c67d8c984d4e56
(cd ../rattle/x86-model/x86-user/lean && lake build X86User)
python3 tests/rattle_replay.py ../rattle/x86-model/x86-user/lean
```

The replay checks the 16 documented differences at unmasked SIMD and x87
exception boundaries against their exact recorded fields. A changed or
missing expected difference or any unexpected difference fails the check.
The CI job caches the pinned Lean library builds.

## Coverage

`tools/x86_coverage.py` measures the decoder against [Intel XED](https://github.com/intelxed/xed),
independently of the test cases. It sweeps the 64-bit encoding space,
groups the words XED accepts by instruction form (iform), decodes a
sample of each form in HOL4 and with `llvm-objdump`, and reports, per
tier of the instruction set, the forms the model covers and any word it
accepts that XED or `llvm-objdump` rejects or reads differently. Words
that XED and the model read alike but `llvm-objdump` alone rejects, such
as some valid legacy prefix orders, are listed apart as reference
disagreements. It fetches and builds XED at a pinned commit on first use.
CI runs the sweep and requires coverage of all tier-4 forms (x87, MMX,
FXSAVE and FXRSTOR). For tiers 2 through 4, any intentional coverage gap
must have a reason in `LEFT_OUT`. The seven tier-3 LOCK forms using
opcode `82` must remain unreachable in 64-bit mode. The separate
stateless group requires coverage of SHA, VEX.256 VAES and VPCLMULQDQ,
GFNI, AVX_GFNI and AVX_VNNI.

```sh
python3 tools/x86_coverage.py --json coverage.json
```

The [AVX-512 check](tests/evex-observations.md) compares structured
operands against XED and LLVM for every enabled mnemonic, including the
VEX opmask instructions. It also tracks the remaining x86-64-v4 forms.

```sh
python3 tools/x86_coverage.py --evex
```

## License

[BSD 3-Clause](LICENSE).
