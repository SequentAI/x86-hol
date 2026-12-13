# x87 hardware observations

Run on x86-64 Linux with GCC or Clang:

```sh
cc -O2 -std=c11 -Wall -Wextra -Werror tests/x87_probe.c -o x87-probe
./x87-probe
```

The CPU feature flags come from CPUID. XCR0 separately records the
vector state the OS enables. The CPU signature is CPUID leaf 1 EAX.

Image bytes are in memory order. FXSAVE register slots are 16 bytes
each, with the 80-bit register in the first 10 bytes. Legacy FNSAVE
places eight consecutive 10-byte register values after the environment.
In the arithmetic output, each 80-bit value is printed with the
sign and exponent first, then the significand. `FWAIT` verifies the
pending-exception setup. Trap 16 is the x87 floating-point exception.

FXSAVE buffers in the image probe start filled with `a5` so unwritten
bytes are visible. The save/restore tests use synthetic pointer values.
For live masked instructions, `address` means the instruction or
operand address matched, and `prior` means the saved baseline
matched. `unwritten` means the field kept its initial `a5` bytes. This keeps
randomized addresses out of the records.
