#include <stdint.h>
#include <stdio.h>
#include <cpuid.h>

typedef uint32_t bits128 __attribute__((vector_size(16)));

static const uint32_t reset = 0x1f80;
static const bits128 zero = {0};
static const bits128 sub = {1};
static const bits128 neg_sub = {0x80000001};
static const bits128 one = {0x3f800000};
static const bits128 qnan = {0x7fc00011};
static const bits128 snan = {0x7f800022};

#define PROBE(label, insn, left, right, initial) do {                               \
    const bits128 a = (left), b = (right);                                      \
    const uint32_t in_mxcsr = (initial);                                            \
    bits128 out;                                                               \
    uint32_t mxcsr;                                                            \
    uint64_t flags;                                                            \
    __asm__ volatile ("ldmxcsr %[in]; movups %[a], %%xmm0;"                     \
                      "movups %[b], %%xmm1; pushq $0xad7; popfq;" insn ";"                          \
                      "movups %%xmm0, %[out]; stmxcsr %[csr];"                 \
                      "ldmxcsr %[reset]; pushfq; popq %[flags]"                 \
                      : [out] "=m" (out), [csr] "=m" (mxcsr),                   \
                        [flags] "=r" (flags)                                   \
                      : [a] "m" (a), [b] "m" (b), [in] "m" (in_mxcsr),         \
                        [reset] "m" (reset)                                    \
                      : "xmm0", "xmm1", "rax", "cc", "memory");                 \
    printf("%-32s in=%04x out=%08x:%08x:%08x:%08x mxcsr=%04x flags=%03x\n",      \
           label, in_mxcsr, out[3], out[2], out[1], out[0], mxcsr,               \
           (unsigned)(flags & 0x8d5));                                        \
} while (0)

#define SRC "%%xmm1, %%xmm0"

int main(void)
{
    unsigned eax, ebx, ecx, edx;
    __cpuid(0, eax, ebx, ecx, edx);
    printf("CPU vendor %.4s%.4s%.4s\n", (char *)&ebx, (char *)&edx, (char *)&ecx);

    const bits128 min32 = {0x00800000}, neg_min32 = {0x80800000};
    const bits128 min64 = {0, 0x00100000}, neg_min64 = {0, 0x80100000};
    const bits128 half32 = {0x3f000000}, inexact32 = {0x3f000001};
    const bits128 half64 = {0, 0x3fe00000}, inexact64 = {1, 0x3fe00000};
    const bits128 nans = {0x7fc00011, 0xffc00022, 0x7f800033, 0x7fc00044};
    const bits128 reversed = {0xffc00022, 0x7fc00011, 0x7fc00044, 0x7f800033};
    const bits128 packed_sub = {0, 1};
    const bits128 nans64 = {1, 0x7ff80000, 2, 0xfff80000};
    const bits128 neg_qnan64 = {1, 0xfff80000};

    for (uint32_t c = reset; c <= (reset | 0x8000); c += 0x8000) {
        PROBE("mulss exact tiny", "mulss " SRC, min32, half32, c);
        PROBE("mulss inexact tiny", "mulss " SRC, neg_min32, inexact32, c);
        PROBE("mulsd exact tiny", "mulsd " SRC, neg_min64, half64, c);
        PROBE("mulsd inexact tiny", "mulsd " SRC, min64, inexact64, c);
    }
    PROBE("haddps QNaN/SNaN order", "haddps " SRC, nans, reversed, reset);
    PROBE("haddps reverse", "haddps " SRC, reversed, nans, reset);
    PROBE("haddpd QNaN order", "haddpd " SRC, nans64, nans64, reset);
    PROBE("hsubps NaN order", "hsubps " SRC, nans, reversed, reset);
    PROBE("sqrtsd negative QNaN", "sqrtsd " SRC, zero, neg_qnan64, reset);

    for (uint32_t c = reset; c <= (reset | 0x40); c += 0x40) {
        PROBE("roundss subnormal up", "roundss $2, " SRC, zero, sub, c);
        PROBE("roundss subnormal up mute", "roundss $10, " SRC, zero, sub, c);
        PROBE("roundss subnormal down", "roundss $1, " SRC, zero, neg_sub, c);
        PROBE("roundss subnormal down mute", "roundss $9, " SRC, zero, neg_sub, c);
        PROBE("minss +sub/+0", "minss " SRC, sub, zero, c);
        PROBE("minss +0/-sub", "minss " SRC, zero, neg_sub, c);
        PROBE("maxss +0/+sub", "maxss " SRC, zero, sub, c);
        PROBE("maxss -sub/+0", "maxss " SRC, neg_sub, zero, c);
        PROBE("minss QNaN/-sub", "minss " SRC, qnan, neg_sub, c);
        PROBE("maxss SNaN/-sub", "maxss " SRC, snan, neg_sub, c);
        PROBE("cvtss2si subnormal up", "cvtss2si %%xmm1, %%eax; movd %%eax, %%xmm0",
              zero, sub, c | 0x4000);
        PROBE("cvttss2si subnormal", "cvttss2si %%xmm1, %%eax; movd %%eax, %%xmm0",
              zero, neg_sub, c);
    }

    PROBE("addss QNaN/sub", "addss " SRC, qnan, sub, reset);
    PROBE("addss sub/SNaN", "addss " SRC, sub, snan, reset);
    PROBE("mulss zero/sub", "mulss " SRC, zero, sub, reset);
    PROBE("divss sub/zero", "divss " SRC, sub, zero, reset);
    PROBE("divss zero/sub", "divss " SRC, zero, sub, reset);
    PROBE("cmpeqss QNaN/sub", "cmpss $0, " SRC, qnan, sub, reset);
    PROBE("cmpltss QNaN/sub", "cmpss $1, " SRC, qnan, sub, reset);
    PROBE("cmpeqss sub/SNaN", "cmpss $0, " SRC, sub, snan, reset);
    PROBE("cmpeqss zero/sub", "cmpss $0, " SRC, zero, sub, reset);
    PROBE("cmpeqps QNaN and sub lanes", "cmpps $0, " SRC, qnan, packed_sub, reset);
    PROBE("cmpltps QNaN and sub lanes", "cmpps $1, " SRC, qnan, packed_sub, reset);
    PROBE("ucomiss QNaN/sub", "ucomiss " SRC, qnan, sub, reset);
    PROBE("comiss QNaN/sub", "comiss " SRC, qnan, sub, reset);
    PROBE("ucomiss SNaN/sub", "ucomiss " SRC, snan, sub, reset);
    PROBE("ucomiss zero/sub", "ucomiss " SRC, zero, sub, reset);
    PROBE("minss sub/SNaN", "minss " SRC, sub, snan, reset);
    PROBE("cmp imm 0x00", "cmpps $0x00, " SRC, qnan, one, reset);
    PROBE("cmp imm 0x08", "cmpps $0x08, " SRC, qnan, one, reset);
    PROBE("cmp imm 0x10", "cmpps $0x10, " SRC, qnan, one, reset);
    PROBE("cmp imm 0x07", "cmpps $0x07, " SRC, qnan, one, reset);
    PROBE("cmp imm 0x27", "cmpps $0x27, " SRC, qnan, one, reset);
    PROBE("cmp imm 0x47", "cmpps $0x47, " SRC, qnan, one, reset);
    PROBE("cmp imm 0x87", "cmpps $0x87, " SRC, qnan, one, reset);
    PROBE("cmp imm 0xff", "cmpps $0xff, " SRC, qnan, one, reset);
}
