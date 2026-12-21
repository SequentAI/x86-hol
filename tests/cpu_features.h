#ifndef X86_HOL_CPU_FEATURES_H
#define X86_HOL_CPU_FEATURES_H

#include <cpuid.h>
#include <inttypes.h>
#include <stdio.h>
#include <sys/auxv.h>

struct cpu_features {
  unsigned leaf1_ecx;
  unsigned leaf7_ebx;
  unsigned leaf7_ecx;
  unsigned leaf7_1_eax;
  uint64_t xcr0;
  unsigned long fsgsbase;
};

static inline struct cpu_features report_cpu_features(FILE *out) {
  unsigned max_leaf, vendor[3], brand[12] = {0};
  __cpuid(0, max_leaf, vendor[0], vendor[2], vendor[1]);
  if (__get_cpuid_max(0x80000000, NULL) >= 0x80000004)
    for (unsigned i = 0; i < 3; i++)
      __cpuid(0x80000002 + i, brand[4 * i], brand[4 * i + 1], brand[4 * i + 2], brand[4 * i + 3]);
  fprintf(out, "CPU vendor %.12s\nCPU model %.48s\n", (char *)vendor, (char *)brand);

  unsigned signature, unused, c, d;
  unsigned max_subleaf = 0, b7 = 0, c7 = 0, d7 = 0;
  unsigned a71 = 0, d71 = 0;
  __cpuid(1, signature, unused, c, d);
  if (max_leaf >= 7) __cpuid_count(7, 0, max_subleaf, b7, c7, d7);
  if (max_subleaf >= 1) __cpuid_count(7, 1, a71, unused, unused, d71);

  unsigned xcr0_lo = 0, xcr0_hi = 0;
  if (c >> 27 & 1) __asm__("xgetbv" : "=a"(xcr0_lo), "=d"(xcr0_hi) : "c"(0));
  const uint64_t xcr0 = (uint64_t)xcr0_hi << 32 | xcr0_lo;
  const unsigned long fsgsbase = getauxval(AT_HWCAP2) >> 1 & 1;
  fprintf(out, "CPU features avx %u avx2 %u fma %u f16c %u aes %u vaes %u fsgsbase %u "
          "xcr0 %" PRIx64 " hwcap2_fsgsbase %lu\n", c >> 28 & 1, b7 >> 5 & 1, c >> 12 & 1,
          c >> 29 & 1, c >> 25 & 1, c7 >> 9 & 1, b7 & 1, xcr0, fsgsbase);
  fprintf(out, "CPUID 1.eax %08x 1.ecx %08x 1.edx %08x 7.0.eax %08x 7.0.ebx %08x "
          "7.0.ecx %08x 7.0.edx %08x 7.1.eax %08x 7.1.edx %08x\n",
          signature, c, d, max_subleaf, b7, c7, d7, a71, d71);
  fprintf(out, "CPU extensions sha %u gfni %u vaes %u vpclmulqdq %u avx-vnni %u "
          "avx-vnni-int8 %u avx-vnni-int16 %u avx-ifma %u\n", b7 >> 29 & 1, c7 >> 8 & 1,
          c7 >> 9 & 1, c7 >> 10 & 1, a71 >> 4 & 1, d71 >> 4 & 1, d71 >> 10 & 1, a71 >> 23 & 1);
  fprintf(out, "CPU AVX-512 f %u dq %u ifma %u pf %u er %u cd %u bw %u vl %u "
          "vbmi %u vbmi2 %u vnni %u bitalg %u vpopcntdq %u 4vnniw %u 4fmaps %u "
          "vp2intersect %u fp16 %u bf16 %u xcr0_avx512 %u\n",
          b7 >> 16 & 1, b7 >> 17 & 1, b7 >> 21 & 1, b7 >> 26 & 1, b7 >> 27 & 1,
          b7 >> 28 & 1, b7 >> 30 & 1, b7 >> 31 & 1, c7 >> 1 & 1, c7 >> 6 & 1,
          c7 >> 11 & 1, c7 >> 12 & 1, c7 >> 14 & 1, d7 >> 2 & 1, d7 >> 3 & 1,
          d7 >> 8 & 1, d7 >> 23 & 1, a71 >> 5 & 1, (xcr0 & 0xe6) == 0xe6);
  fprintf(out, "CPU x87 fdp_excptn_only %u zero_fcs_fds %u\n", b7 >> 6 & 1, b7 >> 13 & 1);
  return (struct cpu_features){c, b7, c7, a71, xcr0, fsgsbase};
}

#endif
