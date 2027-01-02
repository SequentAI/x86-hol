#define _GNU_SOURCE
#include "cpu_features.h"

#include <setjmp.h>
#include <signal.h>
#include <stdatomic.h>
#include <string.h>
#include <ucontext.h>

#define F (1u << 16)
#define DQ (1u << 17)
#define CD (1u << 28)
#define BW (1u << 30)
#define EVEX_CASES(X) \
  X(vaddps_control, F, 6, "0x62,0xf1,0x74,0x48,0x58,0xc2") \
  X(vaddps_reserved_ll, F, 6, "0x62,0xf1,0x74,0x68,0x58,0xc2") \
  X(vaddps_zero_without_mask, F, 6, "0x62,0xf1,0x74,0xc8,0x58,0xc2") \
  X(vpcmpeqd_mask, F, 6, "0x62,0xf1,0x75,0x49,0x76,0xd1") \
  X(vpcmpeqd_high_mask, F, 6, "0x62,0xe1,0x75,0x49,0x76,0xd1") \
  X(vpsrlw_wig, F | BW, 6, "0x62,0xf1,0xf5,0x48,0xd1,0xc3") \
  X(vpsraw_wig, F | BW, 6, "0x62,0xf1,0xf5,0x48,0xe1,0xc3") \
  X(vpsllw_wig, F | BW, 6, "0x62,0xf1,0xf5,0x48,0xf1,0xc3") \
  X(vpalignr_wig, F | BW, 7, "0x62,0xf3,0xf5,0x48,0x0f,0xc3,0x53") \
  X(vcvtudq2pd_er, F, 6, "0x62,0xf1,0x7e,0x18,0x7a,0xc3") \
  X(vcvtdq2pd_er, F, 6, "0x62,0xf1,0x7e,0x18,0xe6,0xc3") \
  X(vcvtsi2sd_er32, F, 6, "0x62,0xf1,0x77,0x18,0x2a,0xc3") \
  X(vcvtusi2sd_er32, F, 6, "0x62,0xf1,0x77,0x18,0x7b,0xc3") \
  X(vpmovm2b_ext, F | BW, 6, "0x62,0xd2,0x7e,0x48,0x28,0xc3") \
  X(vpmovm2w_ext, F | BW, 6, "0x62,0xd2,0xfe,0x48,0x28,0xc3") \
  X(vpmovm2d_ext, F | DQ, 6, "0x62,0xd2,0x7e,0x48,0x38,0xc3") \
  X(vpmovm2q_ext, F | DQ, 6, "0x62,0xd2,0xfe,0x48,0x38,0xc3") \
  X(vpbroadcastmb2q_ext, F | CD, 6, "0x62,0xd2,0xfe,0x48,0x2a,0xc3") \
  X(vpbroadcastmw2d_ext, F | CD, 6, "0x62,0xd2,0x7e,0x48,0x3a,0xc3")

#define DECLARE(name, features, size, bytes) \
  extern void name(void); \
  __asm__(".pushsection .text\n.type " #name ",@function\n" #name ":\n" \
          ".byte " bytes "\nret\n.size " #name ",.-" #name "\n.popsection\n");
EVEX_CASES(DECLARE)

static const struct probe_case {
  void (*instruction)(void);
  unsigned features;
  unsigned size;
} cases[] = {
#define ENTRY(name, features, size, bytes) {name, features, size},
  EVEX_CASES(ENTRY)
#undef ENTRY
};

static sigjmp_buf resume;
static volatile sig_atomic_t invalid_opcode;
static _Atomic uintptr_t probe_address;

static void illegal_instruction(int sig, siginfo_t *info, void *context) {
  (void)sig;
  const ucontext_t *uc = context;
  invalid_opcode = uc->uc_mcontext.gregs[REG_TRAPNO] == 6 &&
                   (uintptr_t)info->si_addr == atomic_load_explicit(&probe_address, memory_order_relaxed);
  siglongjmp(resume, 1);
}

static int observe(const struct probe_case *test) {
  atomic_store_explicit(&probe_address, (uintptr_t)test->instruction, memory_order_relaxed);
  const unsigned char *word = (const unsigned char *)test->instruction;
  fputs("EVEX ", stdout);
  for (unsigned i = 0; i < test->size; i++) printf("%02x", word[i]);
  if (sigsetjmp(resume, 1) == 0) {
    test->instruction();
    puts(" executed");
    return test->instruction == vaddps_zero_without_mask || test->instruction == vaddps_reserved_ll;
  }
  puts(invalid_opcode ? " #UD" : " unexpected SIGILL");
  return !invalid_opcode || test->instruction == vaddps_control;
}

int main(int argc, char **argv) {
  const int disable = argc == 2 && strcmp(argv[1], "--force-unavailable") == 0;
  if (argc != 1 && !disable) {
    fputs("usage: evex-probe [--force-unavailable]\n", stderr);
    return 2;
  }

  const struct cpu_features cpu = report_cpu_features(stdout);
  if (disable) {
    puts("EVEX unavailable (forced), executed 0 cases");
    return 0;
  }
  const unsigned avx_state = (1u << 27) | (1u << 28);  // OSXSAVE and AVX
  if ((cpu.leaf1_ecx & avx_state) != avx_state ||
      !(cpu.leaf7_ebx & F) || (cpu.xcr0 & 0xe6) != 0xe6) {
    puts("EVEX unavailable (requires AVX-512F and XMM/YMM/opmask/ZMM OS state), executed 0 cases");
    return 0;
  }

  struct sigaction handler = {.sa_sigaction = illegal_instruction, .sa_flags = SA_SIGINFO};
  sigemptyset(&handler.sa_mask);
  if (sigaction(SIGILL, &handler, NULL) != 0) {
    perror("sigaction");
    return 1;
  }
  int failed = 0;
  for (unsigned i = 0; i < sizeof cases / sizeof cases[0]; i++) {
    if ((cpu.leaf7_ebx & cases[i].features) != cases[i].features) {
      printf("EVEX case %u unavailable (CPUID.7.0.EBX needs %08x)\n", i, cases[i].features);
      continue;
    }
    failed |= observe(&cases[i]);
  }
  return failed;
}
