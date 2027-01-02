/* Runs x86-64 test cases on the host CPU (x86-64 Linux only).

   Reads fixed-size cases from stdin (layout: struct test_case below, written
   by generate_exec.py), and for each one maps the code, data and stack pages
   at fixed addresses, loads all sixteen registers, XMM0..XMM15 and the flags,
   jumps to the entry point, and stops at the first int3 (the code page is
   filled with 0xCC) or fault. Prints one line per case:
     reached <rip> <rax> ... <r15> <flags> <xmm0> ... <xmm15> <mxcsr> <data> <stack>
     fault fetch|load|store|divide|simd|alignment|unsupported <mxcsr> <data> <stack>
   in hex, where rip is the int3's address, flags keeps CF PF AF ZF SF DF OF,
   data is the DATA_SIZE bytes at DATA_BASE and stack the STACK_WINDOW bytes
   at the top of the stack page, where the case stopped. An x87 case
   appends its stop address and the x87 portion of the signal frame.
   AVX-512 cases use an extended outcome with the complete data and stack
   pages. An unsupported case prints "skip <missing feature mask>". */
#define _GNU_SOURCE
#include "cpu_features.h"
#include <setjmp.h>
#include <signal.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <ucontext.h>

#define PAGE 4096UL
#define CODE_BASE 0x100000UL
#define DATA_BASE 0x200000UL
#define STACK_BASE 0x300000UL
#define FLAG_MASK 0x8d5UL /* CF PF AF ZF SF OF: the flags a case sets */
#define OUTCOME_MASK 0xcd5UL /* and DF: the flags an outcome records */
#define DATA_SIZE 256
#define X87_DATA_SIZE 1024
#define FRSTOR_SIZE 108
#define FXSAVE_X87_SIZE 160
#define STACK_WINDOW 128
#define XSAVE_SW_BYTES 464
#define XSAVE_HEADER 512
#define XSAVE_HEADER_END 576
#define XSAVE_MAGIC 0x46505853U
#define XSAVE_END_MAGIC 0x46505845U
#define XFEATURE_AVX512 0xe6U
#define XFEATURE_YMM (1U << 2)

enum cpu_feature {
  AVX = 1U << 0, AVX2 = 1U << 1, AES = 1U << 2, PCLMUL = 1U << 3, F16C = 1U << 4,
  FMA = 1U << 5, SHA = 1U << 6, GFNI = 1U << 7, VAES = 1U << 8,
  VPCLMULQDQ = 1U << 9, AVX_VNNI = 1U << 10, FSGSBASE = 1U << 11,
  AVX512F = 1U << 12, AVX512DQ = 1U << 13, AVX512CD = 1U << 14,
  AVX512BW = 1U << 15, AVX512VL = 1U << 16
};

enum setup_flag {
  LOAD_YMM = 1U << 0, SET_SEGMENTS = 1U << 1, LOAD_ZMM = 1U << 2
};

struct test_case {
  uint8_t code[PAGE];
  uint8_t data[PAGE];
  uint8_t stack[PAGE];
  uint64_t regs[16];
  uint64_t rflags;
  uint64_t rip;
  uint32_t data_prot;
  uint32_t stack_prot;
  uint8_t xmm[16][16];
  uint32_t mxcsr;
  uint32_t required_features;
  uint8_t ymmh[16][16];
  uint64_t fs_base;
  uint64_t gs_base;
  uint8_t x87[FRSTOR_SIZE];
  uint32_t observe_x87;
  uint64_t setup;
};

struct evex_state {
  uint8_t high256[16][32];
  uint8_t high16[16][64];
  uint64_t masks[8];
};

struct context {
  uint64_t regs[16];
  uint64_t rflags;
  uint64_t rip;
  uint8_t ymm[16][32];
  uint32_t mxcsr;
  uint32_t setup;
  uint64_t fs_base;
  uint64_t gs_base;
  uint8_t x87[FRSTOR_SIZE];
  uint32_t observe_x87;
  const uint8_t *xsave;
};

_Static_assert(offsetof(struct context, ymm) == 144 &&
               offsetof(struct context, mxcsr) == 656 &&
               offsetof(struct context, setup) == 660 &&
               offsetof(struct context, fs_base) == 664 &&
               offsetof(struct context, gs_base) == 672 &&
               offsetof(struct context, x87) == 680 &&
               offsetof(struct context, observe_x87) == 788 &&
               offsetof(struct context, xsave) == 792, "enter context layout");

void enter(struct context *context);
void *jump_target;

__asm__(
    ".text\n"
    ".globl enter\n"
    "enter:\n"
    "  fninit\n"
    "  cmpl $0, 788(%rdi)\n"
    "  je 0f\n"
    "  frstor 680(%rdi)\n"
    "0:\n"
    "  ldmxcsr 656(%rdi)\n"
    "  testl $4, 660(%rdi)\n"
    "  jz 4f\n"
    "  movq 792(%rdi), %rcx\n"
    "  movl $0xe6, %eax\n"
    "  xorl %edx, %edx\n"
    "  xrstor64 (%rcx)\n"
    "  jmp 2f\n"
    "4:\n"
    "  testl $1, 660(%rdi)\n"
    "  je 1f\n"
    "  .irp i,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15\n"
    "    vmovdqu (144 + 32*\\i)(%rdi), %ymm\\i\n"
    "  .endr\n"
    "  jmp 2f\n"
    "1:\n"
    "  .irp i,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15\n"
    "    movdqu (144 + 32*\\i)(%rdi), %xmm\\i\n"
    "  .endr\n"
    "2:\n"
    "  testl $2, 660(%rdi)\n"
    "  je 3f\n"
    "  movq 664(%rdi), %rax\n"
    "  wrfsbase %rax\n"
    "  movq 672(%rdi), %rax\n"
    "  wrgsbase %rax\n"
    "3:\n"
    "  pushq 128(%rdi)\n"
    "  popfq\n"
    "  movq 136(%rdi), %rax\n"
    "  movq %rax, jump_target(%rip)\n"
    "  movq 8(%rdi), %rcx\n"
    "  movq 16(%rdi), %rdx\n"
    "  movq 24(%rdi), %rbx\n"
    "  movq 40(%rdi), %rbp\n"
    "  movq 48(%rdi), %rsi\n"
    "  movq 64(%rdi), %r8\n"
    "  movq 72(%rdi), %r9\n"
    "  movq 80(%rdi), %r10\n"
    "  movq 88(%rdi), %r11\n"
    "  movq 96(%rdi), %r12\n"
    "  movq 104(%rdi), %r13\n"
    "  movq 112(%rdi), %r14\n"
    "  movq 120(%rdi), %r15\n"
    "  movq 32(%rdi), %rsp\n"
    "  movq 0(%rdi), %rax\n"
    "  movq 56(%rdi), %rdi\n"
    "  jmp *jump_target(%rip)\n");

static sigjmp_buf resume;
static int caught_signal;
static mcontext_t caught_context;
/* XMM0..XMM15 as the signal frame saved them; copied here because the frame
   is gone after siglongjmp. */
static struct _libc_xmmreg caught_xmm[16];
static uint32_t caught_mxcsr;
static uint8_t caught_x87[FXSAVE_X87_SIZE];
static struct _libc_xmmreg caught_ymmh[16];
static unsigned ymmh_offset;
static int caught_ymmh_valid;
static struct evex_state caught_evex;
static const char *caught_xsave_error;
static uint8_t alternate_stack[1 << 16];

struct xsave_component {
  unsigned index;
  size_t offset;
  size_t size;
};

static struct xsave_component ymmh_component = {2, 0, sizeof caught_ymmh};
static struct xsave_component mask_component = {5, 0, sizeof caught_evex.masks};
static struct xsave_component high256_component = {6, 0, sizeof caught_evex.high256};
static struct xsave_component high16_component = {7, 0, sizeof caught_evex.high16};
static struct xsave_component *const evex_components[] = {
  &ymmh_component, &mask_component, &high256_component, &high16_component
};
static size_t evex_xsave_size;
static volatile sig_atomic_t active_setup;
static volatile uint64_t harness_fs __attribute__((used)), harness_gs __attribute__((used));
static uint64_t caught_fs, caught_gs;

void signal_entry(int signal, siginfo_t *info, void *context);

/* Restore the harness bases before entering any C (including its prologue). */
__asm__(
    ".text\n"
    ".globl signal_entry\n"
    ".type signal_entry,@function\n"
    "signal_entry:\n"
    "  xorl %ecx, %ecx\n"
    "  xorl %r8d, %r8d\n"
    "  testl $2, active_setup(%rip)\n"
    "  je 1f\n"
    "  rdfsbase %rcx\n"
    "  rdgsbase %r8\n"
    "  movq harness_fs(%rip), %rax\n"
    "  wrfsbase %rax\n"
    "  movq harness_gs(%rip), %rax\n"
    "  wrgsbase %rax\n"
    "1:\n"
    "  jmp on_signal\n"
    ".size signal_entry, .-signal_entry\n");

static void capture_ymmh(const uint8_t *fpstate) {
  uint32_t magic;
  uint64_t xfeatures, xstate_bv;
  memcpy(&magic, fpstate + XSAVE_SW_BYTES, sizeof magic);
  memcpy(&xfeatures, fpstate + XSAVE_SW_BYTES + 8, sizeof xfeatures);
  caught_ymmh_valid = magic == XSAVE_MAGIC && (xfeatures & XFEATURE_YMM);
  if (!caught_ymmh_valid) return;
  memcpy(&xstate_bv, fpstate + XSAVE_HEADER, sizeof xstate_bv);
  if (xstate_bv & XFEATURE_YMM)
    memcpy(caught_ymmh, fpstate + ymmh_offset, sizeof caught_ymmh);
  else
    memset(caught_ymmh, 0, sizeof caught_ymmh);
}

/* Linux x86-64 signals use a standard (non-compacted) XSAVE area. */
static const char *capture_evex(const uint8_t *fpstate) {
  const uintptr_t frame = (uintptr_t)fpstate;
  const uintptr_t begin = (uintptr_t)alternate_stack;
  const uintptr_t end = begin + sizeof alternate_stack;
  if (frame < begin || frame > end - XSAVE_HEADER_END || frame % 64)
    return "missing or misaligned XSAVE area";

  uint32_t magic, extended_size, xstate_size, end_magic;
  uint64_t xfeatures, xstate_bv, xcomp_bv;
  memcpy(&magic, fpstate + XSAVE_SW_BYTES, sizeof magic);
  if (magic != XSAVE_MAGIC) return "missing XSAVE magic";
  memcpy(&extended_size, fpstate + XSAVE_SW_BYTES + 4, sizeof extended_size);
  memcpy(&xfeatures, fpstate + XSAVE_SW_BYTES + 8, sizeof xfeatures);
  memcpy(&xstate_size, fpstate + XSAVE_SW_BYTES + 16, sizeof xstate_size);
  if (extended_size > end - frame || extended_size < sizeof end_magic ||
      xstate_size != extended_size - sizeof end_magic || xstate_size < evex_xsave_size)
    return "invalid XSAVE size";
  memcpy(&end_magic, fpstate + xstate_size, sizeof end_magic);
  if (end_magic != XSAVE_END_MAGIC) return "missing XSAVE end magic";
  if ((xfeatures & XFEATURE_AVX512) != XFEATURE_AVX512)
    return "missing XMM/YMM/opmask/ZMM components";

  memcpy(&xstate_bv, fpstate + XSAVE_HEADER, sizeof xstate_bv);
  memcpy(&xcomp_bv, fpstate + XSAVE_HEADER + 8, sizeof xcomp_bv);
  if (xcomp_bv || (xstate_bv & ~xfeatures))
    return "unsupported XSAVE header";
  void *const destinations[] = {
    caught_ymmh, caught_evex.masks, caught_evex.high256, caught_evex.high16
  };
  for (size_t i = 0; i < sizeof destinations / sizeof destinations[0]; i++) {
    const struct xsave_component *component = evex_components[i];
    if (xstate_bv & (UINT64_C(1) << component->index))
      memcpy(destinations[i], fpstate + component->offset, component->size);
    else
      memset(destinations[i], 0, component->size);
  }
  return NULL;
}

__attribute__((used))
static void on_signal(int signal, siginfo_t *info, void *context, uint64_t fs, uint64_t gs) {
  caught_fs = fs;
  caught_gs = gs;
  (void)info;
  caught_signal = signal;
  caught_context = ((ucontext_t *)context)->uc_mcontext;
  if (active_setup & LOAD_ZMM) {
    caught_xsave_error = capture_evex((const uint8_t *)caught_context.fpregs);
    if (caught_xsave_error) siglongjmp(resume, 1);
  }
  memcpy(caught_xmm, caught_context.fpregs->_xmm, sizeof caught_xmm);
  caught_mxcsr = caught_context.fpregs->mxcsr;
  memcpy(caught_x87, caught_context.fpregs, sizeof caught_x87);
  if ((active_setup & LOAD_YMM) && !(active_setup & LOAD_ZMM)) capture_ymmh((const uint8_t *)caught_context.fpregs);
  siglongjmp(resume, 1);
}

static void fail(const char *what) {
  perror(what);
  exit(2);
}

static void print_hex(const uint8_t *bytes, size_t size) {
  for (size_t i = 0; i < size; i++) printf("%02x", bytes[i]);
}

static void print_bytes(uintptr_t base, size_t size) {
  if (mprotect((void *)(base & ~(PAGE - 1)), PAGE, PROT_READ)) fail("mprotect");
  putchar(' ');
  print_hex((const uint8_t *)base, size);
}

static void load_page(uintptr_t base, const uint8_t *bytes, int prot) {
  if (mprotect((void *)base, PAGE, PROT_READ | PROT_WRITE)) fail("mprotect");
  memcpy((void *)base, bytes, PAGE);
  if (mprotect((void *)base, PAGE, prot)) fail("mprotect");
}

/* XCR0 says whether the OS saves XMM and YMM state; HWCAP2 whether the
   kernel enabled CR4.FSGSBASE for user code. */
static uint32_t available_features(int force_unavailable) {
  const struct cpu_features cpu = report_cpu_features(stderr);
  const unsigned c = cpu.leaf1_ecx, b7 = cpu.leaf7_ebx, c7 = cpu.leaf7_ecx;
  const int avx = (c >> 28 & 1) && (cpu.xcr0 & 6) == 6;
  if (avx) {
    unsigned unused_a, unused_c, unused_d;
    __cpuid_count(0xD, 2, unused_a, ymmh_offset, unused_c, unused_d);
  }
  const unsigned avx_state = (1U << 27) | (1U << 28);
  const int evex = !force_unavailable && (c & avx_state) == avx_state &&
                   (b7 & (1U << 16)) && (cpu.xcr0 & XFEATURE_AVX512) == XFEATURE_AVX512;
  return (evex ? AVX512F |
                  ((b7 >> 17 & 1) ? AVX512DQ : 0) |
                  ((b7 >> 28 & 1) ? AVX512CD : 0) |
                  ((b7 >> 30 & 1) ? AVX512BW : 0) |
                  ((b7 >> 31 & 1) ? AVX512VL : 0) : 0) |
         (avx ? AVX : 0) | ((b7 >> 5 & 1) ? AVX2 : 0) |
         ((c >> 25 & 1) ? AES : 0) | ((c >> 1 & 1) ? PCLMUL : 0) |
         ((c >> 29 & 1) ? F16C : 0) | ((c >> 12 & 1) ? FMA : 0) |
         ((b7 >> 29 & 1) ? SHA : 0) | ((c7 >> 8 & 1) ? GFNI : 0) |
         ((c7 >> 9 & 1) ? VAES : 0) | ((c7 >> 10 & 1) ? VPCLMULQDQ : 0) |
         ((cpu.leaf7_1_eax >> 4 & 1) ? AVX_VNNI : 0) | (cpu.fsgsbase ? FSGSBASE : 0);
}

static void print_vectors(const struct _libc_xmmreg regs[16]) {
  for (int i = 0; i < 16; i++) {
    const uint32_t *lanes = regs[i].element;
    printf(" %08x%08x%08x%08x", lanes[3], lanes[2], lanes[1], lanes[0]);
  }
}

static void prepare_evex_layout(void) {
  size_t previous_end = XSAVE_HEADER_END;
  for (size_t i = 0; i < sizeof evex_components / sizeof evex_components[0]; i++) {
    struct xsave_component *component = evex_components[i];
    unsigned size, offset, c, d;
    __cpuid_count(0xD, component->index, size, offset, c, d);
    if (size != component->size || offset < previous_end ||
        offset > sizeof alternate_stack - size || (c & 1)) {
      fprintf(stderr, "unsupported XSAVE component %u (offset %u, size %u)\n",
              component->index, offset, size);
      exit(2);
    }
    component->offset = offset;
    previous_end = offset + size;
  }
  evex_xsave_size = previous_end;
}

static void prepare_evex_image(uint8_t *image, const struct test_case *test,
                               const struct evex_state *state) {
  memcpy(image + offsetof(struct _libc_fpstate, mxcsr), &test->mxcsr, sizeof test->mxcsr);
  memcpy(image + offsetof(struct _libc_fpstate, _xmm), test->xmm, sizeof test->xmm);
  const void *const sources[] = {test->ymmh, state->masks, state->high256, state->high16};
  uint64_t in_use = 1U << 1;
  for (size_t i = 0; i < sizeof sources / sizeof sources[0]; i++) {
    const struct xsave_component *component = evex_components[i];
    const uint8_t *bytes = sources[i];
    memcpy(image + component->offset, bytes, component->size);
    for (size_t j = 0; j < component->size; j++)
      if (bytes[j]) {
        in_use |= UINT64_C(1) << component->index;
        break;
      }
  }
  memcpy(image + XSAVE_HEADER, &in_use, sizeof in_use);
}

static const char *fault_name(void) {
  const long long trap = caught_context.gregs[REG_TRAPNO];
  if (caught_signal == SIGSEGV && trap == 14) {
    uint64_t error = (uint64_t)caught_context.gregs[REG_ERR];
    return error & 16 ? "fetch" : error & 2 ? "store" : "load";
  }
  if (caught_signal == SIGSEGV && trap == 13) return "alignment";
  if (caught_signal == SIGFPE && trap == 0) return "divide";
  if (caught_signal == SIGFPE && trap == 19) return "simd";
  if (caught_signal == SIGFPE && trap == 16) return "x87";
  if (caught_signal == SIGILL && trap == 6) return "unsupported";
  return NULL;
}

/* Kernel gregs indices of RAX..R15 in ModRM register order. */
static const int gpr_order[] = {REG_RAX, REG_RCX, REG_RDX, REG_RBX, REG_RSP, REG_RBP,
                                REG_RSI, REG_RDI, REG_R8,  REG_R9,  REG_R10, REG_R11,
                                REG_R12, REG_R13, REG_R14, REG_R15};

static void print_gprs_and_flags(void) {
  for (int i = 0; i < 16; i++)
    printf(" %llx", (unsigned long long)caught_context.gregs[gpr_order[i]]);
  printf(" %llx", (unsigned long long)(caught_context.gregs[REG_EFL] & OUTCOME_MASK));
}

static void print_evex(uint64_t rip) {
  const char *fault = caught_signal == SIGTRAP ? "-" : fault_name();
  if (fault == NULL) {
    fprintf(stderr, "unexpected EVEX signal %d, trap %lld at %#" PRIx64 "\n",
            caught_signal, (long long)caught_context.gregs[REG_TRAPNO], rip);
    exit(2);
  }
  printf("evex %s %" PRIx64, fault, rip);
  print_gprs_and_flags();
  putchar(' ');
  for (int i = 0; i < 16; i++) {
    print_hex((const uint8_t *)&caught_xmm[i], sizeof caught_xmm[i]);
    print_hex((const uint8_t *)&caught_ymmh[i], sizeof caught_ymmh[i]);
    print_hex(caught_evex.high256[i], sizeof caught_evex.high256[i]);
  }
  for (int i = 0; i < 16; i++) print_hex(caught_evex.high16[i], sizeof caught_evex.high16[i]);
  putchar(' ');
  print_hex((const uint8_t *)caught_evex.masks, sizeof caught_evex.masks);
  printf(" %" PRIx64 " %" PRIx64 " %x ", caught_fs, caught_gs, caught_mxcsr);
  print_hex(caught_x87, sizeof caught_x87);
  print_bytes(DATA_BASE, PAGE);
  print_bytes(STACK_BASE, PAGE);
  putchar('\n');
}

int main(int argc, char **argv) {
  const int force_unavailable = argc == 2 && strcmp(argv[1], "--force-evex-unavailable") == 0;
  if (argc != 1 && !force_unavailable) {
    fputs("usage: native_harness [--force-evex-unavailable]\n", stderr);
    return 2;
  }
  const uint32_t available = available_features(force_unavailable);
  if (available & AVX512F) prepare_evex_layout();
  fprintf(stderr, "Native feature mask %x\n", available);
  /* A line per case, so a run that stalls shows the case it stalled on. */
  setvbuf(stdout, NULL, _IOLBF, 0);
  /* Each page is followed by an inaccessible one, as in the model's test
     states, so an access running past a page faults. */
  const uintptr_t bases[] = {CODE_BASE, DATA_BASE, STACK_BASE};
  for (int i = 0; i < 3; i++)
    if (mmap((void *)bases[i], PAGE, PROT_READ | PROT_WRITE,
             MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE, -1, 0) != (void *)bases[i] ||
        mmap((void *)(bases[i] + PAGE), PAGE, PROT_NONE,
             MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE, -1, 0) != (void *)(bases[i] + PAGE))
      fail("mmap");

  stack_t alternate = {.ss_sp = alternate_stack, .ss_size = sizeof alternate_stack};
  if (sigaltstack(&alternate, NULL)) fail("sigaltstack");
  struct sigaction action = {.sa_sigaction = signal_entry, .sa_flags = SA_SIGINFO | SA_ONSTACK};
  sigemptyset(&action.sa_mask);
  const int signals[] = {SIGTRAP, SIGSEGV, SIGBUS, SIGILL, SIGFPE};
  for (int i = 0; i < 5; i++)
    if (sigaction(signals[i], &action, NULL)) fail("sigaction");

  static struct test_case test;
  static struct context context;
  static struct evex_state evex;
  _Alignas(64) static uint8_t evex_image[sizeof alternate_stack];
  while (fread(&test, sizeof test, 1, stdin) == 1) {
    if ((test.setup & LOAD_ZMM) && fread(&evex, sizeof evex, 1, stdin) != 1) {
      fputs("truncated EVEX input\n", stderr);
      return 2;
    }
    const uint32_t required = test.required_features |
                              ((test.setup & LOAD_ZMM) ? AVX512F : 0) |
                              ((test.setup & LOAD_YMM) ? AVX : 0) |
                              ((test.setup & SET_SEGMENTS) ? FSGSBASE : 0);
    const uint32_t missing = required & ~available;
    if (missing) {
      printf("skip %x\n", missing);
      continue;
    }
    load_page(CODE_BASE, test.code, PROT_READ | PROT_EXEC);
    load_page(DATA_BASE, test.data, (int)test.data_prot);
    load_page(STACK_BASE, test.stack, (int)test.stack_prot);
    memcpy(context.regs, test.regs, sizeof context.regs);
    for (int i = 0; i < 16; i++) {
      memcpy(context.ymm[i], test.xmm[i], 16);
      memcpy(context.ymm[i] + 16, test.ymmh[i], 16);
    }
    context.rflags = 0x202 | (test.rflags & FLAG_MASK);
    context.rip = test.rip;
    context.mxcsr = test.mxcsr;
    context.setup = test.setup;
    context.fs_base = test.fs_base;
    context.gs_base = test.gs_base;
    memcpy(context.x87, test.x87, sizeof context.x87);
    context.observe_x87 = test.observe_x87 || (test.setup & LOAD_ZMM);
    if (test.setup & LOAD_ZMM) {
      prepare_evex_image(evex_image, &test, &evex);
      context.xsave = evex_image;
    }
    if (sigsetjmp(resume, 1) == 0) {
      if (test.setup & SET_SEGMENTS)
        __asm__ volatile ("rdfsbase %0; rdgsbase %1" : "=r"(harness_fs), "=r"(harness_gs));
      active_setup = context.setup;
      enter(&context);
    }
    active_setup = 0;
    if ((test.setup & LOAD_ZMM) && caught_xsave_error) {
      fprintf(stderr, "unsupported AVX-512 signal frame: %s\n", caught_xsave_error);
      return 2;
    }
    if ((test.setup & LOAD_YMM) && !(test.setup & LOAD_ZMM) && !caught_ymmh_valid) {
      fprintf(stderr, "signal frame has no YMM upper halves\n");
      return 2;
    }
    const uint32_t reset = 0x1f80;
    __asm__ volatile ("ldmxcsr %0" : : "m" (reset));
    uint64_t rip = (uint64_t)caught_context.gregs[REG_RIP];
    uint64_t stop_rip = rip - (caught_signal == SIGTRAP);
    if (test.setup & LOAD_ZMM) {
      print_evex(stop_rip);
      continue;
    }
    if (caught_signal == SIGTRAP) {
      printf("reached %llx", (unsigned long long)stop_rip);
      print_gprs_and_flags();
      print_vectors(caught_xmm);
      if (test.setup & LOAD_YMM) {
        print_vectors(caught_ymmh);
        printf(" %llx %llx", (unsigned long long)caught_fs, (unsigned long long)caught_gs);
      }
    } else {
      const char *fault = fault_name();
      if (fault != NULL)
        printf("fault %s", fault);
      else
        printf("fault signal=%d,trap=%lld,rip=0x%llx", caught_signal,
               (long long)caught_context.gregs[REG_TRAPNO], (unsigned long long)rip);
    }
    printf(" %x", caught_mxcsr);
    print_bytes(DATA_BASE, test.observe_x87 ? X87_DATA_SIZE : DATA_SIZE);
    print_bytes(STACK_BASE + PAGE - STACK_WINDOW, STACK_WINDOW);
    if (test.observe_x87) {
      printf(" x87-state %llx ", (unsigned long long)stop_rip);
      print_hex(caught_x87, sizeof caught_x87);
    }
    putchar('\n');
  }
  return 0;
}
