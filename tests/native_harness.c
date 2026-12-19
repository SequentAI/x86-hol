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
   An unsupported case prints "skip <missing feature mask>". */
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
#define XSAVE_MAGIC 0x46505853U
#define XFEATURE_YMM (1U << 2)

enum cpu_feature {
  AVX = 1U << 0, AVX2 = 1U << 1, AES = 1U << 2, PCLMUL = 1U << 3, F16C = 1U << 4,
  FMA = 1U << 5, SHA = 1U << 6, GFNI = 1U << 7, VAES = 1U << 8,
  VPCLMULQDQ = 1U << 9, AVX_VNNI = 1U << 10, FSGSBASE = 1U << 11
};

enum setup_flag {
  LOAD_YMM = 1U << 0, SET_SEGMENTS = 1U << 1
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
};

_Static_assert(offsetof(struct context, ymm) == 144 &&
               offsetof(struct context, mxcsr) == 656 &&
               offsetof(struct context, setup) == 660 &&
               offsetof(struct context, fs_base) == 664 &&
               offsetof(struct context, gs_base) == 672 &&
               offsetof(struct context, x87) == 680 &&
               offsetof(struct context, observe_x87) == 788, "enter context layout");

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

__attribute__((used))
static void on_signal(int signal, siginfo_t *info, void *context, uint64_t fs, uint64_t gs) {
  caught_fs = fs;
  caught_gs = gs;
  (void)info;
  caught_signal = signal;
  caught_context = ((ucontext_t *)context)->uc_mcontext;
  memcpy(caught_xmm, caught_context.fpregs->_xmm, sizeof caught_xmm);
  caught_mxcsr = caught_context.fpregs->mxcsr;
  memcpy(caught_x87, caught_context.fpregs, sizeof caught_x87);
  if (active_setup & LOAD_YMM) capture_ymmh((const uint8_t *)caught_context.fpregs);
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
static uint32_t available_features(void) {
  const struct cpu_features cpu = report_cpu_features(stderr);
  const unsigned c = cpu.leaf1_ecx, b7 = cpu.leaf7_ebx, c7 = cpu.leaf7_ecx;
  const int avx = (c >> 28 & 1) && (cpu.xcr0 & 6) == 6;
  if (avx) {
    unsigned unused_a, unused_c, unused_d;
    __cpuid_count(0xD, 2, unused_a, ymmh_offset, unused_c, unused_d);
  }
  return (avx ? AVX : 0) | ((b7 >> 5 & 1) ? AVX2 : 0) |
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

int main(void) {
  const uint32_t available = available_features();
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

  static uint8_t alternate_stack[1 << 16];
  stack_t alternate = {.ss_sp = alternate_stack, .ss_size = sizeof alternate_stack};
  if (sigaltstack(&alternate, NULL)) fail("sigaltstack");
  struct sigaction action = {.sa_sigaction = signal_entry, .sa_flags = SA_SIGINFO | SA_ONSTACK};
  sigemptyset(&action.sa_mask);
  const int signals[] = {SIGTRAP, SIGSEGV, SIGBUS, SIGILL, SIGFPE};
  for (int i = 0; i < 5; i++)
    if (sigaction(signals[i], &action, NULL)) fail("sigaction");

  static struct test_case test;
  static struct context context;
  /* Kernel gregs indices of RAX..R15 in ModRM register order. */
  const int order[16] = {REG_RAX, REG_RCX, REG_RDX, REG_RBX, REG_RSP, REG_RBP,
                         REG_RSI, REG_RDI, REG_R8,  REG_R9,  REG_R10, REG_R11,
                         REG_R12, REG_R13, REG_R14, REG_R15};
  while (fread(&test, sizeof test, 1, stdin) == 1) {
    const uint32_t required = test.required_features |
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
    context.observe_x87 = test.observe_x87;
    if (sigsetjmp(resume, 1) == 0) {
      if (test.setup & SET_SEGMENTS)
        __asm__ volatile ("rdfsbase %0; rdgsbase %1" : "=r"(harness_fs), "=r"(harness_gs));
      active_setup = context.setup;
      enter(&context);
    }
    active_setup = 0;
    if ((test.setup & LOAD_YMM) && !caught_ymmh_valid) {
      fprintf(stderr, "signal frame has no YMM upper halves\n");
      return 2;
    }
    const uint32_t reset = 0x1f80;
    __asm__ volatile ("ldmxcsr %0" : : "m" (reset));
    uint64_t rip = (uint64_t)caught_context.gregs[REG_RIP];
    uint64_t stop_rip = rip - (caught_signal == SIGTRAP);
    if (caught_signal == SIGTRAP) {
      printf("reached %llx", (unsigned long long)stop_rip);
      for (int i = 0; i < 16; i++)
        printf(" %llx", (unsigned long long)caught_context.gregs[order[i]]);
      printf(" %llx", (unsigned long long)(caught_context.gregs[REG_EFL] & OUTCOME_MASK));
      print_vectors(caught_xmm);
      if (test.setup & LOAD_YMM) {
        print_vectors(caught_ymmh);
        printf(" %llx %llx", (unsigned long long)caught_fs, (unsigned long long)caught_gs);
      }
    } else if (caught_signal == SIGSEGV && caught_context.gregs[REG_TRAPNO] == 14) {
      /* Bits 4 and 1 of the page-fault error code mark an instruction fetch
         and a write. */
      uint64_t error = (uint64_t)caught_context.gregs[REG_ERR];
      printf("fault %s", error & 16 ? "fetch" : error & 2 ? "store" : "load");
    } else if (caught_signal == SIGSEGV && caught_context.gregs[REG_TRAPNO] == 13) {
      printf("fault alignment"); /* the #GP of a misaligned legacy SIMD read or CMPXCHG16B */
    } else if (caught_signal == SIGFPE && caught_context.gregs[REG_TRAPNO] == 0) {
      printf("fault divide"); /* the divide error (#DE) of DIV and IDIV */
    } else if (caught_signal == SIGFPE && caught_context.gregs[REG_TRAPNO] == 19) {
      printf("fault simd"); /* an unmasked SIMD floating-point exception (#XM) */
    } else if (caught_signal == SIGFPE && caught_context.gregs[REG_TRAPNO] == 16) {
      printf("fault x87"); /* #MF */
    } else if (caught_signal == SIGILL && caught_context.gregs[REG_TRAPNO] == 6) {
      printf("fault unsupported"); /* invalid opcode (#UD) */
    } else {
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
