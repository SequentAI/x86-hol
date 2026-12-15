#define _GNU_SOURCE
#include "cpu_features.h"

#include <setjmp.h>
#include <signal.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>
#include <ucontext.h>

struct binary80 {
  uint64_t significand;
  uint16_t sign_exp;
} __attribute__((packed));

struct fx_slot {
  struct binary80 value;
  uint8_t reserved[6];
};

struct fx_image {
  _Alignas(16) uint16_t fcw;
  uint16_t fsw;
  uint8_t ftw;
  uint8_t reserved;
  uint16_t fop;
  uint64_t fip, fdp;
  uint32_t mxcsr, mxcsr_mask;
  struct fx_slot st[8];
  uint8_t xmm[16][16];
  uint8_t tail[96];
};

_Static_assert(offsetof(struct binary80, sign_exp) == 8 && sizeof(struct binary80) == 10,
               "binary80 register layout");
_Static_assert(offsetof(struct fx_image, st) == 32 && offsetof(struct fx_image, xmm) == 160 &&
               sizeof(struct fx_image) == 512, "FXSAVE layout");

#define X87_CLOBBERS "st", "st(1)", "st(2)", "st(3)", "st(4)", "st(5)", "st(6)", "st(7)"
#define FX_CLOBBERS X87_CLOBBERS, "xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5", "xmm6", "xmm7", \
  "xmm8", "xmm9", "xmm10", "xmm11", "xmm12", "xmm13", "xmm14", "xmm15"

static const struct fx_image reset_image = {.fcw = 0x037f, .mxcsr = 0x1f80};

static struct fx_image seed_image(int pending) {
  struct fx_image seed = {
    .fcw = pending ? 0x037b : 0x037f,
    .fsw = pending ? 0x9884 : 0x1800,
    .ftw = 0x38,
    .fop = 0x345, .fip = UINT64_C(0x234556789abc), .fdp = UINT64_C(0x34566789abcd),
    .mxcsr = 0x1f80,
    .st = {
      {.value = {UINT64_C(0x8000000000000000), 0x3fff}},
      {.value = {0, 0}},
      {.value = {UINT64_C(0x8000000000000000), 0x7fff}},
      {.value = {UINT64_C(0x9000000000000000), 0x4001}},
      {.value = {UINT64_C(0xa000000000000000), 0x4002}},
      {.value = {UINT64_C(0xb000000000000000), 0x4003}},
      {.value = {UINT64_C(0xc000000000000000), 0x4004}},
      {.value = {UINT64_C(0x00000009fffffffd), 0xffff}}
    }
  };
  for (unsigned reg = 0; reg < 16; reg++)
    for (unsigned byte = 0; byte < 16; byte++)
      seed.xmm[reg][byte] = 16 * reg + byte;
  return seed;
}

static void hex(const void *data, size_t size) {
  const uint8_t *bytes = data;
  for (size_t i = 0; i < size; i++) printf("%02x", bytes[i]);
}

static void dump(const char *name, const void *data, size_t size) {
  printf("%s ", name);
  hex(data, size);
  putchar('\n');
}

static void print_binary80(struct binary80 value) {
  printf("%04x%016" PRIx64, value.sign_exp, value.significand);
}

static unsigned top(uint16_t fsw) {
  return fsw >> 11 & 7;
}

static void mismatched_tags(const struct fx_image *seed) {
  uint16_t env[14], readback[14];
  __asm__ volatile(
    "fxrstor64 %[seed]\n\tfnstenv %[env]"
    : [env] "=m"(env) : [seed] "m"(*seed) : FX_CLOBBERS);
  const unsigned original = env[4];
  // Physical R3 (normal), R4 (zero), R5 (infinity) get tags zero, special, valid.
  env[4] = (original & ~0x0fc0u) | 0x0240u;
  __asm__ volatile(
    "fldenv %[env]\n\tfnstenv %[readback]\n\tfninit"
    : [readback] "=m"(readback) : [env] "m"(env) : X87_CLOBBERS);
  printf("fldenv mismatch original=%04x loaded=%04x read=%04x fsw=%04x\n",
         original, env[4], readback[4], readback[2]);
}

static sigjmp_buf conversion_stop;

static void conversion_fault(int sig, siginfo_t *info, void *context) {
  (void)sig;
  (void)info;
  const ucontext_t *uc = context;
  __asm__ volatile("fninit" ::: X87_CLOBBERS);
  siglongjmp(conversion_stop, (int)uc->uc_mcontext.gregs[REG_TRAPNO]);
}

enum conversion { PS_MEM, PS_REG, PD_MEM, PD_REG, WAIT, FNENI, FNDISI, FNSETPM };

static int convert(enum conversion op, const struct fx_image *seed, struct fx_image *out) {
  static const int32_t input[2] = {-3, 9};
  const int trap = sigsetjmp(conversion_stop, 1);
  if (trap) return trap;

#define CONVERT(insn) \
  __asm__ volatile("fxrstor64 %[seed]\n\t" insn "\n\tfxsave64 %[out]\n\tfninit" \
                   : [out] "=m"(*out) : [seed] "m"(*seed), [src] "m"(input) : FX_CLOBBERS)
  switch (op) {
    case PS_MEM: CONVERT("cvtpi2ps %[src], %%xmm0"); break;
    case PS_REG: CONVERT("cvtpi2ps %%mm2, %%xmm0"); break;
    case PD_MEM: CONVERT("cvtpi2pd %[src], %%xmm0"); break;
    case PD_REG: CONVERT("cvtpi2pd %%mm2, %%xmm0"); break;
    case WAIT: CONVERT("fwait"); break;
    case FNENI: CONVERT(".byte 0xdb, 0xe0"); break;
    case FNDISI: CONVERT(".byte 0xdb, 0xe1"); break;
    case FNSETPM: CONVERT(".byte 0xdb, 0xe4"); break;
  }
#undef CONVERT
  return 0;
}

static int conversions(const struct fx_image *seed, int pending) {
  static const char *const names[] = {
    "cvtpi2ps mem", "cvtpi2ps mm2", "cvtpi2pd mem", "cvtpi2pd mm2", "fwait",
    "fneni", "fndisi", "fnsetpm"
  };
  struct sigaction previous_fpe, previous_ill;
  struct sigaction action = {.sa_sigaction = conversion_fault, .sa_flags = SA_SIGINFO};
  sigemptyset(&action.sa_mask);
  if (sigaction(SIGFPE, &action, &previous_fpe) || sigaction(SIGILL, &action, &previous_ill)) {
    perror("sigaction");
    exit(EXIT_FAILURE);
  }

  int wait_trap = 0;
  for (enum conversion op = PS_MEM; op <= FNSETPM; op++) {
    struct fx_image out = {0};
    const int trap = convert(op, seed, &out);
    if (op == WAIT) wait_trap = trap;
    printf("%s pending=%d trap=%d", names[op], pending, trap);
    if (!trap) {
      printf(" top=%u fcw=%04x fsw=%04x ftw=%02x xmm0=", top(out.fsw), out.fcw, out.fsw, out.ftw);
      hex(out.xmm[0], sizeof out.xmm[0]);
    }
    putchar('\n');
    if (trap == 6 && op <= WAIT) exit(EXIT_FAILURE);
  }
  if (sigaction(SIGFPE, &previous_fpe, NULL) || sigaction(SIGILL, &previous_ill, NULL)) {
    perror("sigaction");
    exit(EXIT_FAILURE);
  }
  return wait_trap == (pending ? 16 : 0);
}

static void fx_images(const struct fx_image *seed) {
  struct fx_image narrow = *seed, saved32, saved64, restored32, restored64;
  uint16_t env32[14], env64[14];

  // In the non-REX.W image the upper dwords contain selector and reserved slots.
  narrow.fip = (uint32_t)seed->fip | UINT64_C(0x23) << 32;
  narrow.fdp = (uint32_t)seed->fdp | UINT64_C(0x2b) << 32;
  memset(&saved32, 0xa5, sizeof saved32);
  memset(&saved64, 0xa5, sizeof saved64);
  memset(&restored32, 0xa5, sizeof restored32);
  memset(&restored64, 0xa5, sizeof restored64);

  __asm__ volatile(
    "fxrstor64 %[seed]\n\tfxsave %[save32]\n\tfxsave64 %[save64]\n\tfninit\n\t"
    "fxrstor64 %[reset]\n\tfxrstor %[narrow]\n\tfxsave64 %[restore32]\n\tfnstenv %[env32]\n\tfninit\n\t"
    "fxrstor64 %[reset]\n\tfxrstor64 %[seed]\n\tfxsave64 %[restore64]\n\tfnstenv %[env64]\n\tfninit"
    : [save32] "+m"(saved32), [save64] "+m"(saved64),
      [restore32] "+m"(restored32), [restore64] "+m"(restored64),
      [env32] "=m"(env32), [env64] "=m"(env64)
    : [seed] "m"(*seed), [narrow] "m"(narrow), [reset] "m"(reset_image) : FX_CLOBBERS);
  dump("fxsave", &saved32, sizeof saved32);
  dump("fxsave64", &saved64, sizeof saved64);
  printf("mxcsr_mask=%08x\n", saved64.mxcsr_mask);
  dump("fxrstor input", &narrow, sizeof narrow);
  dump("fxrstor then fxsave64", &restored32, sizeof restored32);
  dump("fxrstor then fnstenv", env32, sizeof env32);
  dump("fxrstor64 then fxsave64", &restored64, sizeof restored64);
  dump("fxrstor64 then fnstenv", env64, sizeof env64);
}

static void legacy_images(const struct fx_image *seed, int narrow) {
  uint8_t env[28] = {0}, state[108] = {0}, env_readback[28] = {0}, state_readback[108] = {0};
  uint16_t cw_after_env, sw_after_env, after_save[14];
  struct fx_image fx_after_env = {0}, fx_after_state = {0};

#define LEGACY(prefix) \
  __asm__ volatile( \
    "fxrstor64 %[seed]\n\t" prefix "fnstenv %[env]\n\tfnstcw %[cw]\n\tfnstsw %[sw]\n\t" \
    "fninit\n\t" prefix "fldenv %[env]\n\tfxsave64 %[fxenv]\n\t" prefix "fnstenv %[env_out]\n\tfninit\n\t" \
    "fxrstor64 %[seed]\n\t" prefix "fnsave %[state]\n\tfnstenv %[after_save]\n\t" \
    "fxrstor64 %[reset]\n\t" prefix "frstor %[state]\n\tfxsave64 %[fxstate]\n\t" \
    prefix "fnsave %[state_out]\n\tfninit" \
    : [env] "+m"(env), [state] "+m"(state), [env_out] "+m"(env_readback), \
      [state_out] "+m"(state_readback), [cw] "=m"(cw_after_env), [sw] "=m"(sw_after_env), \
      [after_save] "=m"(after_save), [fxenv] "+m"(fx_after_env), [fxstate] "+m"(fx_after_state) \
    : [seed] "m"(*seed), [reset] "m"(reset_image) : FX_CLOBBERS)
  if (narrow) {
    LEGACY("data16 ");
  } else {
    LEGACY("");
  }
#undef LEGACY

  const size_t env_size = narrow ? 14 : sizeof env;
  const size_t state_size = env_size + 8 * sizeof(struct binary80);
  printf("legacy operand-size=%u\n", narrow ? 16u : 32u);
  dump("fnstenv", env, env_size);
  printf("after fnstenv fcw=%04x fsw=%04x\n", cw_after_env, sw_after_env);
  dump("fldenv then fxsave64", &fx_after_env, offsetof(struct fx_image, st));
  dump("fldenv then fnstenv", env_readback, env_size);
  dump("fnsave", state, state_size);
  printf("after fnsave fcw=%04x fsw=%04x ftw=%04x\n", after_save[0], after_save[2], after_save[4]);
  dump("frstor then fxsave64", &fx_after_state, offsetof(struct fx_image, xmm));
  dump("frstor then fnsave", state_readback, state_size);
}

static void mmx_write(const struct fx_image *seed) {
  const uint64_t value = UINT64_C(0x0123456789abcdef);
  struct fx_image after = {0};
  uint16_t env[14];
  uint8_t after_emms[108];

  __asm__ volatile(
    "fxrstor64 %[seed]\n\tmovq %[value], %%mm0\n\tfxsave64 %[after]\n\tfnstenv %[env]\n\t"
    "emms\n\tfnsave %[after_emms]\n\tfninit"
    : [after] "+m"(after), [env] "=m"(env), [after_emms] "=m"(after_emms)
    : [seed] "m"(*seed), [value] "a"(value) : FX_CLOBBERS);
  printf("movq rax,mm0 value=%016" PRIx64 " top=%u ftw=%02x legacy_top=%u legacy_ftw=%04x\n",
         value, top(after.fsw), after.ftw, top(env[2]), env[4]);
  dump("movq then fxsave64 registers", after.st, sizeof after.st);
  dump("movq then emms then fnsave", after_emms, sizeof after_emms);
}

static void pointer_value(const char *name, uint64_t actual, uint64_t prior,
                          uintptr_t address, uint64_t unwritten) {
  printf(" %s=", name);
  if (actual == address) fputs("address", stdout);
  else if (actual == unwritten) fputs("unwritten", stdout);
  else if (actual == prior) fputs("prior", stdout);
  else if (!actual) fputs("zero", stdout);
  else printf("other:%016" PRIx64, actual);
}

static uint32_t legacy_pointer(const uint16_t words[2]) {
  return (uint32_t)words[0] | (uint32_t)words[1] << 16;
}

static void masked_pointers(const struct fx_image *seed, int exception) {
  const float operand = exception ? 0.0f : 1.0f;
  const char *name = exception ? "fdivs zero" : "fadds one";
  uintptr_t ip;
  struct fx_image before, after;
  uint16_t env_before[14], env_after[14];
  memset(&before, 0xa5, sizeof before);
  memset(&after, 0xa5, sizeof after);
  memset(env_before, 0xa5, sizeof env_before);
  memset(env_after, 0xa5, sizeof env_after);

#define MASKED(op) \
  __asm__ volatile( \
    "fninit\n\tfxrstor64 %[seed]\n\tfxsave64 %[before]\n\tfnstenv %[env_before]\n\t" \
    "leaq 1f(%%rip), %[ip]\n\t1: " op " (%%rdi)\n\tfxsave64 %[after]\n\tfnstenv %[env_after]\n\tfninit" \
    : [ip] "=&r"(ip), [before] "+m"(before), [after] "+m"(after), \
      [env_before] "+m"(env_before), [env_after] "+m"(env_after) \
    : [seed] "m"(*seed), "D"(&operand), "m"(operand) : FX_CLOBBERS)
  if (exception) {
    MASKED("fdivs");
  } else {
    MASKED("fadds");
  }
#undef MASKED

  puts(name);
  dump("masked fxsave64 baseline", &before, offsetof(struct fx_image, st));
  dump("masked fnstenv baseline", env_before, sizeof env_before);
  printf("masked fxsave64 fsw=%04x fop=%04x", after.fsw, after.fop);
  pointer_value("fip", after.fip, before.fip, ip, UINT64_C(0xa5a5a5a5a5a5a5a5));
  pointer_value("fdp", after.fdp, before.fdp, (uintptr_t)&operand, UINT64_C(0xa5a5a5a5a5a5a5a5));
  printf("\nmasked fnstenv fsw=%04x fop=%04x", env_after[2], (unsigned)env_after[9] & 0x07ff);
  pointer_value("fip", legacy_pointer(env_after + 6), legacy_pointer(env_before + 6), (uint32_t)ip, 0xa5a5a5a5);
  pointer_value("fdp", legacy_pointer(env_after + 10), legacy_pointer(env_before + 10),
                (uint32_t)(uintptr_t)&operand, 0xa5a5a5a5);
  putchar('\n');
}

enum x87_op { FSIN, FCOS, FSINCOS, FPTAN, FPATAN, F2XM1, FYL2X, FYL2XP1, FPREM, FPREM1 };

static void compute(enum x87_op op, struct binary80 x, struct binary80 y) {
  static const char *const names[] = {
    "fsin", "fcos", "fsincos", "fptan", "fpatan", "f2xm1", "fyl2x", "fyl2xp1", "fprem", "fprem1"
  };
  const int binary = op == FPATAN || op >= FYL2X;
  struct fx_image out = {0};
#define UNARY "fldt %[x]\n\t"
#define BINARY "fldt %[y]\n\t" UNARY
#define COMPUTE(load, insn) \
  __asm__ volatile("fninit\n\t" load insn "\n\tfxsave64 %[out]\n\tfninit" \
                   : [out] "=m"(out) : [x] "m"(x), [y] "m"(y) : X87_CLOBBERS)
  switch (op) {
    case FSIN: COMPUTE(UNARY, "fsin"); break;
    case FCOS: COMPUTE(UNARY, "fcos"); break;
    case FSINCOS: COMPUTE(UNARY, "fsincos"); break;
    case FPTAN: COMPUTE(UNARY, "fptan"); break;
    case FPATAN: COMPUTE(BINARY, "fpatan"); break;
    case F2XM1: COMPUTE(UNARY, "f2xm1"); break;
    case FYL2X: COMPUTE(BINARY, "fyl2x"); break;
    case FYL2XP1: COMPUTE(BINARY, "fyl2xp1"); break;
    case FPREM: COMPUTE(BINARY, "fprem"); break;
    case FPREM1: COMPUTE(BINARY, "fprem1"); break;
  }
#undef COMPUTE
#undef BINARY
#undef UNARY
  printf("%s x=", names[op]);
  print_binary80(x);
  if (binary) {
    fputs(" y=", stdout);
    print_binary80(y);
  }
  printf(" fsw=%04x ftw=%02x", out.fsw, out.ftw);
  for (unsigned i = 0; i < 2; i++) {
    if (!(out.ftw >> ((top(out.fsw) + i) & 7) & 1)) continue;
    printf(" st%u=", i);
    print_binary80(out.st[i].value);
  }
  putchar('\n');
}

static void integer_compare(const struct fx_image *seed) {
  enum { NORMAL, DENORMAL, UNMASKED_DENORMAL, UNDERFLOW, DENORMAL_QNAN,
         UNMASKED_DENORMAL_QNAN };
  static const char *const scenarios[] = {
    [NORMAL] = "normal",
    [DENORMAL] = "masked denormal",
    [UNMASKED_DENORMAL] = "unmasked denormal",
    [UNDERFLOW] = "masked stack underflow",
    [DENORMAL_QNAN] = "masked denormal and qnan",
    [UNMASKED_DENORMAL_QNAN] = "unmasked denormal and qnan"
  };
  struct sigaction previous, action = {.sa_sigaction = conversion_fault, .sa_flags = SA_SIGINFO};
  sigemptyset(&action.sa_mask);
  if (sigaction(SIGFPE, &action, &previous)) {
    perror("sigaction");
    exit(EXIT_FAILURE);
  }
  for (unsigned i = 0; i < sizeof scenarios / sizeof scenarios[0]; i++) {
    struct fx_image input = *seed, out, after;
    input.fsw |= 0x0200;
    if (i != NORMAL && i != UNDERFLOW) input.st[0].value = (struct binary80){1, 0};
    if (i == DENORMAL_QNAN || i == UNMASKED_DENORMAL_QNAN)
      input.st[1].value = (struct binary80){UINT64_C(0xc000000000000000), 0x7fff};
    if (i == UNMASKED_DENORMAL || i == UNMASKED_DENORMAL_QNAN) input.fcw &= ~2u;
    if (i == UNDERFLOW) input.ftw &= ~(1u << ((top(input.fsw) + 1) % 8));
    for (unsigned quiet = 0; quiet < 2; quiet++) {
      unsigned char cf, pf, zf;
#define COMPARE(insn) \
      __asm__ volatile( \
        "fxrstor64 %[input]\n\t" insn " %%st(1), %%st\n\t" \
        "setc %[cf]\n\tsetp %[pf]\n\tsetz %[zf]\n\t" \
        "fxsave64 %[out]\n\tfninit" \
        : [out] "=m"(out), [cf] "=&q"(cf), [pf] "=&q"(pf), [zf] "=&q"(zf) \
        : [input] "m"(input) : FX_CLOBBERS, "cc")
      if (quiet) {
        COMPARE("fucomip");
      } else {
        COMPARE("fcomi");
      }
#undef COMPARE
      printf("%s c1=1 %s fsw=%04x flags=%04x fwait_trap=%d\n",
             quiet ? "fucomip" : "fcomi", scenarios[i], out.fsw,
             cf | pf << 2 | zf << 6, convert(WAIT, &out, &after));
    }
  }
  if (sigaction(SIGFPE, &previous, NULL)) {
    perror("sigaction");
    exit(EXIT_FAILURE);
  }
}

static void transcendental_and_remainders(void) {
  static const struct binary80 inputs[] = {
    {0, 0}, {0, 0x8000}, {UINT64_C(0xa000000000000000), 0x3ffd},
    {UINT64_C(0x8000000000000000), 0xbffd}
  };
  const struct binary80 y = {UINT64_C(0xc000000000000000), 0x3fff};
  for (enum x87_op op = FSIN; op <= FYL2XP1; op++)
    for (size_t i = 0; i < sizeof inputs / sizeof inputs[0]; i++)
      compute(op, inputs[i], y);
  const struct binary80 trig_limit = {UINT64_C(0x8000000000000000), 0x403e};
  for (enum x87_op op = FSIN; op <= FPTAN; op++)
    compute(op, trig_limit, y);

  const struct binary80 negative_three = {UINT64_C(0xc000000000000000), 0xc000};
  const struct binary80 two = {UINT64_C(0x8000000000000000), 0x4000};
  compute(FPREM, negative_three, two);
  compute(FPREM1, negative_three, two);

  static const unsigned gaps[] = {64, 65, 127, 1000};
  for (enum x87_op op = FPREM; op <= FPREM1; op++)
    for (size_t i = 0; i < sizeof gaps / sizeof gaps[0]; i++) {
      const struct binary80 x = {UINT64_C(0xdef0123456789abc), 0x3fff + gaps[i]};
      compute(op, x, y);
    }
}

int main(void) {
  report_cpu_features(stdout);
  const struct fx_image clear = seed_image(0);
  mismatched_tags(&clear);
  mmx_write(&clear);
  masked_pointers(&clear, 0);
  masked_pointers(&clear, 1);
  integer_compare(&clear);

  int controls_passed = 1;
  for (int pending = 0; pending <= 1; pending++) {
    const struct fx_image seed = seed_image(pending);
    printf("images and conversions pending=%d\n", pending);
    dump("fxrstor64 input", &seed, sizeof seed);
    controls_passed &= conversions(&seed, pending);
    fx_images(&seed);
    legacy_images(&seed, 0);
    legacy_images(&seed, 1);
  }
  transcendental_and_remainders();
  if (!controls_passed) {
    fputs("FWAIT controls did not distinguish clean from pending x87 state\n", stderr);
    return EXIT_FAILURE;
  }
  return EXIT_SUCCESS;
}
