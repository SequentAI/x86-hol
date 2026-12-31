/* Intel XED probe for x86_coverage.py; decodes in 64-bit mode for a
   Diamond Rapids chip.

     xed_probe iforms   print "IFORM ICLASS ISA_SET" for every iform
     xed_probe decode   for each line of hex bytes, print "LEN IFORM", or
                        "- ERROR" when XED rejects the bytes
     xed_probe operands  print a structured decode for each hex row
     xed_probe sweep    for line i, "HEAD TAIL" in hex, print "i B LEN IFORM"
                        for each byte B such that HEAD B TAIL (cut to 15
                        bytes) is valid, LEN being its length */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "xed/xed-interface.h"

static int hex_digit(char c) {
  if (c >= '0' && c <= '9') return c - '0';
  if (c >= 'a' && c <= 'f') return c - 'a' + 10;
  return -1;
}

/* Reads up to 15 bytes of lower-case hex from *text, advancing it. */
static unsigned parse_hex(const char **text, unsigned char *out) {
  unsigned n = 0;
  while (n < 15 && hex_digit((*text)[0]) >= 0 && hex_digit((*text)[1]) >= 0) {
    out[n++] = (unsigned char)(hex_digit((*text)[0]) * 16 + hex_digit((*text)[1]));
    *text += 2;
  }
  return n;
}

static xed_error_enum_t decode(xed_decoded_inst_t *d, const unsigned char *bytes, unsigned n) {
  xed_decoded_inst_zero(d);
  xed_decoded_inst_set_mode(d, XED_MACHINE_MODE_LONG_64, XED_ADDRESS_WIDTH_64b);
  xed_decoded_inst_set_input_chip(d, XED_CHIP_DIAMOND_RAPIDS);
  return xed_decode(d, bytes, n);
}

static const char *iform_name(const xed_decoded_inst_t *d) {
  return xed_iform_enum_t2str(xed_decoded_inst_get_iform_enum(d));
}

static const char *reg_name(xed_reg_enum_t reg) {
  return xed_reg_enum_t2str(reg);
}

static void print_operands(const xed_decoded_inst_t *d) {
  const xed_inst_t *inst = xed_decoded_inst_inst(d);
  unsigned broadcast = 0;
  if (xed_decoded_inst_uses_embedded_broadcast(d)) {
    char pretty[160];
    const char *count = xed_format_context(XED_SYNTAX_INTEL, d, pretty, sizeof pretty, 0, NULL, NULL)
                        ? strstr(pretty, "{1to") : NULL;
    if (count == NULL || sscanf(count, "{1to%u}", &broadcast) != 1) {
      fputs("XED did not print the embedded broadcast factor\n", stderr);
      exit(1);
    }
  }
  printf("%u %s %s %u %u %u %u %u %u %u",
         xed_decoded_inst_get_length(d), iform_name(d),
         xed_iclass_enum_t2str(xed_decoded_inst_get_iclass(d)),
         xed_classify_avx512_maskop(d) ? 0 : xed_decoded_inst_vector_length_bits(d),
         xed_classify_apx(d),
         xed3_operand_get_mask(d), xed3_operand_get_zeroing(d),
         broadcast,
         xed3_operand_get_roundc(d), xed3_operand_get_sae(d));
  for (unsigned i = 0; i < xed_inst_noperands(inst); i++) {
    const xed_operand_t *op = xed_inst_operand(inst, i);
    if (xed_operand_operand_visibility(op) != XED_OPVIS_EXPLICIT) continue;
    const xed_operand_enum_t name = xed_operand_name(op);
    const xed_nonterminal_enum_t nt = xed_operand_nonterminal_name(op);
    const unsigned element = xed_decoded_inst_operand_element_size_bits(d, i);
    if (nt == XED_NONTERMINAL_MASK1 || nt == XED_NONTERMINAL_MASKNOT0) continue;
    if (xed_operand_is_register(name))
      printf(" r,%s,%u", reg_name(xed_decoded_inst_get_reg(d, name)), element);
    else if (name == XED_OPERAND_MEM0)
      printf(" m,%s,%s,%s,%u,%" PRId64 ",%u,%u,%u,%u",
             reg_name(xed_decoded_inst_get_seg_reg(d, 0)),
             reg_name(xed_decoded_inst_get_base_reg(d, 0)),
             reg_name(xed_decoded_inst_get_index_reg(d, 0)),
             xed_decoded_inst_get_scale(d, 0),
             (int64_t)xed_decoded_inst_get_memory_displacement(d, 0),
             xed_operand_values_get_memory_displacement_length_bits_raw(d),
             xed_decoded_inst_get_memop_address_width(d, 0),
             xed_decoded_inst_get_memory_operand_length(d, 0) * 8, element);
    else if (name == XED_OPERAND_IMM0)
      printf(" i,%" PRIu64, (uint64_t)xed_decoded_inst_get_unsigned_immediate(d));
    else
      printf(" unsupported,%s", xed_operand_enum_t2str(name));
  }
  putchar('\n');
}

int main(int argc, char **argv) {
  const char *mode = argc > 1 ? argv[1] : "";
  xed_tables_init();
  if (strcmp(mode, "iforms") == 0) {
    for (int i = 1; i < XED_IFORM_LAST; i++) {
      xed_iform_enum_t f = (xed_iform_enum_t)i;
      printf("%s %s %s\n", xed_iform_enum_t2str(f),
             xed_iclass_enum_t2str(xed_iform_to_iclass(f)),
             xed_isa_set_enum_t2str(xed_iform_to_isa_set(f)));
    }
    return 0;
  }
  const int operands = strcmp(mode, "operands") == 0;
  if (!operands && strcmp(mode, "decode") != 0 && strcmp(mode, "sweep") != 0) {
    fprintf(stderr, "usage: xed_probe iforms|decode|operands|sweep\n");
    return 2;
  }
  char line[128];
  xed_decoded_inst_t d;
  for (unsigned long i = 0; fgets(line, sizeof line, stdin); i++) {
    const char *p = line;
    unsigned char head[15], tail[15], word[31];
    unsigned h = parse_hex(&p, head);
    if (operands || mode[0] == 'd') {
      xed_error_enum_t e = decode(&d, head, h);
      if (e == XED_ERROR_NONE && operands)
        print_operands(&d);
      else if (e == XED_ERROR_NONE)
        printf("%u %s\n", xed_decoded_inst_get_length(&d), iform_name(&d));
      else
        printf("- %s\n", xed_error_enum_t2str(e));
      continue;
    }
    p += strspn(p, " ");
    unsigned t = parse_hex(&p, tail);
    memcpy(word, head, h);
    memcpy(word + h + 1, tail, t);
    unsigned n = h + 1 + t < 15 ? h + 1 + t : 15;
    for (int b = 0; b < 256; b++) {
      word[h] = (unsigned char)b;
      if (decode(&d, word, n) == XED_ERROR_NONE)
        printf("%lu %02x %u %s\n", i, b, xed_decoded_inst_get_length(&d), iform_name(&d));
    }
  }
  return 0;
}
