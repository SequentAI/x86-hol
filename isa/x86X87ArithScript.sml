Theory x86X87Arith
Ancestors binary80 machine_ieee words integer arithmetic

Datatype:
  x87_trans = X87Sin | X87Cos | X87SinCos | X87Tan | X87Atan
            | X87Exp2m1 | X87Log2 | X87Log2p1
End

Definition x87_trans_push_def[simp]:
  x87_trans_push op ⇔ op = X87SinCos ∨ op = X87Tan
End

Definition x87_trans_pop_def[simp]:
  x87_trans_pop op ⇔ op = X87Atan ∨ op = X87Log2 ∨ op = X87Log2p1
End

Definition x87_trans_trig_def[simp]:
  x87_trans_trig op ⇔ op = X87Sin ∨ op = X87Cos ∨ x87_trans_push op
End

Definition x87_trans_range_def:
  x87_trans_range op a ⇔
    x87_trans_trig op ∧ f80_class a = B80Normal ∧ 16446 ≤ f80_exponent a
End

Definition x87_tan_special_operand_def:
  x87_tan_special_operand c ⇔ c = B80Infinity ∨ c = B80Unsupported ∨ f80_is_nan c
End

Definition x87_atan_axis_def:
  x87_atan_axis m a b =
    let c = f80_class a; d = f80_class b; sa = f80_sign a; sb = f80_sign b;
        inf_a = (c = B80Infinity); inf_b = (d = B80Infinity);
        zero_a = (c = B80Zero); zero_b = (d = B80Zero)
    in
      if ¬(inf_a ∨ inf_b ∨ zero_a ∨ zero_b) then NONE
      else
        let (lower, nearest_up) =
          if inf_a ∧ inf_b then
            if sa then (0x400096CBE3F9990E91A7w, T) else (0x3FFEC90FDAA22168C234w, T)
          else if ¬inf_a ∧ (inf_b ∨ zero_a ∧ ¬zero_b) then (0x3FFFC90FDAA22168C234w, T)
          else if sa then (0x4000C90FDAA22168C234w, T)
          else ((0w:80 word), F);
            inexact = (lower ≠ 0w);
            up = (inexact ∧ (m = roundTiesToEven ∧ nearest_up ∨
                 m = roundTowardPositive ∧ ¬sb ∨ m = roundTowardNegative ∧ sb))
        in SOME ((lower + if up then 1w else 0w) || (if sb then 1w << 79 else 0w),
                 (if inexact then 32w else 0w):word16, up)
End

Definition x87_log_special_def:
  x87_log_special plus a b =
    let c = f80_class a; d = f80_class b; sa = f80_sign a; sb = f80_sign b;
        neg_log = (if plus then sa else c = B80Zero ∨ a <₊ (0x3FFF8000000000000000w : 80 word));
        zero_log = (if plus then c = B80Zero else a = 0x3FFF8000000000000000w);
        infinite_log = (¬plus ∧ (c = B80Zero ∨ c = B80Infinity));
        sign = (if neg_log ≠ sb then (1w:80 word) << 79 else 0w)
    in
      (* The largest binary80 magnitude below 1 - sqrt(1/2), the
         common input limit for FYL2XP1. *)
      if plus ∧ 0x3FFD95F619980C4336F7w <₊ (a && ¬(1w << 79)) then NONE
      else if ¬plus ∧ sa ∧ c ≠ B80Zero ∨
         infinite_log ∧ d = B80Zero ∨ zero_log ∧ d = B80Infinity then
        SOME (f80_indefinite, 1w:word16, F)
      else if infinite_log ∨ d = B80Infinity then
        SOME (sign || 0x7FFF8000000000000000w,
              if ¬plus ∧ c = B80Zero ∧ d ≠ B80Infinity then 4w else 0w, F)
      else if zero_log ∨ d = B80Zero then SOME (sign, 0w, F)
      else NONE
End

Definition x87_trans_special_def:
  x87_trans_special op m a b =
    let c = f80_class a; d = if x87_trans_pop op then f80_class b else c;
        one = (0x3FFF8000000000000000w : 80 word)
    in
      if op = X87Tan ∧ x87_tan_special_operand c then NONE
      else if c = B80Unsupported ∨ d = B80Unsupported then
        SOME (f80_indefinite, f80_indefinite, 1w, F)
      else if f80_is_nan c ∨ f80_is_nan d then
        let (v, flags, up) = f80_nan_result c d a (if x87_trans_pop op then b else a)
        in SOME (v, v, flags, up)
      else if x87_trans_trig op ∧ c = B80Infinity then
        SOME (f80_indefinite, f80_indefinite, 1w, F)
      else if op = X87Atan then OPTION_MAP (λ(v, flags, up). (v, 0w, flags, up))
                  (x87_atan_axis m a b)
      else if op = X87Log2 ∨ op = X87Log2p1 then
        OPTION_MAP (λ(v, flags, up). (v, 0w, flags, up)) (x87_log_special (op = X87Log2p1) a b)
      else if c = B80Zero then SOME (if op = X87Cos then one else a, one, 0w, F)
      else NONE
End

Definition x87_bcd_decode_def:
  x87_bcd_decode 0 w = SOME 0n ∧
  x87_bcd_decode (SUC n) (w:80 word) =
    let digit = w2n (w && 0xFw) in
      if 9 < digit then NONE
      else OPTION_MAP (λrest. digit + 10 * rest) (x87_bcd_decode n (w >>> 4))
End

Definition x87_bcd_encode_def:
  x87_bcd_encode 0 n = (0w:80 word) ∧
  x87_bcd_encode (SUC digits) n =
    n2w (n MOD 10) || (x87_bcd_encode digits (n DIV 10) << 4)
End

Definition x87_bcd_indefinite_def:
  x87_bcd_indefinite = (0xFFFFC000000000000000w : 80 word)
End

Definition x87_bcd_store_def:
  x87_bcd_store m v =
    let (w, flags, up) = f80_to_integer 64 m v;
        n = Num (ABS (w2i w))
    in
      if word_bit 0 flags ∨ 10 ** 18 ≤ n then (x87_bcd_indefinite, 1w, F)
      else (x87_bcd_encode 18 n || (if f80_sign v then 1w << 79 else 0w), flags, up)
End
