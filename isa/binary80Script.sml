Theory binary80
Ancestors arithmetic integer binaryFloatRound binaryFloatGrid cv_std words logroot
Libs cv_transLib wordsLib

Datatype:
  binary80_class = B80Zero | B80Subnormal | B80PseudoDenormal | B80Normal
                 | B80Infinity | B80QuietNaN | B80SignallingNaN | B80Unsupported
End

Definition f80_exponent_def:
  f80_exponent (w:80 word) = w2n w DIV 2 ** 64 MOD 2 ** 15
End

Definition f80_significand_def:
  f80_significand (w:80 word) = w2n w MOD 2 ** 64
End

Definition f80_sign_def:
  f80_sign (w:80 word) ⇔ word_bit 79 w
End

Definition f80_class_def:
  f80_class w =
    let e = f80_exponent w; j = word_bit 63 w in
    if e = 0 then
      if j then B80PseudoDenormal
      else if f80_significand w = 0 then B80Zero else B80Subnormal
    else if ¬j then B80Unsupported
    else if e ≠ 32767 then B80Normal
    else if f80_significand w = 2 ** 63 then B80Infinity
    else if word_bit 62 w then B80QuietNaN else B80SignallingNaN
End

Definition f80_denormal_def:
  f80_denormal c ⇔ c = B80Subnormal ∨ c = B80PseudoDenormal
End

Definition f80_pack_def:
  f80_pack negative exponent significand =
    (n2w ((if negative then 2 ** 79 else 0) +
          exponent * 2 ** 64 + significand) : 80 word)
End

Definition f80_grid_word_def:
  f80_grid_word f negative code =
    let e = code DIV 2 ** f;
        fraction = (code MOD 2 ** f) * 2 ** (63 - f)
    in f80_pack negative e (if e = 0 then fraction else 2 ** 63 + fraction)
End

Definition f80_units_def:
  f80_units w = f80_significand w * 2 ** (f80_exponent w - 1)
End

Definition f80_precision_def:
  f80_precision (fcw:word16) =
    let pc = w2n fcw DIV 256 MOD 4 in
    if pc = 0 then 23n else if pc = 2 then 52 else 63
End

val _ = List.app cv_auto_trans
  [f80_exponent_def, f80_significand_def, f80_sign_def, f80_class_def,
   f80_denormal_def, f80_pack_def, f80_grid_word_def, f80_units_def,
   f80_precision_def];

Definition f80_widen_def:
  f80_widen f bias negative e fraction =
    if e = 0 then
      if fraction = 0 then f80_pack negative 0 0
      else
        let leading = LOG2 fraction in
        f80_pack negative (16384 + leading - (bias + f))
          (fraction * 2 ** (63 - leading))
    else f80_pack negative (if e = 2 * bias + 1 then 32767 else e + 16383 - bias)
           (2 ** 63 + fraction * 2 ** (63 - f))
End

Definition f80_round_def:
  f80_round f m negative underflow_masked n d =
    let divisor = d * 2 ** (63 - f);
        (flags, k, up) = float_grid_round_flags f 15 m negative n divisor;
        underflow = (flags.Underflow_AfterRounding ∨
          ¬underflow_masked ∧ n ≠ 0 ∧ float_grid_tiny f m negative n divisor)
    in (f80_grid_word f negative k,
        (if flags.Overflow then 8w else 0w) ||
        (if underflow then 16w else 0w) ||
        (if flags.Precision then 32w else 0w) : word16, up)
End

Definition f80_signed_units_def:
  f80_signed_units negative w = if negative then -&(f80_units w) else &(f80_units w) : int
End

Datatype:
  f80_binop = F80Add | F80Mul | F80Sub | F80SubR | F80Div | F80DivR
End

Definition f80_indefinite_def:
  f80_indefinite = 0xFFFFC000000000000000w : 80 word
End

Definition f80_nan_result_def:
  f80_nan_result c1 c2 a b =
    let choose_a =
      (if c1 = c2 then
        f80_significand b < f80_significand a ∨
        f80_significand a = f80_significand b ∧ ¬f80_sign a
       else c1 = B80QuietNaN ∨ c1 = B80SignallingNaN ∧ c2 ≠ B80QuietNaN)
    in ((if choose_a then a else b) || (1w << 62),
        (if c1 = B80SignallingNaN ∨ c2 = B80SignallingNaN then 1w else 0w) : word16, F)
End

Definition f80_binary_def:
  f80_binary op f m underflow_masked source_denormal a b =
    let divide = (op = F80Div); multiply = (op = F80Mul);
        c1 = f80_class a; c2 = f80_class b;
        sa = f80_sign a; sb = (f80_sign b ≠ (op = F80Sub));
        negative = (sa ≠ sb);
        az = (c1 = B80Zero); bz = (c2 = B80Zero);
        ai = (c1 = B80Infinity); bi = (c2 = B80Infinity);
        invalid =
          (if divide then az ∧ bz ∨ ai ∧ bi
           else if multiply then az ∧ bi ∨ ai ∧ bz
           else ai ∧ bi ∧ negative);
        denormal =
          ((if source_denormal ∨ f80_denormal c1 ∨ f80_denormal c2 then 2w else 0w) : word16)
    in if c1 = B80Unsupported ∨ c2 = B80Unsupported then (f80_indefinite, 1w, F)
       else if c1 = B80QuietNaN ∨ c1 = B80SignallingNaN ∨
               c2 = B80QuietNaN ∨ c2 = B80SignallingNaN then f80_nan_result c1 c2 a b
       else if invalid then (f80_indefinite, 1w, F)
       else if divide ∧ ¬ai ∧ bz then (f80_pack negative 32767 (2 ** 63), 4w, F)
       else if ai ∨ bi then
         (if divide ∧ bi then f80_pack negative 0 0
          else f80_pack (if divide ∨ multiply then negative else if ai then sa else sb)
                        32767 (2 ** 63), denormal, F)
       else
         let (result, flags, up) =
           (if divide then
              f80_round f m negative underflow_masked (f80_units a * 2 ** 16445) (f80_units b)
            else if multiply then
              f80_round f m negative underflow_masked (f80_units a * f80_units b) (2 ** 16445)
            else
              let sum = f80_signed_units sa a + f80_signed_units sb b;
                  neg = (if sum = 0 then
                           if az ∧ bz ∧ ¬negative then sa else m = roundTowardNegative
                         else sum < 0)
              in f80_round f m neg underflow_masked (Num (ABS sum)) 1)
         in (result, flags || denormal, up)
End

Definition f80_arith_def:
  f80_arith op f m um dn a b =
    if op = F80SubR then f80_binary F80Sub f m um dn b a
    else if op = F80DivR then f80_binary F80Div f m um dn b a
    else f80_binary op f m um dn a b
End

Definition f80_sqrt_def:
  f80_sqrt f m w =
    let c = f80_class w in
    if c = B80QuietNaN ∨ c = B80SignallingNaN then f80_nan_result c c w w
    else if c = B80Zero then (w, 0w, F)
    else if f80_sign w ∨ c = B80Unsupported then (f80_indefinite, 1w, F)
    else if c = B80Infinity then (w, 0w, F)
    else
      let target = f80_units w * 2 ** (16319 + 2 * f);
          lo = float_grid_sqrt_bracket f (f + 15) target 0 (float_grid_limit f 15);
          k = float_grid_sqrt_code f m target lo;
          lower = float_grid_magnitude f lo;
          flags = (if f80_denormal c then 2w else 0w) ||
                  (if lower * lower = target then 0w else 32w)
      in (f80_grid_word f F k, flags, lo < k)
End

(* x86IsaCv translates f80_arith after it translates the shared flag selectors. *)
val _ = List.app cv_auto_trans
  [f80_widen_def, f80_signed_units_def, f80_indefinite_def, f80_nan_result_def,
   f80_sqrt_def];
