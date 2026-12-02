Theory binary64Arith
Ancestors arithmetic words integer intreal real binary_ieee binary_ieeeProps
          binary64 binary64Flags binary64RoundProof machine_ieee cv_std
Libs cv_transLib realLib wordsLib

Definition f64_is_subnormal_def:
  f64_is_subnormal (w:word64) ⇔
    w && 0x7FF0000000000000w = 0w ∧ w && 0x000FFFFFFFFFFFFFw ≠ 0w
End

Definition f64_is_signalling_def:
  f64_is_signalling w ⇔ f64_is_nan w ∧ ¬word_bit 51 w
End

Theorem f64_denormal_and_signalling:
  (f64_is_subnormal w ⇔ float_is_subnormal (fp64_to_float w)) ∧
  (f64_is_signalling w ⇔ float_is_signalling (fp64_to_float w))
Proof
  simp[f64_is_subnormal_def, f64_is_signalling_def, f64_decode_classification,
       float_is_subnormal_def, float_is_signalling_def, fp64_to_float_def,
       word_msb_def] >>
  WORD_DECIDE_TAC
QED

Definition f64_round_integer_units_def:
  f64_round_integer_units m zero_negative (z:int) =
    let (raised, w) = f64_round_flags m (z < 0) (Num (ABS z)) 1 in
      (raised, if f64_is_zero w then f64_with_sign zero_negative 0w else w)
End

Triviality float_round_change_zero_sign:
  float_round_with_flags m s r : flags # (52,11) float =
    let p : flags # (52,11) float = float_round_with_flags m t r in
      (FST p, if float_is_zero (SND p) then
          if s then float_minus_zero (:52 # 11) else float_plus_zero (:52 # 11)
        else SND p)
Proof
  SIMP_TAC bool_ss [float_round_with_flags_def, float_round_def, LET_THM,
                    pairTheory.FST, pairTheory.SND] >>
  Cases_on `s` >> Cases_on `t` >>
  Cases_on `float_is_zero (round m r : (52,11) float)` >>
  Cases_on `float_is_zero (round m r : (52,11 + 1) float)` >>
  ASM_SIMP_TAC bool_ss [] >>
  ASM_SIMP_TAC arith_ss
    (type_rws ``:(52,11) float`` @ type_rws ``:(52,11 + 1) float`` @
     [TypeBase.case_def_of ``:float_value``, float_is_zero, float_minus_zero_def, float_plus_zero_def, float_negate_def,
      float_is_infinite_def, float_value_def, float_to_real_def, word_T_def,
      UINT_MAX_def, dimword_def, n2w_11, EVAL ``dimindex(:11)``,
      EVAL ``dimindex(:11 + 1)``, EVAL ``w2n (0w:52 word)``,
      REAL_DIV_LZERO, REAL_MUL_RZERO])
QED

Triviality signed_integral_units:
  (if (z:int) < 0 then -(&Num (ABS z) / 2r pow 1074)
   else &Num (ABS z) / 2r pow 1074) =
  real_of_int z / 2r pow 1074
Proof
  `&(Num (ABS z)) = ABS z` by simp[INT_ABS_POS, INT_OF_NUM] >>
  Cases_on `z < 0` >> ASM_SIMP_TAC bool_ss
    [neg_rat, GSYM real_of_int_neg, GSYM real_of_int_num, INT_ABS] >>
  simp[]
QED

Theorem f64_round_integer_units_correct:
  (I ## fp64_to_float) (f64_round_integer_units m s z) =
    float_round_with_flags m s (real_of_int z / 2r pow 1074)
Proof
  Cases_on `f64_round_flags m (z < 0) (Num (ABS z)) 1` >>
  mp_tac (Q.INST [`d` |-> `1n`, `s` |-> `(z:int) < 0`, `n` |-> `Num (ABS z)`]
    f64_round_flags_correct) >>
  ASM_SIMP_TAC bool_ss [f64_round_integer_units_def, pairTheory.PAIR_MAP, pairTheory.FST,
    EVAL ``0 < (1:num)``, pairTheory.SND, pairTheory.pair_case_thm, combinTheory.I_THM, REAL_MUL_LID,
    signed_integral_units] >>
  disch_then (assume_tac o SYM) >>
  PURE_ONCE_REWRITE_TAC [Q.INST [`t` |-> `(z:int) < 0`] float_round_change_zero_sign] >>
  ASM_SIMP_TAC bool_ss [LET_THM, pairTheory.FST, pairTheory.SND,
    pairTheory.UNCURRY_DEF, boolTheory.COND_RAND,
    f64_decode_specials, GSYM (cj 3 f64_decode_classification)]
QED

Definition f64_add_finite_def:
  f64_add_finite m a b =
    let x = f64_signed_units a; y = f64_signed_units b;
        negative = if f64_is_zero a ∧ f64_is_zero b ∧ f64_sign a = f64_sign b
                   then f64_sign a else m = roundTowardNegative
    in f64_round_integer_units m negative (x + y)
End

Definition f64_div_finite_def:
  f64_div_finite m a b =
    f64_round_flags m (f64_sign a ≠ f64_sign b) (f64_units a * 2 ** 1074) (f64_units b)
End

Definition f64_sqrt_positive_def:
  f64_sqrt_positive m w =
    let target = f64_units w * 2 ** 1074;
        lo = f64_sqrt_bracket 63 target 0 0x7ff0000000000000;
        l = f64_magnitude lo;
        exact = (l * l = target);
        hi = lo + 1;
        midpoint = l + f64_magnitude hi;
        result = if exact then lo
                 else if m = roundTiesToEven then
                   if 4 * target < midpoint * midpoint ∨
                      (4 * target = midpoint * midpoint ∧ EVEN lo) then lo else hi
                 else if m = roundTowardPositive then hi else lo
    in (clear_flags with Precision := ¬exact, n2w result : word64)
End

Definition f64_from_int_def:
  f64_from_int m (z:int) = f64_round_integer_units m F (z * &(2 ** 1074))
End

Definition f64_int_magnitude_def:
  f64_int_magnitude m neg n =
    let d = 2 ** 1074;
        q = n DIV d;
        r = n MOD d;
        up = if m = roundTiesToEven then d < 2 * r ∨ (d = 2 * r ∧ ODD q)
             else round_away m neg ∧ r ≠ 0
    in (q + if up then 1 else 0, r ≠ 0)
End

Definition f64_to_int_def:
  f64_to_int m w =
    if f64_is_finite w then
      let neg = f64_sign w;
          (absolute, inexact) = f64_int_magnitude m neg (f64_units w)
      in SOME (if neg then -&absolute else &absolute : int, inexact)
    else NONE
End

Triviality f64_finite_zero:
  f64_is_finite w ⇒ (f64_is_zero w ⇔ real_of_int (f64_signed_units w) / 2r pow 1074 = 0)
Proof
  strip_tac >>
  ASM_SIMP_TAC bool_ss [f64_decode_classification, float_is_zero_float_value_EQ0,
    f64_value_units, TypeBase.one_one_of ``:float_value``]
QED

Theorem f64_add_finite_correct:
  f64_is_finite a ∧ f64_is_finite b ⇒
  (I ## fp64_to_float) (f64_add_finite m a b) =
    float_add m (fp64_to_float a) (fp64_to_float b)
Proof
  strip_tac >>
  ASM_SIMP_TAC bool_ss [f64_add_finite_def, f64_round_integer_units_correct,
    float_add_def, LET_THM, f64_value_units, GSYM f64_finite_zero,
    TypeBase.case_def_of ``:float_value``, pairTheory.pair_case_thm] >>
  Cases_on `f64_sign a` >> Cases_on `f64_sign b` >>
  ASM_SIMP_TAC bool_ss [f64_decode_sign, EVAL ``(0w:word1) = 1w``,
    EVAL ``(1w:word1) = 0w``, real_of_int_add, real_div, REAL_ADD_RDISTRIB]
QED

Theorem f64_from_int_correct:
  (I ## fp64_to_float) (f64_from_int m z) =
    float_round_with_flags m F (real_of_int z)
Proof
  SIMP_TAC bool_ss [f64_from_int_def, f64_round_integer_units_correct,
                    real_of_int_mul, real_of_int_num, GSYM REAL_OF_NUM_POW] >>
  AP_TERM_TAC >>
  qabbrev_tac `p = 2r pow 1074` >>
  `0 < p` by simp[Abbr `p`] >>
  qpat_x_assum `0 < p` mp_tac >>
  RealField.REAL_FIELD_TAC
QED

Theorem f64_div_finite_correct:
  f64_is_finite a ∧ f64_is_finite b ∧ ¬f64_is_zero b ⇒
  (I ## fp64_to_float) (f64_div_finite m a b) =
    float_div m (fp64_to_float a) (fp64_to_float b)
Proof
  strip_tac >>
  `1 ≤ f64_code b ∧ f64_code b < 0x7ff0000000000000` by
    (gvs[f64_is_zero_def, f64_is_finite_def, f64_exp_def, DIV_LT_X] >> decide_tac) >>
  `0 < f64_units b` by
    (simp[f64_units_def] >>
     metis_tac[f64_magnitude_endpoints, f64_magnitude_strict_mono,
               DECIDE ``1 ≤ (n:num) ⇒ 0 < n``, LESS_IMP_LESS_OR_EQ]) >>
  `((f64_sign a ≠ f64_sign b) ⇔ (fp64_to_float a).Sign ≠ (fp64_to_float b).Sign)` by
    (Cases_on `f64_sign a` >> Cases_on `f64_sign b` >> simp[f64_decode_sign]) >>
  ASM_SIMP_TAC bool_ss [f64_div_finite_def, f64_round_flags_correct,
    float_div_def, f64_value_units, GSYM f64_finite_zero,
    TypeBase.case_def_of ``:float_value``, pairTheory.pair_case_thm] >>
  Cases_on `f64_sign a` >> Cases_on `f64_sign b` >>
  ASM_SIMP_TAC bool_ss [f64_signed_units_def, real_of_int_neg, real_of_int_num,
    f64_decode_sign, EVAL ``(1w:word1) = 0w``, EVAL ``(0w:word1) = 1w``] >>
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL, GSYM REAL_OF_NUM_POW] >>
  qabbrev_tac `p = 2r pow 1074` >>
  `0 < p ∧ 0 < (&(f64_units b):real)` by simp[Abbr `p`] >>
  AP_TERM_TAC >>
  map_every (fn q => qpat_x_assum q mp_tac) [`0 < p`, `0 < (&(f64_units b):real)`] >>
  RealField.REAL_FIELD_TAC
QED

val _ = List.app cv_auto_trans
  [clear_flags_def, f64_is_subnormal_def, f64_is_signalling_def, f64_round_integer_units_def, f64_add_finite_def,
   f64_div_finite_def, f64_sqrt_positive_def, f64_from_int_def,
   f64_int_magnitude_def, f64_to_int_def];
