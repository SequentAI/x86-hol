Theory binary32Arith
Ancestors arithmetic words integer intreal real binary_ieee binary_ieeeProps
          binary32 binary32Flags binary64RoundProof binaryFloatGrid machine_ieee cv_std
Libs cv_transLib realLib wordsLib

Definition f32_is_subnormal_def:
  f32_is_subnormal w ⇔ float_is_subnormal (fp32_to_float w)
End

Definition f32_is_signalling_def:
  f32_is_signalling w ⇔ float_is_signalling (fp32_to_float w)
End

Theorem f32_denormal_and_signalling:
  (f32_is_subnormal w ⇔ float_is_subnormal (fp32_to_float w)) ∧
  (f32_is_signalling w ⇔ float_is_signalling (fp32_to_float w))
Proof
  simp[f32_is_subnormal_def, f32_is_signalling_def]
QED

Definition f32_round_integer_units_def:
  f32_round_integer_units m zero_negative (z:int) =
    let (raised, w) = f32_round_flags m (z < 0) (Num (ABS z)) 1 in
      (raised, if f32_is_zero w then f32_with_sign zero_negative 0w else w)
End

Theorem f32_round_integer_units_correct:
  (I ## fp32_to_float) (f32_round_integer_units m s z) =
    float_round_with_flags m s (real_of_int z / 2r pow 149)
Proof
  Cases_on `f32_round_flags m (z < 0) (Num (ABS z)) 1` >>
  mp_tac (Q.INST [`d` |-> `1n`, `s` |-> `(z:int) < 0`, `n` |-> `Num (ABS z)`]
    f32_round_flags_correct) >>
  ASM_SIMP_TAC bool_ss [f32_round_integer_units_def, pairTheory.PAIR_MAP, pairTheory.FST,
    EVAL ``0 < (1:num)``, pairTheory.SND, pairTheory.pair_case_thm, combinTheory.I_THM, REAL_MUL_LID,
    signed_integral_units] >>
  disch_then (assume_tac o SYM) >>
  PURE_ONCE_REWRITE_TAC [Q.INST [`t` |-> `(z:int) < 0`]
    (INST_TYPE [``:'t`` |-> ``:23``, ``:'w`` |-> ``:8``] float_round_change_zero_sign)] >>
  ASM_SIMP_TAC bool_ss [LET_THM, pairTheory.FST, pairTheory.SND,
    pairTheory.UNCURRY_DEF, boolTheory.COND_RAND,
    f32_decode_specials, GSYM (cj 3 f32_decode_classification)]
QED

Definition f32_add_finite_def:
  f32_add_finite m a b =
    let x = f32_signed_units a; y = f32_signed_units b;
        negative = if f32_is_zero a ∧ f32_is_zero b ∧ f32_sign a = f32_sign b
                   then f32_sign a else m = roundTowardNegative
    in f32_round_integer_units m negative (x + y)
End

Definition f32_fma_finite_def:
  f32_fma_finite m a b c =
    let d = 2 ** 149;
        sum_units = f32_signed_units a * f32_signed_units b + f32_signed_units c * &d;
        product_negative = (f32_sign a ≠ f32_sign b);
        negative = if sum_units = 0 then
          if (f32_is_zero a ∨ f32_is_zero b) ∧ f32_is_zero c ∧
             product_negative = f32_sign c
          then product_negative else m = roundTowardNegative
          else sum_units < 0
    in f32_round_flags m negative (Num (ABS sum_units)) d
End

Definition f32_div_finite_def:
  f32_div_finite m a b =
    f32_round_flags m (f32_sign a ≠ f32_sign b) (f32_units a * 2 ** 149) (f32_units b)
End

Definition f32_sqrt_positive_def:
  f32_sqrt_positive m w =
    let target = f32_units w * 2 ** 149;
        lo = f32_sqrt_bracket 31 target 0 0x7f800000;
        l = f32_magnitude lo
    in (clear_flags with Precision := (l * l ≠ target), n2w (f32_sqrt_code m target lo) : word32)
End

Definition f32_from_int_def:
  f32_from_int m (z:int) = f32_round_integer_units m F (z * &(2 ** 149))
End

Definition f32_int_magnitude_def:
  f32_int_magnitude m neg n =
    let d = 2 ** 149;
        q = n DIV d;
        r = n MOD d;
        up = if m = roundTiesToEven then d < 2 * r ∨ (d = 2 * r ∧ ODD q)
             else round_away m neg ∧ r ≠ 0
    in (q + if up then 1 else 0, r ≠ 0)
End

Definition f32_to_int_def:
  f32_to_int m w =
    if f32_is_finite w then
      let neg = f32_sign w;
          (absolute, inexact) = f32_int_magnitude m neg (f32_units w)
      in SOME (if neg then -&absolute else &absolute : int, inexact)
    else NONE
End

Triviality f32_finite_zero:
  f32_is_finite w ⇒ (f32_is_zero w ⇔ real_of_int (f32_signed_units w) / 2r pow 149 = 0)
Proof
  strip_tac >>
  ASM_SIMP_TAC bool_ss [f32_decode_classification, float_is_zero_float_value_EQ0,
    f32_value_units, TypeBase.one_one_of ``:float_value``]
QED

Theorem f32_add_finite_correct:
  f32_is_finite a ∧ f32_is_finite b ⇒
  (I ## fp32_to_float) (f32_add_finite m a b) =
    float_add m (fp32_to_float a) (fp32_to_float b)
Proof
  strip_tac >>
  ASM_SIMP_TAC bool_ss [f32_add_finite_def, f32_round_integer_units_correct,
    float_add_def, LET_THM, f32_value_units, GSYM f32_finite_zero,
    TypeBase.case_def_of ``:float_value``, pairTheory.pair_case_thm] >>
  Cases_on `f32_sign a` >> Cases_on `f32_sign b` >>
  ASM_SIMP_TAC bool_ss [f32_decode_sign, EVAL ``(0w:word1) = 1w``,
    EVAL ``(1w:word1) = 0w``, real_of_int_add, real_div, REAL_ADD_RDISTRIB]
QED

Theorem f32_fma_finite_correct:
  f32_is_finite a ∧ f32_is_finite b ∧ f32_is_finite c ⇒
  (I ## fp32_to_float) (f32_fma_finite m a b c) =
    float_mul_add m (fp32_to_float a) (fp32_to_float b) (fp32_to_float c)
Proof
  strip_tac >>
  SIMP_TAC bool_ss [f32_fma_finite_def, LET_THM, REAL_OF_NUM_POW,
    MP (Q.INST [`d` |-> `2 ** 149`] f32_round_flags_correct)
      (EQT_ELIM (EVAL ``0 < (2 ** 149:num)``))] >>
  CONV_TAC SYM_CONV >>
  irule float_mul_add_finite_units >>
  ASM_SIMP_TAC bool_ss [EVAL ``0 < (2 ** 149:num)``] >>
  conj_tac
  >- (Cases_on `f32_sign a` >> Cases_on `f32_sign b` >> Cases_on `f32_sign c` >>
      ASM_SIMP_TAC bool_ss [GSYM (cj 3 f32_decode_classification),
        f32_decode_sign, EVAL ``(0w:word1) = 1w``, EVAL ``(1w:word1) = 0w``]) >>
  qexistsl_tac [`f32_signed_units a`, `f32_signed_units b`, `f32_signed_units c`] >>
  ASM_SIMP_TAC bool_ss [f32_value_units, REAL_OF_NUM_POW]
QED

Theorem f32_from_int_correct:
  (I ## fp32_to_float) (f32_from_int m z) =
    float_round_with_flags m F (real_of_int z)
Proof
  SIMP_TAC bool_ss [f32_from_int_def, f32_round_integer_units_correct,
                    real_of_int_mul, real_of_int_num, GSYM REAL_OF_NUM_POW] >>
  AP_TERM_TAC >>
  qabbrev_tac `p = 2r pow 149` >>
  `0 < p` by simp[Abbr `p`] >>
  qpat_x_assum `0 < p` mp_tac >>
  RealField.REAL_FIELD_TAC
QED

Theorem f32_div_finite_correct:
  f32_is_finite a ∧ f32_is_finite b ∧ ¬f32_is_zero b ⇒
  (I ## fp32_to_float) (f32_div_finite m a b) =
    float_div m (fp32_to_float a) (fp32_to_float b)
Proof
  strip_tac >>
  `1 ≤ f32_code b ∧ f32_code b < 0x7f800000` by
    (gvs[f32_is_zero_def, f32_is_finite_def, f32_exp_def, DIV_LT_X] >> decide_tac) >>
  `0 < f32_units b` by
    (simp[f32_units_def] >>
     metis_tac[f32_magnitude_endpoints, f32_magnitude_strict_mono,
               DECIDE ``1 ≤ (n:num) ⇒ 0 < n``, LESS_IMP_LESS_OR_EQ]) >>
  `((f32_sign a ≠ f32_sign b) ⇔ (fp32_to_float a).Sign ≠ (fp32_to_float b).Sign)` by
    (Cases_on `f32_sign a` >> Cases_on `f32_sign b` >> simp[f32_decode_sign]) >>
  ASM_SIMP_TAC bool_ss [f32_div_finite_def, f32_round_flags_correct,
    float_div_def, f32_value_units, GSYM f32_finite_zero,
    TypeBase.case_def_of ``:float_value``, pairTheory.pair_case_thm] >>
  Cases_on `f32_sign a` >> Cases_on `f32_sign b` >>
  ASM_SIMP_TAC bool_ss [f32_signed_units_def, real_of_int_neg, real_of_int_num,
    f32_decode_sign, EVAL ``(1w:word1) = 0w``, EVAL ``(0w:word1) = 1w``] >>
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL, GSYM REAL_OF_NUM_POW] >>
  qabbrev_tac `p = 2r pow 149` >>
  `0 < p ∧ 0 < (&(f32_units b):real)` by simp[Abbr `p`] >>
  AP_TERM_TAC >>
  map_every (fn q => qpat_x_assum q mp_tac) [`0 < p`, `0 < (&(f32_units b):real)`] >>
  RealField.REAL_FIELD_TAC
QED

Theorem f32_sqrt_positive_correct:
  f32_is_finite w ∧ ¬f32_is_zero w ∧ ¬f32_sign w ⇒
  (I ## fp32_to_float) (f32_sqrt_positive m w) = float_sqrt m (fp32_to_float w)
Proof
  strip_tac >>
  `0 < f32_code w ∧ f32_code w < 0x7f800000` by
    (gvs[f32_is_zero_def, f32_is_finite_def, f32_exp_def, DIV_LT_X] >> decide_tac) >>
  `0 < f32_units w ∧ f32_units w < 2 ** 277` by
    (conj_tac
     >- (simp[f32_units_def] >>
         metis_tac[f32_magnitude_endpoints, f32_magnitude_strict_mono, LESS_IMP_LESS_OR_EQ]) >>
     REWRITE_TAC[f32_units_def, GSYM (cj 2 f32_magnitude_endpoints)] >>
     irule f32_magnitude_strict_mono >> simp[]) >>
  qabbrev_tac `target = f32_units w * 2 ** 149` >>
  qabbrev_tac `lo = f32_sqrt_bracket 31 target 0 0x7f800000` >>
  qabbrev_tac `x = sqrt (&(f32_units w) / 2r pow 149)` >>
  qabbrev_tac `f = fp32_to_float (n2w (f32_sqrt_code m target lo))` >>
  mp_tac (Q.INST [`n` |-> `f32_units w`, `target` |-> `target`,
    `lo` |-> `lo`, `x` |-> `x`, `f` |-> `f`] f32_sqrt_round_correct) >>
  impl_tac >- ASM_SIMP_TAC bool_ss [Abbr `f`, Abbr `x`, Abbr `lo`, Abbr `target`] >>
  strip_tac >>
  `0 ≤ x` by simp[Abbr `x`, SQRT_POS_LE] >>
  `¬((float_round m F x : (23,8 + 1) float).Exponent ≤₊ 128w)` by
    metis_tac[f32_normal_no_underflow] >>
  `float_value f = Float (float_to_real f)` by
    metis_tac[float_is_finite_float_value] >>
  `largest (:23 # 8) < 2r pow (INT_MIN (:8)) ∧
   2r / 2r pow (INT_MAX (:8)) = 2r pow 23 / 2r pow 149` by
    (SIMP_TAC arith_ss [largest, UINT_MAX_def, INT_MIN_def, INT_MAX_def,
       dimword_def, EVAL ``dimindex(:8)``, EVAL ``dimindex(:23)``] >>
     CONV_TAC RealField.REAL_RAT_REDUCE_CONV) >>
  `¬(2r pow (INT_MIN (:8)) ≤ x) ∧ ¬(x < 2r pow 23 / 2r pow 149)` by
    metis_tac[REAL_LET_TRANS, REAL_NOT_LT, REAL_NOT_LE] >>
  `float_round_with_flags m F x =
      (clear_flags with Precision := (f32_magnitude lo * f32_magnitude lo ≠ target), f)` by
    (qpat_x_assum `f = float_round m F x` (fn th =>
       PURE_REWRITE_TAC [float_round_with_flags_def, GSYM th]) >>
     ASM_SIMP_TAC bool_ss [LET_THM, iffRL ABS_REFL, TypeBase.one_one_of ``:float_value``,
       float_is_infinite_def, TypeBase.case_def_of ``:float_value``,
       EVAL ``(n2w (INT_MIN (:8)) : (8 + 1) word)``] >>
     ASM_SIMP_TAC bool_ss (type_rws ``:flags`` @
       [clear_flags_def, pairTheory.PAIR_EQ, flags_component_equality,
        combinTheory.o_THM, combinTheory.K_THM])) >>
  ASM_SIMP_TAC bool_ss [f32_sqrt_positive_def, float_sqrt_def, f32_decode_sign, f32_value_units,
    f32_signed_units_def, real_of_int_num, f32_decode_classification, LET_THM,
    TypeBase.case_def_of ``:float_value``, pairTheory.PAIR_MAP, combinTheory.I_THM,
    pairTheory.FST, pairTheory.SND,
    GSYM (Abbr `target`), GSYM (Abbr `lo`), GSYM (Abbr `x`), GSYM (Abbr `f`)]
QED

Theorem f32_decode_flip_sign:
  fp32_to_float (w ⊕ 0x80000000w) = float_negate (fp32_to_float w) ∧
  (f32_sign (w ⊕ 0x80000000w) ⇔ ¬f32_sign w)
Proof
  `fp32_to_float (w ⊕ 0x80000000w) = float_negate (fp32_to_float w)` by
    (simp[fp32_to_float_def, float_negate_def, float_component_equality] >> WORD_DECIDE_TAC) >>
  simp[] >>
  pop_assum (mp_tac o AP_TERM ``λf:(23,8) float. f.Sign``) >>
  Cases_on `f32_sign w` >> Cases_on `f32_sign (w ⊕ 0x80000000w)` >>
  simp[float_negate_def, f32_decode_sign]
QED

Theorem f32_sub_finite_correct:
  f32_is_finite a ∧ f32_is_finite b ⇒
  (I ## fp32_to_float) (f32_add_finite m a (b ?? 0x80000000w)) =
    float_sub m (fp32_to_float a) (fp32_to_float b)
Proof
  strip_tac >>
  `fp32_to_float (b ?? 0x80000000w) = float_negate (fp32_to_float b)` by
    simp[f32_decode_flip_sign] >>
  `float_is_finite (fp32_to_float a) ∧ float_is_finite (fp32_to_float b)` by
    simp[GSYM f32_decode_classification] >>
  `f32_is_finite (b ?? 0x80000000w)` by simp[f32_decode_classification] >>
  `float_value (fp32_to_float a) = Float (float_to_real (fp32_to_float a)) ∧
   float_value (fp32_to_float b) = Float (float_to_real (fp32_to_float b))` by
    simp[float_is_finite_float_value] >>
  `float_value (float_negate (fp32_to_float b)) = Float (-float_to_real (fp32_to_float b))` by
    simp[float_negate] >>
  ASM_SIMP_TAC bool_ss [f32_add_finite_correct, float_sub_def, float_add_def,
    TypeBase.case_def_of ``:float_value``, pairTheory.pair_case_thm, real_sub, REAL_NEG_EQ0] >>
  Cases_on `f32_sign a` >> Cases_on `f32_sign b` >>
  ASM_SIMP_TAC bool_ss (type_rws ``:(23,8) float`` @
    [float_negate_def, f32_decode_sign, combinTheory.K_THM, EVAL ``¬(0w:word1)``, EVAL ``¬(1w:word1)``,
     EVAL ``(0w:word1) = 1w``, EVAL ``(1w:word1) = 0w``])
QED

Theorem f32_to_int_correct:
  f32_to_int m w =
    OPTION_MAP (λi. (i,float_value (fp32_to_float w) ≠ Float (real_of_int i)))
      (float_to_int m (fp32_to_float w))
Proof
  Cases_on `f32_is_finite w`
  >- (drule f32_value_units >> strip_tac >>
      qabbrev_tac `d = (2:num) ** 149` >>
      qabbrev_tac `n = f32_units w` >>
      `0 < (d:num)` by simp[Abbr `d`] >>
      qabbrev_tac `q = n DIV d` >>
      qabbrev_tac `r = n MOD d` >>
      qabbrev_tac `t = &r / &d : real` >>
      mp_tac (Q.INST [`d` |-> `d`, `n` |-> `n`, `q` |-> `q`,
        `r` |-> `r`, `t` |-> `t`] integer_ratio_split) >>
      impl_tac >- ASM_SIMP_TAC bool_ss [Abbr `q`, Abbr `r`, Abbr `t`] >>
      strip_tac >>
      RULE_ASSUM_TAC (REWRITE_RULE[REAL_OF_NUM_POW]) >>
      qabbrev_tac `z = if f32_sign w then -(&q + t) else &q + t : real` >>
      qabbrev_tac `up = if m = roundTiesToEven then 1r / 2 < t ∨ (t = 1r / 2 ∧ ODD q)
                        else round_away m (f32_sign w) ∧ t ≠ 0` >>
      qabbrev_tac `k = q + if up then 1 else 0` >>
      mp_tac (Q.INST [`q` |-> `q`, `t` |-> `t`, `neg` |-> `f32_sign w`,
        `z` |-> `z`, `up` |-> `up`, `k` |-> `k`,
        `rounded` |-> `if f32_sign w then -&k else &k : int`,
        `f` |-> `INT_FLOOR z`, `df` |-> `abs (z - real_of_int (INT_FLOOR z))`] integer_ratio_round) >>
      ASM_SIMP_TAC bool_ss [Abbr `z`, Abbr `up`, Abbr `k`] >>
      ASM_SIMP_TAC bool_ss [LET_THM, GSYM (Abbr `n`), GSYM (Abbr `d`),
        f32_to_int_def, f32_int_magnitude_def, float_to_int_def, f32_signed_units_def,
        f32_decode_sign, pairTheory.pair_case_thm, real_of_int_neg, real_of_int_num,
        TypeBase.case_def_of ``:float_value``, TypeBase.one_one_of ``:float_value``,
        GSYM (Abbr `q`), GSYM (Abbr `r`), optionTheory.OPTION_MAP_DEF] >>
      Cases_on `f32_sign w` >>
      ASM_SIMP_TAC bool_ss [COND_CLAUSES, EVAL ``(0w:word1) = 1w``,
        pairTheory.UNCURRY_DEF, real_of_int_neg, real_of_int_num,
        GSYM neg_rat, optionTheory.SOME_11, pairTheory.PAIR_EQ] >>
      strip_tac >> ASM_SIMP_TAC bool_ss [REAL_OF_NUM_POW] >> metis_tac[]) >>
  Cases_on `float_value (fp32_to_float w)` >>
  gvs[f32_decode_classification, float_is_finite_def, f32_to_int_def, float_to_int_def]
QED

val _ = List.app
  (cv_auto_trans o SIMP_RULE (srw_ss()) [float_is_subnormal_def, float_is_signalling_def,
     GSYM (cj 1 f32_decode_classification), fp32_to_float_def])
  [f32_is_subnormal_def, f32_is_signalling_def];

val _ = List.app cv_auto_trans
  [f32_round_integer_units_def, f32_add_finite_def, f32_fma_finite_def,
   f32_div_finite_def, f32_sqrt_positive_def, f32_from_int_def,
   f32_int_magnitude_def, f32_to_int_def];

Theorem f32_fma_cancellation:
  f32_fma_finite roundTiesToEven 0x3F800001w 0x3F7FFFFEw 0xBF800000w =
    (clear_flags, 0xA8800000w) ∧
  SND (f32_add_finite roundTiesToEven
    (SND (f32_mul_finite roundTiesToEven 0x3F800001w 0x3F7FFFFEw))
    0xBF800000w) = 0w
Proof
  CONV_TAC cv_eval
QED
