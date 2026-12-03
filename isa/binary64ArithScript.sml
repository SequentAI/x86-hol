Theory binary64Arith
Ancestors arithmetic words integer intreal real binary_ieee binary_ieeeProps
          binary64 binary64Flags binary64RoundProof machine_ieee cv_std x86Fp
Libs cv_transLib realLib wordsLib

Definition f64_is_subnormal_def:
  f64_is_subnormal w ⇔ float_is_subnormal (fp64_to_float w)
End

Definition f64_is_signalling_def:
  f64_is_signalling w ⇔ float_is_signalling (fp64_to_float w)
End

Theorem f64_denormal_and_signalling:
  (f64_is_subnormal w ⇔ float_is_subnormal (fp64_to_float w)) ∧
  (f64_is_signalling w ⇔ float_is_signalling (fp64_to_float w))
Proof
  simp[f64_is_subnormal_def, f64_is_signalling_def]
QED

Definition f64_round_integer_units_def:
  f64_round_integer_units m zero_negative (z:int) =
    let (raised, w) = f64_round_flags m (z < 0) (Num (ABS z)) 1 in
      (raised, if f64_is_zero w then f64_with_sign zero_negative 0w else w)
End

Triviality float_round_change_zero_sign:
  float_round_with_flags m s r : flags # (52,11) float =
    (FST (float_round_with_flags m t r : flags # (52,11) float),
     if float_is_zero (SND (float_round_with_flags m t r : flags # (52,11) float)) then
       if s then float_minus_zero (:52 # 11) else float_plus_zero (:52 # 11)
     else SND (float_round_with_flags m t r))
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
        l = f64_magnitude lo
    in (clear_flags with Precision := (l * l ≠ target), n2w (f64_sqrt_code m target lo) : word64)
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

Theorem f64_sqrt_positive_correct:
  f64_is_finite w ∧ ¬f64_is_zero w ∧ ¬f64_sign w ⇒
  (I ## fp64_to_float) (f64_sqrt_positive m w) = float_sqrt m (fp64_to_float w)
Proof
  strip_tac >>
  `0 < f64_code w ∧ f64_code w < 0x7ff0000000000000` by
    (gvs[f64_is_zero_def, f64_is_finite_def, f64_exp_def, DIV_LT_X] >> decide_tac) >>
  `0 < f64_units w ∧ f64_units w < 2 ** 2098` by
    (conj_tac
     >- (simp[f64_units_def] >>
         metis_tac[f64_magnitude_endpoints, f64_magnitude_strict_mono, LESS_IMP_LESS_OR_EQ]) >>
     REWRITE_TAC[f64_units_def, GSYM (cj 2 f64_magnitude_endpoints)] >>
     irule f64_magnitude_strict_mono >> simp[]) >>
  qabbrev_tac `target = f64_units w * 2 ** 1074` >>
  qabbrev_tac `lo = f64_sqrt_bracket 63 target 0 0x7ff0000000000000` >>
  qabbrev_tac `x = sqrt (&(f64_units w) / 2r pow 1074)` >>
  qabbrev_tac `f = fp64_to_float (n2w (f64_sqrt_code m target lo))` >>
  mp_tac (Q.INST [`n` |-> `f64_units w`, `target` |-> `target`,
    `lo` |-> `lo`, `x` |-> `x`, `f` |-> `f`] f64_sqrt_round_correct) >>
  impl_tac >- ASM_SIMP_TAC bool_ss [Abbr `f`, Abbr `x`, Abbr `lo`, Abbr `target`] >>
  strip_tac >>
  `0 ≤ x` by simp[Abbr `x`, SQRT_POS_LE] >>
  `¬((float_round m F x : (52,11 + 1) float).Exponent ≤₊ 1024w)` by
    metis_tac[f64_normal_no_underflow] >>
  `float_value f = Float (float_to_real f)` by
    metis_tac[float_is_finite_float_value] >>
  `largest (:52 # 11) < 2r pow (INT_MIN (:11)) ∧
   2r / 2r pow (INT_MAX (:11)) = 2r pow 52 / 2r pow 1074` by
    (SIMP_TAC arith_ss [largest, UINT_MAX_def, INT_MIN_def, INT_MAX_def,
       dimword_def, EVAL ``dimindex(:11)``, EVAL ``dimindex(:52)``] >>
     CONV_TAC RealField.REAL_RAT_REDUCE_CONV) >>
  `¬(2r pow (INT_MIN (:11)) ≤ x) ∧ ¬(x < 2r pow 52 / 2r pow 1074)` by
    metis_tac[REAL_LET_TRANS, REAL_NOT_LT, REAL_NOT_LE] >>
  `float_round_with_flags m F x =
      (clear_flags with Precision := (f64_magnitude lo * f64_magnitude lo ≠ target), f)` by
    (qpat_x_assum `f = float_round m F x` (fn th =>
       PURE_REWRITE_TAC [float_round_with_flags_def, GSYM th]) >>
     ASM_SIMP_TAC bool_ss [LET_THM, iffRL ABS_REFL, TypeBase.one_one_of ``:float_value``,
       float_is_infinite_def, TypeBase.case_def_of ``:float_value``,
       EVAL ``(n2w (INT_MIN (:11)) : (11 + 1) word)``] >>
     ASM_SIMP_TAC bool_ss (type_rws ``:flags`` @
       [clear_flags_def, pairTheory.PAIR_EQ, flags_component_equality,
        combinTheory.o_THM, combinTheory.K_THM])) >>
  ASM_SIMP_TAC bool_ss [f64_sqrt_positive_def, float_sqrt_def, f64_decode_sign, f64_value_units,
    f64_signed_units_def, real_of_int_num, f64_decode_classification, LET_THM,
    TypeBase.case_def_of ``:float_value``, pairTheory.PAIR_MAP, combinTheory.I_THM,
    pairTheory.FST, pairTheory.SND,
    GSYM (Abbr `target`), GSYM (Abbr `lo`), GSYM (Abbr `x`), GSYM (Abbr `f`)]
QED

Theorem f64_decode_flip_sign:
  fp64_to_float (w ⊕ 0x8000000000000000w) = float_negate (fp64_to_float w) ∧
  (f64_sign (w ⊕ 0x8000000000000000w) ⇔ ¬f64_sign w)
Proof
  `fp64_to_float (w ⊕ 0x8000000000000000w) = float_negate (fp64_to_float w)` by
    (simp[fp64_to_float_def, float_negate_def, float_component_equality] >> WORD_DECIDE_TAC) >>
  simp[] >>
  pop_assum (mp_tac o AP_TERM ``λf:(52,11) float. f.Sign``) >>
  Cases_on `f64_sign w` >> Cases_on `f64_sign (w ⊕ 0x8000000000000000w)` >>
  simp[float_negate_def, f64_decode_sign]
QED

Theorem f64_sub_finite_correct:
  f64_is_finite a ∧ f64_is_finite b ⇒
  (I ## fp64_to_float) (f64_add_finite m a (b ?? 0x8000000000000000w)) =
    float_sub m (fp64_to_float a) (fp64_to_float b)
Proof
  strip_tac >>
  `fp64_to_float (b ?? 0x8000000000000000w) = float_negate (fp64_to_float b)` by
    simp[f64_decode_flip_sign] >>
  `float_is_finite (fp64_to_float a) ∧ float_is_finite (fp64_to_float b)` by
    simp[GSYM f64_decode_classification] >>
  `f64_is_finite (b ?? 0x8000000000000000w)` by simp[f64_decode_classification] >>
  `float_value (fp64_to_float a) = Float (float_to_real (fp64_to_float a)) ∧
   float_value (fp64_to_float b) = Float (float_to_real (fp64_to_float b))` by
    simp[float_is_finite_float_value] >>
  `float_value (float_negate (fp64_to_float b)) = Float (-float_to_real (fp64_to_float b))` by
    simp[float_negate] >>
  ASM_SIMP_TAC bool_ss [f64_add_finite_correct, float_sub_def, float_add_def,
    TypeBase.case_def_of ``:float_value``, pairTheory.pair_case_thm, real_sub, REAL_NEG_EQ0] >>
  Cases_on `f64_sign a` >> Cases_on `f64_sign b` >>
  ASM_SIMP_TAC bool_ss (type_rws ``:(52,11) float`` @
    [float_negate_def, f64_decode_sign, combinTheory.K_THM, EVAL ``¬(0w:word1)``, EVAL ``¬(1w:word1)``,
     EVAL ``(0w:word1) = 1w``, EVAL ``(1w:word1) = 0w``])
QED

Theorem integer_ratio_split:
  0 < d ∧ q = n DIV d ∧ r = n MOD d ∧ t = &r / &d ⇒
    &n / &d = &q + t ∧ 0 ≤ t ∧ t < 1 ∧ (t = 0 ⇔ r = 0) ∧
    (t = 1r / 2 ⇔ d = 2 * r) ∧
    (1r / 2 < t ⇔ d < 2 * r)
Proof
  strip_tac >>
  map_every (fn term => qpat_x_assum term SUBST_ALL_TAC)
    [`t = &r / &d`, `r = n MOD d`, `q = n DIV d`] >>
  `0 < (&d:real)` by simp[] >>
  `n MOD d < d ∧ n = n DIV d * d + n MOD d` by metis_tac[DIVISION] >>
  conj_tac
  >- (CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [ASSUME ``n = n DIV d * d + n MOD d``])) >>
      ASM_SIMP_TAC bool_ss [GSYM REAL_OF_NUM_ADD, GSYM REAL_OF_NUM_MUL, REAL_DIV_ADD] >>
      qpat_x_assum `0 < (&d:real)` mp_tac >>
      RealField.REAL_FIELD_TAC) >>
  ASM_SIMP_TAC bool_ss [REAL_LE_DIV, REAL_POS, REAL_LT_IMP_LE,
    REAL_LT_LDIV_EQ, REAL_LT_RDIV_EQ, REAL_EQ_LDIV_EQ, REAL_MUL_LZERO, REAL_MUL_LID, REAL_LT, REAL_INJ] >>
  `∀a b:real. a = 1 / 2 * b ⇔ b = 2 * a` by REAL_ARITH_TAC >>
  `∀a b:real. 1 / 2 * b < a ⇔ b < 2 * a` by REAL_ARITH_TAC >>
  ASM_SIMP_TAC bool_ss [REAL_OF_NUM_MUL, REAL_OF_NUM_ADD, real_of_num, REAL_LT, REAL_INJ]
QED

Theorem integer_ratio_round:
  0 ≤ t ∧ t < 1 ∧ z = (if neg then -(&q + t) else &q + t) ∧
  (up ⇔ if m = roundTiesToEven then 1r / 2 < t ∨ (t = 1r / 2 ∧ ODD q)
        else round_away m neg ∧ t ≠ 0) ∧
  k = q + (if up then 1 else 0) ∧
  rounded = (if neg then -&k else &k : int) ∧
  f = INT_FLOOR z ∧ df = abs (z - real_of_int f) ⇒
    (case m of
       roundTiesToEven => if df < 1r / 2 ∨ (df = 1r / 2 ∧ EVEN (Num (ABS f)))
                          then f else INT_CEILING z
     | roundTowardPositive => INT_CEILING z
     | roundTowardNegative => f
     | roundTowardZero => if neg then INT_CEILING z else f) = rounded ∧
    (z ≠ real_of_int rounded ⇔ t ≠ 0)
Proof
  strip_tac >>
  map_every (fn term => qpat_x_assum term SUBST_ALL_TAC)
    [`df = abs _`, `f = INT_FLOOR _`, `rounded = _`, `k = q + _`,
     `up ⇔ _`, `z = if neg then _ else _`] >>
  Cases_on `(t:real) = 0`
  >- (Cases_on `neg` >> Cases_on `m` >>
      simp[INT_CEILING_INT_FLOOR, INT_FLOOR_EQNS, round_away_def]) >>
  `INT_FLOOR (&q + t) = &q` by
    (SIMP_TAC bool_ss [INT_FLOOR, real_of_int_add, real_of_int_num] >>
     map_every (fn term => qpat_x_assum term mp_tac) [`0 ≤ (t:real)`, `(t:real) < 1`] >>
     REAL_ARITH_TAC) >>
  `INT_CEILING (&q + t) = &(SUC q)` by
    (ONCE_REWRITE_TAC[INT_CEILING'] >>
     SIMP_TAC bool_ss [real_of_int_num, ADD1, GSYM REAL_OF_NUM_ADD] >>
     map_every (fn term => qpat_x_assum term mp_tac)
       [`0 ≤ (t:real)`, `(t:real) < 1`, `(t:real) ≠ 0`] >>
     REAL_ARITH_TAC) >>
  `(&q + t = &q ⇔ t = 0) ∧ &q + t ≠ &(SUC q)` by
    (qpat_x_assum `(t:real) < 1` mp_tac >>
     SIMP_TAC bool_ss [ADD1, GSYM REAL_OF_NUM_ADD] >> REAL_ARITH_TAC) >>
  `abs ((&q + t) - &q) = t ∧ abs (-(&q + t) - -&q) = t ∧
   abs (-(&q + t) - -&(SUC q)) = 1 - t` by
    (SIMP_TAC bool_ss [ADD1, GSYM REAL_OF_NUM_ADD] >>
     map_every (fn term => qpat_x_assum term mp_tac) [`0 ≤ (t:real)`, `(t:real) < 1`] >>
     REAL_ARITH_TAC) >>
  `¬(1r / 2 < t ∨ (t = 1r / 2 ∧ ODD q)) ⇔
    t < 1r / 2 ∨ (t = 1r / 2 ∧ EVEN q)` by
    (simp[GSYM EVEN_ODD] >> Cases_on `EVEN q` >> ASM_REWRITE_TAC[] >> REAL_ARITH_TAC) >>
  `1 - t < 1r / 2 ⇔ 1r / 2 < t` by REAL_ARITH_TAC >>
  `1 - t = 1r / 2 ⇔ t = 1r / 2` by REAL_ARITH_TAC >>
  Cases_on `neg` >> Cases_on `m` >>
  ASM_SIMP_TAC bool_ss [INT_CEILING_NEG, INT_FLOOR_NEG, round_away_def,
    COND_CLAUSES, TypeBase.case_def_of ``:rounding``, TypeBase.distinct_of ``:rounding``,
    real_of_int_num, real_of_int_neg,
    INT_ABS_NEG, INT_ABS_NUM, NUM_OF_INT, EVEN, GSYM EVEN_ODD, REAL_NEG_EQ, INT_EQ_NEG,
    REAL_NEGNEG] >>
  rpt COND_CASES_TAC >>
  ASM_SIMP_TAC bool_ss [ADD_CLAUSES, GSYM ADD1, real_of_int_num,
    real_of_int_neg, REAL_NEG_EQ, INT_EQ_NEG, REAL_NEGNEG, REAL_ADD_RID] >>
  metis_tac[ODD_EVEN]
QED

Theorem f64_to_int_correct:
  f64_to_int m w =
    OPTION_MAP (λi. (i,float_value (fp64_to_float w) ≠ Float (real_of_int i)))
      (float_to_int m (fp64_to_float w))
Proof
  Cases_on `f64_is_finite w`
  >- (drule f64_value_units >> strip_tac >>
      qabbrev_tac `d = (2:num) ** 1074` >>
      qabbrev_tac `n = f64_units w` >>
      `0 < (d:num)` by simp[Abbr `d`] >>
      qabbrev_tac `q = n DIV d` >>
      qabbrev_tac `r = n MOD d` >>
      qabbrev_tac `t = &r / &d : real` >>
      mp_tac (Q.INST [`d` |-> `d`, `n` |-> `n`, `q` |-> `q`,
        `r` |-> `r`, `t` |-> `t`] integer_ratio_split) >>
      impl_tac >- ASM_SIMP_TAC bool_ss [Abbr `q`, Abbr `r`, Abbr `t`] >>
      strip_tac >>
      RULE_ASSUM_TAC (REWRITE_RULE[REAL_OF_NUM_POW]) >>
      qabbrev_tac `z = if f64_sign w then -(&q + t) else &q + t : real` >>
      qabbrev_tac `up = if m = roundTiesToEven then 1r / 2 < t ∨ (t = 1r / 2 ∧ ODD q)
                        else round_away m (f64_sign w) ∧ t ≠ 0` >>
      qabbrev_tac `k = q + if up then 1 else 0` >>
      mp_tac (Q.INST [`q` |-> `q`, `t` |-> `t`, `neg` |-> `f64_sign w`,
        `z` |-> `z`, `up` |-> `up`, `k` |-> `k`,
        `rounded` |-> `if f64_sign w then -&k else &k : int`,
        `f` |-> `INT_FLOOR z`, `df` |-> `abs (z - real_of_int (INT_FLOOR z))`] integer_ratio_round) >>
      ASM_SIMP_TAC bool_ss [Abbr `z`, Abbr `up`, Abbr `k`] >>
      ASM_SIMP_TAC bool_ss [LET_THM, GSYM (Abbr `n`), GSYM (Abbr `d`),
        f64_to_int_def, f64_int_magnitude_def, float_to_int_def, f64_signed_units_def,
        f64_decode_sign, pairTheory.pair_case_thm, real_of_int_neg, real_of_int_num,
        TypeBase.case_def_of ``:float_value``, TypeBase.one_one_of ``:float_value``,
        GSYM (Abbr `q`), GSYM (Abbr `r`), optionTheory.OPTION_MAP_DEF] >>
      Cases_on `f64_sign w` >>
      ASM_SIMP_TAC bool_ss [COND_CLAUSES, EVAL ``(0w:word1) = 1w``,
        pairTheory.UNCURRY_DEF, real_of_int_neg, real_of_int_num,
        GSYM neg_rat, optionTheory.SOME_11, pairTheory.PAIR_EQ] >>
      strip_tac >> ASM_SIMP_TAC bool_ss [REAL_OF_NUM_POW] >> metis_tac[]) >>
  Cases_on `float_value (fp64_to_float w)` >>
  gvs[f64_decode_classification, float_is_finite_def, f64_to_int_def, float_to_int_def]
QED

val _ = List.app
  (cv_auto_trans o SIMP_RULE (srw_ss()) [fp_is_subnormal_bits, fp_is_signalling_bits, fp_is_nan_bits,
                                        fp64_to_float_def])
  [f64_is_subnormal_def, f64_is_signalling_def];

val _ = List.app cv_auto_trans
  [clear_flags_def, f64_round_integer_units_def, f64_add_finite_def,
   f64_div_finite_def, f64_sqrt_positive_def, f64_from_int_def,
   f64_int_magnitude_def, f64_to_int_def];
