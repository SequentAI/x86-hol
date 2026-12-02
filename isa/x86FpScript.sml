Theory x86Fp
Ancestors binary_ieee words real cv_std
Libs cv_transLib wordsLib realLib

Theorem fp_is_nan_bits[cv_inline]:
  float_is_nan x ⇔ x.Exponent = UINT_MAXw ∧ x.Significand ≠ 0w
Proof
  rw[float_is_nan_def, float_value_def]
QED

Theorem fp_is_infinite_bits[cv_inline]:
  float_is_infinite x ⇔ x.Exponent = UINT_MAXw ∧ x.Significand = 0w
Proof
  rw[float_is_infinite_def, float_value_def]
QED

Theorem fp_is_zero_bits[cv_inline] = float_is_zero
Theorem fp_is_subnormal_bits[cv_inline] = float_is_subnormal_def
Theorem fp_is_signalling_bits[cv_inline] = float_is_signalling_def

Definition fp_magnitude_lt_def:
  fp_magnitude_lt (a:('t,'w) float) b ⇔
    if a.Exponent = b.Exponent then a.Significand <₊ b.Significand
    else a.Exponent <₊ b.Exponent
End

Triviality fp_magnitude_lt_real:
  abs (float_to_real a) < abs (float_to_real b) ⇔ fp_magnitude_lt a b
Proof
  Cases_on `a.Exponent = b.Exponent`
  >- (simp[fp_magnitude_lt_def, float_to_real_def, abs_float_value,
           ABS_MUL, iffRL ABS_REFL, REAL_LE_ADD, REAL_LE_DIV, REAL_LT_DIV,
           REAL_LT_LMUL, REAL_LT_RDIV, WORD_LO] >>
      rw[] >> simp[ABS_MUL, iffRL ABS_REFL, REAL_LE_ADD, REAL_LE_DIV,
                   REAL_LT_DIV, REAL_LT_LMUL, REAL_LT_RDIV]) >>
  simp[fp_magnitude_lt_def] >>
  `abs (float_to_real a) ≠ abs (float_to_real b)` by
    (once_rewrite_tac[GSYM float_to_real_float_abs] >>
     PURE_REWRITE_TAC[float_to_real_eq] >> simp[float_is_zero] >>
     strip_tac >> gvs[] >>
     metis_tac[float_abs_Exponent]) >>
  metis_tac[Exponent_monotone, REAL_LT_TOTAL, WORD_LOWER_OR_EQ,
            WORD_NOT_LOWER_EQUAL]
QED

Triviality fp_real_signed:
  float_to_real f =
    if f.Sign = 1w then -abs (float_to_real f) else abs (float_to_real f)
Proof
  Cases_on `f.Sign = 1w` >> simp[]
  >- (`float_negate (float_abs f) = f` by
        simp[float_negate_def, float_abs_def, float_component_equality] >>
      metis_tac[float_to_real_negate, float_to_real_float_abs]) >>
  `f.Sign = 0w` by metis_tac[WORD_DECIDE ``(s:word1) ≠ 1w ⇔ s = 0w``] >>
  `float_abs f = f` by simp[float_abs_def, float_component_equality] >>
  metis_tac[float_to_real_float_abs, ABS_POS]
QED

Definition fp_real_lt_def:
  fp_real_lt (a:('t,'w) float) b ⇔
    if a.Sign = b.Sign then
      if a.Sign = 1w then fp_magnitude_lt b a else fp_magnitude_lt a b
    else a.Sign = 1w ∧ ¬(float_is_zero a ∧ float_is_zero b)
End

Triviality fp_real_lt_correct:
  float_to_real a < float_to_real b ⇔ fp_real_lt a b
Proof
  once_rewrite_tac[fp_real_signed] >>
  Cases_on `a.Sign = b.Sign` >>
  Cases_on `a.Sign = 1w` >>
  Cases_on `b.Sign = 1w` >>
  gvs[fp_real_lt_def, fp_magnitude_lt_real] >>
  metis_tac[WORD_DECIDE ``(s:word1) ≠ 1w ⇔ s = 0w``,
    REAL_ARITH ``0r ≤ a ∧ 0r ≤ b ⇒ (-a < b ⇔ ¬(a = 0 ∧ b = 0))``,
    REAL_ARITH ``0r ≤ a ∧ 0r ≤ b ⇒ ¬(a < -b)``, ABS_POS, ABS_ZERO, float_is_zero_to_real]
QED

Theorem fp_compare_bits[cv_inline]:
  float_compare a b =
    if float_is_nan a ∨ float_is_nan b then UN
    else if float_is_infinite a then
      if float_is_infinite b ∧ a.Sign = b.Sign then EQ
      else if a.Sign = 1w then LT else GT
    else if float_is_infinite b then if b.Sign = 1w then GT else LT
    else if fp_real_lt a b then LT
    else if a = b ∨ (float_is_zero a ∧ float_is_zero b) then EQ else GT
Proof
  Cases_on `a.Exponent = UINT_MAXw` >>
  Cases_on `b.Exponent = UINT_MAXw` >>
  Cases_on `a.Significand = 0w` >>
  Cases_on `b.Significand = 0w` >>
  gvs[float_compare_def, float_value_def, fp_is_nan_bits, fp_is_infinite_bits,
      fp_real_lt_correct, float_to_real_eq] >> rw[] >> gvs[]
QED

Theorem fp_magnitude_lt_cv[cv_inline] = fp_magnitude_lt_def
Theorem fp_real_lt_cv[cv_inline] = fp_real_lt_def
