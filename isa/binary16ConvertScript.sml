Theory binary16Convert
Ancestors arithmetic words real intreal bit logroot cv_std machine_ieee binary_ieee binary_ieeeProps
          binary16 binary16Flags binary32
Libs cv_transLib wordsLib realLib numLib

val () = numLib.temp_prefer_num ();

Definition f16_widen_code_def:
  f16_widen_code e f =
    if e = 0 then
      if f = 0 then 0
      else
        let k = bit$LOG2 f in
        (103 + k) * 2 ** 23 + (f - 2 ** k) * 2 ** (23 - k)
    else (e + 112) * 2 ** 23 + f * 2 ** 13
End

Triviality normal_binary32_code:
  0 < e ∧ e < 255 ∧ f < 2 ** 23 ⇒
  e * 2 ** 23 + f < 0x7f800000 ∧
  f32_magnitude (e * 2 ** 23 + f) = (2 ** 23 + f) * 2 ** (e - 1)
Proof
  strip_tac >>
  simp[f32_magnitude_def, ADD_DIV_RWT, LESS_DIV_EQ_ZERO,
       MOD_MULT, MOD_LESS] >> fs[] >> decide_tac
QED

Triviality f16_widen_subnormal:
  f < 1024 ⇒
  f16_widen_code 0 f < 0x7f800000 ∧
  f32_magnitude (f16_widen_code 0 f) = f * 2 ** 125
Proof
  strip_tac >> Cases_on `f = 0` >> simp[f16_widen_code_def, f32_magnitude_endpoints] >>
  qabbrev_tac `k = bit$LOG2 f` >>
  `2 ** k ≤ f ∧ f < 2 ** SUC k` by
    (qspec_then `f` mp_tac LOG2_PROPERTY >> simp[Abbr `k`, bitTheory.LOG2_def] >>
     decide_tac) >>
  `k < 10` by
    (qspecl_then [`f`, `1023`] mp_tac LOG2_LE >>
     simp[Abbr `k`, bitTheory.LOG2_def, EVAL ``logroot$LOG 2 1023``] >>
     decide_tac) >>
  `(f - 2 ** k) * 2 ** (23 - k) < 2 ** 23` by
    (qpat_x_assum `f < 2 ** SUC k` mp_tac >>
     PURE_REWRITE_TAC [EXP, DECIDE ``2 * x = x + x:num``] >>
     strip_tac >>
     `f - 2 ** k < 2 ** k` by decide_tac >>
     `2 ** k * 2 ** (23 - k) = 2 ** 23` by simp[GSYM EXP_ADD] >>
     pop_assum (PURE_REWRITE_TAC o single o SYM) >> simp[LT_MULT_RCANCEL]) >>
  `0 < 103 + k ∧ 103 + k < 255` by decide_tac >>
  drule_all (Q.INST [`e` |-> `103 + k`, `f` |-> `(f - 2 ** k) * 2 ** (23 - k)`]
    normal_binary32_code) >>
  simp[] >>
  disch_then (fn th => simp[th]) >>
  simp[] >>
  `8388608 = 2 ** k * 2 ** (23 - k)` by simp[GSYM EXP_ADD] >>
  pop_assum SUBST1_TAC >>
  PURE_REWRITE_TAC[GSYM RIGHT_ADD_DISTRIB] >>
  PURE_REWRITE_TAC[GSYM MULT_ASSOC, GSYM EXP_ADD] >>
  `(f - 2 ** k) + 2 ** k = f ∧ 23 - k + (k + 102) = 125` by decide_tac >>
  simp[]
QED

Triviality f16_widen_normal:
  0 < e ∧ e < 31 ∧ f < 1024 ⇒
  f16_widen_code e f < 0x7f800000 ∧
  f32_magnitude (f16_widen_code e f) = (1024 + f) * 2 ** (e - 1) * 2 ** 125
Proof
  strip_tac >> simp[f16_widen_code_def] >>
  `0 < e + 112 ∧ e + 112 < 255 ∧ f * 2 ** 13 < 2 ** 23` by simp[] >>
  drule_all normal_binary32_code >>
  simp[] >> disch_then (fn th => simp[th]) >>
  simp[] >>
  `8192 * f + 8388608 = (f + 1024) * 2 ** 13` by simp[] >>
  pop_assum SUBST1_TAC >>
  `2 ** 13 * 2 ** (e + 111) = 2 ** (e - 1) * 2 ** 125` by
    (PURE_REWRITE_TAC [GSYM EXP_ADD] >>
     `13 + (e + 111) = e - 1 + 125` by decide_tac >> simp[]) >>
  PURE_REWRITE_TAC[GSYM MULT_ASSOC] >>
  asm_simp_tac bool_ss [] >>
  CONV_TAC (LAND_CONV (REWR_CONV MULT_ASSOC) THENC RAND_CONV (REWR_CONV MULT_COMM)) >>
  simp[]
QED

Definition f16_to_f32_def:
  f16_to_f32 w =
    let e = f16_exp w; f = f16_frac w in
    f32_with_sign (f16_sign w)
      (n2w (if e = 31 then 0x7f800000 + f * 2 ** 13 +
                           (if 0 < f ∧ f < 512 then 2 ** 22 else 0)
            else f16_widen_code e f))
End

Theorem f16_to_f32_exact:
  f16_is_finite w ⇒
  float_is_finite (fp32_to_float (f16_to_f32 w)) ∧
  float_to_real (fp32_to_float (f16_to_f32 w)) = float_to_real (fp16_to_float w) ∧
  (fp32_to_float (f16_to_f32 w)).Sign = (fp16_to_float w).Sign
Proof
  strip_tac >>
  qabbrev_tac `c = f16_code w` >>
  qabbrev_tac `e = f16_exp w` >>
  qabbrev_tac `f = f16_frac w` >>
  `e < 31 ∧ f < 1024 ∧ c < 0x7c00` by
    (fs[f16_is_finite_def, Abbr `e`, Abbr `f`, Abbr `c`, f16_frac_def, f16_exp_def] >>
     gvs[DIV_LT_X]) >>
  `f16_widen_code e f < 0x7f800000 ∧
   f32_magnitude (f16_widen_code e f) = f16_magnitude c * 2 ** 125` by
    (Cases_on `e = 0`
     >- (`c = f ∧ c DIV 1024 = 0` by
          (fs[Abbr `e`, Abbr `f`, Abbr `c`, f16_exp_def, f16_frac_def, DIV_EQ_0] >>
           simp[LESS_DIV_EQ_ZERO]) >>
         simp[f16_magnitude_def, f16_widen_subnormal, LESS_DIV_EQ_ZERO]) >>
     `c DIV 1024 = e ∧ c MOD 1024 = f` by simp[Abbr `e`, Abbr `f`, Abbr `c`, f16_exp_def, f16_frac_def] >>
     simp[f16_magnitude_def, f16_widen_normal]) >>
  `f16_to_f32 w = f32_with_sign (f16_sign w) (n2w (f16_widen_code e f))` by
    (simp[f16_to_f32_def, LET_THM] >> fs[Abbr `e`, Abbr `f`]) >>
  `float_to_real (fp16_to_float w) = real_of_int (f16_signed_units w) / 2r pow 24` by
    (drule f16_value_units >>
     `float_is_finite (fp16_to_float w)` by metis_tac[f16_decode_classification] >>
     asm_simp_tac bool_ss [float_value_eq_float_to_real, TypeBase.one_one_of ``:float_value``]) >>
  simp[f32_decode_finite_value, f32_decode_fields, f16_decode_sign] >>
  qpat_x_assum `Abbrev (c = _)` (assume_tac o GSYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  simp[f16_signed_units_def, f16_units_def, real_of_int_neg, real_of_int_num,
       neg_rat, REAL_OF_NUM_MUL] >>
  Cases_on `f16_sign w` >>
  simp[real_of_int_neg, real_of_int_num, REAL_OF_NUM_MUL] >> REAL_ARITH_TAC
QED

Definition f32_to_f16_finite_def:
  f32_to_f16_finite mode w =
    f16_round_flags mode (f32_sign w) (f32_units w) (2 ** 125)
End

Theorem f32_to_f16_finite_correct:
  f32_is_finite w ⇒
  (I ## fp16_to_float) (f32_to_f16_finite mode w) =
    float_round_with_flags mode (f32_sign w) (float_to_real (fp32_to_float w))
Proof
  strip_tac >>
  `float_to_real (fp32_to_float w) = real_of_int (f32_signed_units w) / 2r pow 149` by
    (drule f32_value_units >>
     `float_is_finite (fp32_to_float w)` by metis_tac[f32_decode_classification] >>
     asm_simp_tac bool_ss [float_value_eq_float_to_real, TypeBase.one_one_of ``:float_value``]) >>
  simp[f32_to_f16_finite_def, f16_round_flags_correct] >>
  Cases_on `f32_sign w` >>
  simp[f32_signed_units_def, real_of_int_num, real_of_int_neg, neg_rat]
QED

val _ = List.app cv_auto_trans [f16_widen_code_def, f16_to_f32_def, f32_to_f16_finite_def];
