Theory binary16Flags
Ancestors arithmetic words real intreal pair combin cv_std binary_ieee binary_ieeeProps
          machine_ieee binary16 binary64RoundProof binaryFloatGrid x86Fp
Libs cv_transLib realLib wordsLib

Definition f16_tiny_def:
  f16_tiny m negative (n:num) (d:num) ⇔
    if m = roundTiesToEven then 4 * n < (2 ** 12 - 1) * d
    else if round_away m negative then 2 * n ≤ (2 ** 11 - 1) * d
    else n < 2 ** 10 * d
End

Definition f16_round_flags_def:
  f16_round_flags m negative (n:num) (d:num) =
    let w = f16_round_mode m negative n d;
        infinity = f16_is_inf w;
        inexact = (¬f16_is_finite w ∨
          f16_signed_units w * (&d:int) ≠ (if negative then -&n else &n));
        flags = <|
          DivideByZero := F;
          InvalidOp := F;
          Overflow := (infinity ∨ 2 ** 40 * d ≤ n);
          Precision := inexact;
          Underflow_BeforeRounding := (inexact ∧ n < 2 ** 10 * d);
          Underflow_AfterRounding := (inexact ∧ f16_tiny m negative n d)
        |>
    in (flags, w)
End

Overload wide_edge[local] =
  ``λsign upper. <|Sign := (if sign then 1w else 0w);
                   Exponent := ((if upper then 17w else 16w):(5 + 1) word);
                   Significand := ((if upper then 0w else UINT_MAXw):10 word)|>``

Triviality wide_edge_info:
  float_is_finite (wide_edge s hi) ∧
  (word_lsb (wide_edge s hi).Significand ⇔ ¬hi)
Proof
  Cases_on `s` >> Cases_on `hi` >>
  simp[float_is_finite_Exponent, word_T_def, UINT_MAX_def, dimword_def,
       word_lsb_n2w]
QED

Triviality wide_edge_real:
  float_to_real (wide_edge s hi) =
    (if s then -1 else 1) *
    (if hi then 2r pow 10 / 2r pow 24
     else (2r pow 11 - 1) / (2 * 2r pow 24))
Proof
  Cases_on `s` >> Cases_on `hi` >>
  pure_rewrite_tac[float_to_real_def] >>
  SIMP_TAC arith_ss (type_rws ``:(10,5 + 1) float`` @
   [word_T_def, UINT_MAX_def, INT_MAX_def, INT_MIN_def, dimword_def,
    w2n_n2w, n2w_11, EVAL ``dimindex (:10)``,
    EVAL ``dimindex (:5 + 1)``, dimindex_1]) >>
  CONV_TAC RealField.REAL_RAT_REDUCE_CONV
QED

Triviality wide_edge_order:
  ((f:(10,5 + 1) float).Exponent ≤₊ 16w ⇔
   abs (float_to_real f) ≤ abs (float_to_real (wide_edge F F))) ∧
  (¬(f.Exponent ≤₊ 16w) ⇔
   abs (float_to_real (wide_edge F T)) ≤ abs (float_to_real f)) ∧
  (abs (float_to_real f) = abs (float_to_real (wide_edge F F)) ⇒
   word_lsb f.Significand)
Proof
  (conj_tac >-
    (simp[GSYM REAL_NOT_LT, fp_magnitude_lt_real, fp_magnitude_lt_def] >>
     wordsLib.WORD_DECIDE_TAC)) >>
  (conj_tac >-
    (simp[GSYM REAL_NOT_LT, fp_magnitude_lt_real, fp_magnitude_lt_def] >>
     wordsLib.WORD_DECIDE_TAC)) >>
  strip_tac >>
  `¬(fp_magnitude_lt f (wide_edge F F))` by
    simp[GSYM fp_magnitude_lt_real] >>
  `¬(fp_magnitude_lt (wide_edge F F) f)` by
    simp[GSYM fp_magnitude_lt_real] >>
  `f.Significand = UINT_MAXw` suffices_by simp[word_lsb_word_T] >>
  gs[fp_magnitude_lt_def] >>
  map_every (fn q => qpat_x_assum q mp_tac)
    [`¬(if _ then _ else _)`, `¬(16w <₊ f.Exponent)`] >>
  wordsLib.WORD_DECIDE_TAC
QED

Triviality wide_limits:
  0 ≤ float_to_real (wide_edge F F) ∧
  float_to_real (wide_edge F F) < float_to_real (wide_edge F T) ∧
  float_to_real (wide_edge F T) < largest (:10 # (5 + 1))
Proof
  rewrite_tac[wide_edge_real, largest, INT_MAX_def, UINT_MAX_def, dimword_def] >>
  simp[LET_THM] >>
  CONV_TAC RealField.REAL_RAT_REDUCE_CONV
QED

Triviality wide_outside:
  0 ≤ x ∧
  ¬(if m = roundTiesToEven then x < threshold (:10 # (5 + 1))
    else x ≤ largest (:10 # (5 + 1))) ⇒
  ¬((round m (if negative then -x else x): (10,5 + 1) float).Exponent ≤₊ 16w)
Proof
  Cases_on `m` >> Cases_on `negative` >>
  simp[REAL_NOT_LT, REAL_NOT_LE] >> strip_tac >>
  `0 < threshold (:10 # (5 + 1)) ∧ 0 < largest (:10 # (5 + 1))` by simp[] >>
  `-x ≤ -threshold (:10 # (5 + 1)) ⇔ threshold (:10 # (5 + 1)) ≤ x` by REAL_ARITH_TAC >>
  `-x < -largest (:10 # (5 + 1)) ⇔ largest (:10 # (5 + 1)) < x` by REAL_ARITH_TAC >>
  fs[] >>
  simp[round_roundTiesToEven_plus_infinity, round_roundTiesToEven_minus_infinity,
       round_roundTowardZero_top, round_roundTowardZero_bottom,
       round_roundTowardPositive_plus_infinity, round_roundTowardPositive_bottom,
       round_roundTowardNegative_top, round_roundTowardNegative_minus_infinity,
       float_top_def, float_bottom_def, float_negate_def, float_plus_infinity_def,
       float_minus_infinity_def, word_T_def, UINT_MAX_def, dimword_def]
QED

Triviality wide_candidate_exists:
  0 ≤ x ∧ (if m = roundTiesToEven then x < threshold (:10 # (5 + 1))
           else x ≤ largest (:10 # (5 + 1))) ⇒
  (round_candidates m (if negative then -x else x) : (10,5 + 1) float set) ≠ {}
Proof
  strip_tac >>
  `float_to_real (float_top (:10 # (5 + 1))) = largest (:10 # (5 + 1))` by
    simp[largest_is_top] >>
  `float_to_real (float_bottom (:10 # (5 + 1))) = -largest (:10 # (5 + 1))` by
    simp[float_bottom_def, float_to_real_negate] >>
  `float_is_finite (float_top (:10 # (5 + 1))) ∧ float_is_finite (float_bottom (:10 # (5 + 1)))` by
    simp[top_properties, bottom_properties] >>
  `0 ≤ largest (:10 # (5 + 1))` by simp[] >>
  Cases_on `m` >> Cases_on `negative` >>
  gs[GSYM pred_setTheory.MEMBER_NOT_EMPTY, round_candidates_def]
  >- (qexists_tac `wide_edge F T` >> simp[wide_edge_info])
  >- (qexists_tac `wide_edge F T` >> simp[wide_edge_info])
  >- (qexists_tac `float_top (:10 # (5 + 1))` >> simp[] >> REAL_ASM_ARITH_TAC)
  >- (qexists_tac `float_top (:10 # (5 + 1))` >> simp[] >> REAL_ASM_ARITH_TAC)
  >- (qexists_tac `float_bottom (:10 # (5 + 1))` >> simp[] >> REAL_ASM_ARITH_TAC)
  >- (qexists_tac `float_bottom (:10 # (5 + 1))` >> simp[] >> REAL_ASM_ARITH_TAC) >>
  qexists_tac `float_plus_zero (:10 # (5 + 1))` >> simp[zeroes_are_finite_floats]
QED

Triviality wide_edge_sign:
  float_to_real (wide_edge s hi) =
    if s then -float_to_real (wide_edge F hi) else float_to_real (wide_edge F hi)
Proof
  Cases_on `s` >> simp[wide_edge_real]
QED

fun fold_abbrevs pats =
  map_every (fn pat => qpat_assum pat
    (fn th => PURE_REWRITE_TAC [GSYM (REWRITE_RULE[markerTheory.Abbrev_def] th)])) pats

Triviality wide_nearest_edge:
  0 ≤ x ∧
  is_closest float_is_finite (if negative then -x else x) (f:(10,5 + 1) float) ∧
  (∀b:(10,5 + 1) float. is_closest float_is_finite (if negative then -x else x) b ∧
    ¬word_lsb b.Significand ⇒ ¬word_lsb f.Significand) ⇒
  (f.Exponent ≤₊ 16w ⇔
   2 * x < float_to_real (wide_edge F F) + float_to_real (wide_edge F T))
Proof
  strip_tac >>
  qabbrev_tac `lo = float_to_real (wide_edge F F)` >>
  qabbrev_tac `hi = float_to_real (wide_edge F T)` >>
  `0 ≤ lo ∧ lo < hi` by simp[Abbr `lo`, Abbr `hi`, wide_limits] >>
  `0 ≤ hi` by REAL_ASM_ARITH_TAC >>
  qabbrev_tac `r = if negative then -x else x` >>
  qabbrev_tac `y = float_to_real f` >>
  `(f.Exponent ≤₊ 16w ⇔ abs y ≤ lo) ∧
   (¬(f.Exponent ≤₊ 16w) ⇔ hi ≤ abs y) ∧
   (abs y = lo ⇒ word_lsb f.Significand)` by
    (mp_tac (Q.INST [`f` |-> `f:(10,5 + 1) float`] wide_edge_order) >>
     fold_abbrevs [`Abbrev (lo = _)`, `Abbrev (hi = _)`, `Abbrev (y = _)`] >>
     simp[iffRL ABS_REFL]) >>
  `abs (float_to_real (wide_edge negative F) - r) = abs (lo - x) ∧
   abs (float_to_real (wide_edge negative T) - r) = abs (hi - x)` by
    (Cases_on `negative` >>
     ASM_SIMP_TAC bool_ss [wide_edge_sign, Abbr `r`] >>
     fold_abbrevs [`Abbrev (lo = _)`, `Abbrev (hi = _)`] >>
     simp[REAL_ARITH ``-a - -b = -(a - b:real)``, ABS_NEG]) >>
  `abs (y - r) ≤ abs (lo - x) ∧ abs (y - r) ≤ abs (hi - x)` by
    (qpat_x_assum `is_closest _ r f` mp_tac >>
     simp[is_closest_def, pred_setTheory.IN_APP] >> strip_tac >>
     qpat_x_assum `∀b. float_is_finite b ⇒ _` (fn th =>
       map_every mp_tac (map (fn q => Q.SPEC q th)
         [`wide_edge negative F`, `wide_edge negative T`])) >>
     fold_abbrevs [`Abbrev (y = _)`] >> simp[wide_edge_info]) >>
  Cases_on `f.Exponent ≤₊ 16w` >> gs[]
  >- (spose_not_then assume_tac >>
      `abs y = lo ∧ abs (y - r) = abs (hi - x)` by
        (map_every (fn q => qpat_x_assum q mp_tac)
           [`abs y ≤ lo`, `¬(2 * x < lo + hi)`,
            `abs (y - r) ≤ abs (hi - x)`, `lo < hi`, `0 ≤ lo`] >>
         Cases_on `negative` >> simp[Abbr `r`] >> REAL_ARITH_TAC) >>
      `is_closest float_is_finite r (wide_edge negative T)` by
        (irule closest_tie >> simp[pred_setTheory.IN_APP, wide_edge_info] >>
         qexists_tac `f` >>
         fold_abbrevs [`Abbrev (y = _)`] >>
         simp[pred_setTheory.IN_APP, wide_edge_info]) >>
      qpat_x_assum `∀b. is_closest _ r b ∧ _ ⇒ _`
        (qspec_then `wide_edge negative T` mp_tac) >>
      simp[wide_edge_info]) >>
  spose_not_then assume_tac >>
  map_every (fn q => qpat_x_assum q mp_tac)
    [`hi ≤ abs y`, `2 * x < lo + hi`, `abs (y - r) ≤ abs (lo - x)`,
     `lo < hi`, `0 ≤ lo`, `0 ≤ x`] >>
  Cases_on `negative` >> simp[Abbr `r`] >> REAL_ARITH_TAC
QED

Triviality wide_directed_edge:
  m ≠ roundTiesToEven ∧ 0 ≤ x ∧
  is_closest (round_candidates m (if negative then -x else x))
    (if negative then -x else x) (f:(10,5 + 1) float) ⇒
  (f.Exponent ≤₊ 16w ⇔
   if round_away m negative then x ≤ float_to_real (wide_edge F F)
   else x < float_to_real (wide_edge F T))
Proof
  strip_tac >>
  qabbrev_tac `lo = float_to_real (wide_edge F F)` >>
  qabbrev_tac `hi = float_to_real (wide_edge F T)` >>
  `0 ≤ lo ∧ lo < hi` by simp[Abbr `lo`, Abbr `hi`, wide_limits] >>
  `0 ≤ hi` by REAL_ASM_ARITH_TAC >>
  qabbrev_tac `y = float_to_real f` >>
  `(f.Exponent ≤₊ 16w ⇔ abs y ≤ lo) ∧
   (¬(f.Exponent ≤₊ 16w) ⇔ hi ≤ abs y)` by
    (mp_tac wide_edge_order >>
     fold_abbrevs [`Abbrev (lo = _)`, `Abbrev (hi = _)`, `Abbrev (y = _)`] >>
     simp[iffRL ABS_REFL]) >>
  qpat_x_assum `is_closest _ _ _` mp_tac >>
  simp[is_closest_def, round_candidates_def] >>
  fold_abbrevs [`Abbrev (y = _)`] >>
  strip_tac >>
  qpat_x_assum `∀b. _` (fn th =>
    map_every mp_tac (map (fn q => Q.SPEC q th)
      [`wide_edge negative F`, `wide_edge negative T`, `POS0:(10,5 + 1) float`])) >>
  once_rewrite_tac[wide_edge_sign] >>
  fold_abbrevs [`Abbrev (lo = _)`, `Abbrev (hi = _)`] >>
  simp[wide_edge_info, zeroes_are_finite_floats] >>
  Cases_on `m` >> Cases_on `negative` >>
  gs[round_away_def, float_is_finite_Exponent, word_T_def, UINT_MAX_def, dimword_def] >>
  Cases_on `f.Exponent ≤₊ 16w` >> gs[] >>
  REAL_ASM_ARITH_TAC
QED

Triviality wide_round_edge:
  0 ≤ x ⇒
  ((float_round m negative (if negative then -x else x) : (10,5 + 1) float).Exponent ≤₊ 16w ⇔
   if m = roundTiesToEven then
     2 * x < float_to_real (wide_edge F F) + float_to_real (wide_edge F T)
   else if round_away m negative then x ≤ float_to_real (wide_edge F F)
   else x < float_to_real (wide_edge F T))
Proof
  strip_tac >>
  `∀f:(10,5 + 1) float. (if float_is_zero f then
      if negative then (NEG0:(10,5 + 1) float) else POS0
      else f).Exponent = f.Exponent` by
    (rw[] >> fs[float_is_zero]) >>
  simp[float_round_def] >>
  qabbrev_tac `r = if negative then -x else x` >>
  `abs r = x` by (Cases_on `negative` >> simp[Abbr `r`, iffRL ABS_REFL]) >>
  Cases_on `if m = roundTiesToEven then x < threshold (:10 # (5 + 1))
           else x ≤ largest (:10 # (5 + 1))`
  >- (`(round_candidates m r : (10,5 + 1) float set) ≠ {}` by
        (simp[Abbr `r`] >> irule wide_candidate_exists >> simp[]) >>
      `is_closest (round_candidates m r) r (round m r : (10,5 + 1) float) ∧
       (m = roundTiesToEven ⇒ ∀b:(10,5 + 1) float.
        is_closest (round_candidates m r) r b ∧ ¬word_lsb b.Significand ⇒
        ¬word_lsb (round m r : (10,5 + 1) float).Significand)` by
        (irule round_inside_choice >> simp[]) >>
      Cases_on `m = roundTiesToEven`
      >- (`round_candidates m r = (float_is_finite:(10,5 + 1) float set)` by
            simp[round_candidates_def, pred_setTheory.EXTENSION, pred_setTheory.IN_APP] >>
          mp_tac (Q.INST [`f` |-> `round m r : (10,5 + 1) float`] wide_nearest_edge) >>
          fold_abbrevs [`Abbrev (r = _)`] >> gs[] >> metis_tac[]) >>
      mp_tac (Q.INST [`f` |-> `round m r : (10,5 + 1) float`] wide_directed_edge) >>
      fold_abbrevs [`Abbrev (r = _)`] >> gs[]) >>
  `¬((round m r : (10,5 + 1) float).Exponent ≤₊ 16w)` by
    (mp_tac wide_outside >> fold_abbrevs [`Abbrev (r = _)`] >> simp[]) >>
  simp[] >>
  `largest (:10 # (5 + 1)) < threshold (:10 # (5 + 1))` by simp[largest_lt_threshold] >>
  mp_tac wide_limits >> fold_abbrevs [`Abbrev (r = _)`] >>
  Cases_on `m = roundTiesToEven` >> gs[] >>
  Cases_on `round_away m negative` >> gs[] >>
  REAL_ASM_ARITH_TAC
QED

local
  val positive_edges =
    LIST_CONJ (map (fn hi =>
      SIMP_RULE bool_ss [REAL_MUL_LID] (Q.INST [`s` |-> `F`, `hi` |-> hi] wide_edge_real))
      [`F`, `T`])
in
Theorem f16_tiny_correct:
  0 < d ⇒
  (f16_tiny m s n d ⇔
   (float_round m s (if s then -(&n / (&d * 2r pow 24))
                     else &n / (&d * 2r pow 24)) : (10,5 + 1) float).Exponent ≤₊ 16w)
Proof
  strip_tac >>
  qabbrev_tac `p = 2r pow 24` >>
  `0 < p ∧ 0 < (&d:real)` by simp[Abbr `p`] >>
  mp_tac (Q.INST [`x` |-> `&n / (&d * p)`, `negative` |-> `s`] wide_round_edge) >>
  ASM_SIMP_TAC bool_ss [REAL_LE_DIV, REAL_POS, REAL_LT_MUL, REAL_LT_IMP_LE] >>
  SIMP_TAC bool_ss [f16_tiny_def, positive_edges] >>
  fold_abbrevs [`Abbrev (p = _)`] >>
  Cases_on `m = roundTiesToEven` >> Cases_on `round_away m s` >>
  ASM_SIMP_TAC bool_ss [scaled_midpoint, scaled_half, positive_scale_order, REAL_LT_MUL,
                       REAL_ARITH ``0r < 2``] >>
  ASM_SIMP_TAC bool_ss [GSYM REAL_NOT_LE, positive_scale_order] >>
  CONV_TAC RealField.REAL_RAT_REDUCE_CONV >>
  simp[REAL_OF_NUM_MUL, REAL_LE, REAL_LT]
QED
end

Triviality f16_exact_ratio:
  0 < d ⇒
  (float_value (fp16_to_float w) =
    Float (if s then -(&n / (&d * 2r pow 24)) else &n / (&d * 2r pow 24)) ⇔
   f16_is_finite w ∧ f16_signed_units w * &d = if s then -&n else &n)
Proof
  strip_tac >>
  Cases_on `f16_is_finite w` >>
  ASM_SIMP_TAC bool_ss [f16_value_units, TypeBase.one_one_of ``:float_value``]
  >- (qabbrev_tac `p = 2r pow 24` >>
      `0 < p ∧ 0 < (&d:real)` by simp[Abbr `p`] >>
      Cases_on `s` >>
      ASM_SIMP_TAC bool_ss [neg_rat, scale_eq] >>
      REWRITE_TAC[GSYM real_of_int_num, GSYM real_of_int_mul,
                  GSYM real_of_int_neg, real_of_int_11]) >>
  metis_tac[f16_decode_classification, float_is_finite_thm]
QED

Theorem f16_round_flags_correct:
  0 < d ⇒
  (I ## fp16_to_float) (f16_round_flags m s n d) =
    float_round_with_flags m s
      (if s then -(&n / (&d * 2r pow 24)) else &n / (&d * 2r pow 24))
Proof
  strip_tac >>
  qabbrev_tac `x = &n / (&d * 2r pow 24)` >>
  `0 ≤ x` by simp[Abbr `x`, REAL_LE_DIV] >>
  qabbrev_tac `r = if s then -x else x` >>
  `abs r = x` by (Cases_on `s` >> simp[Abbr `r`, iffRL ABS_REFL]) >>
  `fp16_to_float (f16_round_mode m s n d) = float_round m s r` by
    (mp_tac f16_round_mode_correct >>
     fold_abbrevs [`Abbrev (x = _)`, `Abbrev (r = _)`] >> simp[]) >>
  `float_value (fp16_to_float (f16_round_mode m s n d)) = Float r ⇔
    f16_is_finite (f16_round_mode m s n d) ∧
    f16_signed_units (f16_round_mode m s n d) * &d = if s then -&n else &n` by
    (mp_tac (Q.INST [`w` |-> `f16_round_mode m s n d`] f16_exact_ratio) >>
     fold_abbrevs [`Abbrev (x = _)`, `Abbrev (r = _)`] >> simp[]) >>
  `(float_round m s r : (10,5 + 1) float).Exponent ≤₊ 16w ⇔
    f16_tiny m s n d` by
    (mp_tac f16_tiny_correct >>
     fold_abbrevs [`Abbrev (x = _)`, `Abbrev (r = _)`] >> simp[]) >>
  `(2r pow (INT_MIN (:5)) = &(2 ** 40) / 2r pow 24) ∧
   (2r / 2r pow (INT_MAX (:5)) = &(2 ** 10) / 2r pow 24)` by
    (SIMP_TAC arith_ss [INT_MIN_def, INT_MAX_def, dimword_def, EVAL ``dimindex(:5)``] >>
     CONV_TAC RealField.REAL_RAT_REDUCE_CONV) >>
  `(2r pow (INT_MIN (:5)) ≤ x ⇔ 2 ** 40 * d ≤ n) ∧
   (x < 2r / 2r pow (INT_MAX (:5)) ⇔ n < 2 ** 10 * d)` by
    (qabbrev_tac `p = 2r pow 24` >>
     `0 < p ∧ 0 < (&d:real)` by simp[Abbr `p`] >>
     ASM_SIMP_TAC bool_ss [Abbr `x`, GSYM REAL_NOT_LE, positive_scale_order,
                           REAL_OF_NUM_MUL, REAL_LE] >> decide_tac) >>
  `(n2w (INT_MIN (:5)) : (5 + 1) word) = 16w` by EVAL_TAC >>
  `float_is_infinite (float_round m s r : (10,5) float) = f16_is_inf (f16_round_mode m s n d)` by
    metis_tac[f16_decode_classification] >>
  `(float_value (float_round m s r : (10,5) float) ≠ Float r) ⇔
   (¬f16_is_finite (f16_round_mode m s n d) ∨
    f16_signed_units (f16_round_mode m s n d) * &d ≠ (if s then -&n else &n))` by
    metis_tac[] >>
  qpat_x_assum `2r pow _ = _` kall_tac >>
  qpat_x_assum `2r / _ = _` kall_tac >>
  ASM_SIMP_TAC bool_ss (type_rws ``:flags`` @
    [f16_round_flags_def, float_round_with_flags_def, LET_THM,
     pairTheory.PAIR_MAP, pairTheory.FST, pairTheory.SND,
     combinTheory.I_THM, combinTheory.K_o_THM, clear_flags_def])
QED

val _ = List.app cv_auto_trans [f16_tiny_def, f16_round_flags_def];
