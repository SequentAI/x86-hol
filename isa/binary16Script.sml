Theory binary16
Ancestors arithmetic real integer words machine_ieee binary_ieee binary_ieeeProps cv_std binary64RoundProof binaryFloatGrid
Libs cv_transLib wordsLib realLib

Definition f16_sign_def:
  f16_sign (w:word16) = (2 ** 15 ≤ w2n w)
End

Definition f16_code_def:
  f16_code (w:word16) = w2n w MOD 2 ** 15
End

Definition f16_exp_def:
  f16_exp w = f16_code w DIV 2 ** 10
End

Definition f16_frac_def:
  f16_frac w = f16_code w MOD 2 ** 10
End

Definition f16_nan_def:
  f16_nan = (0x7e00w:word16)
End

Definition f16_inf_def:
  f16_inf = (0x7c00w:word16)
End

Definition f16_is_nan_def:
  f16_is_nan w ⇔ f16_exp w = 31 ∧ f16_frac w ≠ 0
End

Definition f16_is_inf_def:
  f16_is_inf w ⇔ f16_code w = 0x7c00
End

Definition f16_is_zero_def:
  f16_is_zero w ⇔ f16_code w = 0
End

Definition f16_is_finite_def:
  f16_is_finite w ⇔ f16_exp w < 31
End

Definition f16_with_sign_def:
  f16_with_sign negative (w:word16) =
    n2w (f16_code w + if negative then 2 ** 15 else 0) : word16
End

(* Ordered positive finite encodings have strictly increasing magnitudes. *)
Definition f16_magnitude_grid_def:
  f16_magnitude = float_grid_magnitude 10
End

Theorem f16_magnitude_def:
  f16_magnitude code =
    if code DIV 2 ** 10 = 0 then code
    else (2 ** 10 + code MOD 2 ** 10) * 2 ** (code DIV 2 ** 10 - 1)
Proof
  simp[f16_magnitude_grid_def, float_grid_magnitude_def]
QED

Definition f16_units_def:
  f16_units w = f16_magnitude (f16_code w)
End

Definition f16_signed_units_def:
  f16_signed_units w =
    if f16_sign w then -(&f16_units w) else (&f16_units w : int)
End

(* The upper endpoint is the infinity encoding, used only as a sentinel. *)
Definition f16_bracket_grid_def:
  f16_bracket = float_grid_bracket 10
End

Theorem f16_bracket_def:
  f16_bracket 0 numerator denominator lo hi = lo ∧
  f16_bracket (SUC steps) numerator denominator lo hi =
    if hi ≤ lo + 1 then lo else
    if f16_magnitude ((lo + hi) DIV 2) * denominator ≤ numerator then
      f16_bracket steps numerator denominator ((lo + hi) DIV 2) hi
    else f16_bracket steps numerator denominator lo ((lo + hi) DIV 2)
Proof
  simp[f16_bracket_grid_def, f16_magnitude_grid_def, float_grid_bracket_def]
QED

Definition f16_round_magnitude_def:
  f16_round_magnitude numerator denominator =
    if denominator = 0 then f16_nan
    else if (2 ** 12 - 1) * 2 ** 28 * denominator ≤ numerator then f16_inf
    else
      let lo = f16_bracket 15 numerator denominator 0 0x7c00 in
      let hi = lo + 1 in
      if hi = 0x7c00 then n2w lo else
      let down = numerator - f16_magnitude lo * denominator in
      let up = f16_magnitude hi * denominator - numerator in
      n2w (if down < up ∨ (down = up ∧ EVEN lo) then lo else hi) : word16
End

Definition f16_round_def:
  f16_round negative numerator denominator =
    let result = f16_round_magnitude numerator denominator in
    if f16_is_nan result then f16_nan else f16_with_sign negative result
End

Theorem f16_bracket_correct:
  !steps n d lo hi.
    lo < hi /\ hi - lo <= 2 ** steps /\
    f16_magnitude lo * d <= n /\ n < f16_magnitude hi * d ==>
    lo <= f16_bracket steps n d lo hi /\
    f16_bracket steps n d lo hi < hi /\
    f16_magnitude (f16_bracket steps n d lo hi) * d <= n /\
    n < f16_magnitude (f16_bracket steps n d lo hi + 1) * d
Proof
  PURE_REWRITE_TAC[f16_magnitude_grid_def, f16_bracket_grid_def] >>
  ACCEPT_TAC (Q.SPEC `10` float_grid_bracket_correct)
QED

(* Squared magnitudes obey the same halving invariant as rational search. *)
Theorem f16_magnitude_strict_mono:
  a < b /\ b <= 0x7c00 ==>
  f16_magnitude a < f16_magnitude b
Proof
  simp[f16_magnitude_grid_def, float_grid_magnitude_strict_mono]
QED

Theorem f16_magnitude_endpoints:
  f16_magnitude 0 = 0 /\
  f16_magnitude 0x7c00 = 2 ** 40 /\
  f16_magnitude (0x7c00 - 1) =
    (2 ** 11 - 1) * 2 ** 29 /\
  (2 ** 12 - 1) * 2 ** 28 < f16_magnitude 0x7c00
Proof
  EVAL_TAC
QED

Theorem f16_threshold_units:
  threshold (:10 # 5) = &((2 ** 12 - 1) * 2 ** 28) / 2r pow 24
Proof
  simp[binary_ieeeTheory.threshold, UINT_MAX_def, INT_MAX_def, dimword_def] >>
  CONV_TAC RealField.REAL_RAT_REDUCE_CONV
QED

Theorem f16_round_magnitude_certificate[local]:
  0 < d /\ n < (2 ** 12 - 1) * 2 ** 28 * d /\
  (!a b. a < b /\ b <= 0x7c00 ==>
         f16_magnitude a < f16_magnitude b) /\
  lo = f16_bracket 15 n d 0 0x7c00 /\
  lo < 0x7c00 /\ f16_magnitude lo * d <= n /\
  n < f16_magnitude (lo + 1) * d ==>
  ?k. f16_round_magnitude n d = (n2w k:word16) /\
      k < 0x7c00 /\
      (!j. j < 0x7c00 ==>
           abs (&(f16_magnitude k * d) - (&n:real)) <=
           abs (&(f16_magnitude j * d) - &n)) /\
      (!j. j < 0x7c00 /\
           abs (&(f16_magnitude j * d) - (&n:real)) <=
           abs (&(f16_magnitude k * d) - &n) /\
           (EVEN k ==> EVEN j) ==> j = k)
Proof
  strip_tac >>
  qpat_x_assum `lo = f16_bracket _ _ _ _ _` (assume_tac o SYM) >>
  `~((2 ** 12 - 1) * 2 ** 28 * d <= n)` by decide_tac >>
  qabbrev_tac `k =
    if lo + 1 = 0x7c00 then lo
    else if n - f16_magnitude lo * d < f16_magnitude (lo + 1) * d - n \/
      (n - f16_magnitude lo * d = f16_magnitude (lo + 1) * d - n /\ EVEN lo)
    then lo else lo + 1` >>
  qexists_tac `k` >> conj_tac
  >- (Cases_on `lo + 1 = 0x7c00` >>
      simp[f16_round_magnitude_def, Abbr `k`]) >>
  `k < 0x7c00` by
    (rw[Abbr `k`] >> decide_tac) >>
  conj_tac >- simp[] >>
  ho_match_mp_tac round_nearest_grid_point >>
  conj_tac >- (simp[LT_MULT_RCANCEL] >> metis_tac[]) >>
  qpat_x_assum `n < (2 ** 12 - 1) * 2 ** 28 * d` kall_tac >>
  qpat_x_assum `~((2 ** 12 - 1) * 2 ** 28 * d <= n)` kall_tac >>
  qpat_x_assum `f16_bracket _ _ _ _ _ = lo` kall_tac >>
  `abs (&(f16_magnitude lo * d) - (&n:real)) =
       &(n - f16_magnitude lo * d)` by simp[REAL_SUB] >>
  `abs (&(f16_magnitude (lo + 1) * d) - (&n:real)) =
       &(f16_magnitude (lo + 1) * d - n)` by simp[REAL_SUB] >>
  rw[Abbr `k`] >> gvs[EVEN_ADD]
QED

Theorem f16_decode_fields:
  c <= 0x7c00 ==>
  (fp16_to_float (f16_with_sign s (n2w c))).Sign =
    (if s then 1w else 0w) /\
  (fp16_to_float (f16_with_sign s (n2w c))).Exponent =
    n2w (c DIV 2 ** 10) /\
  (fp16_to_float (f16_with_sign s (n2w c))).Significand =
    n2w (c MOD 2 ** 10)
Proof
  strip_tac >>
  `c < 32768` by simp[] >>
  Cases_on `s` >>
  simp[f16_with_sign_def, f16_code_def, fp16_to_float_def,
       word_extract_n2w, bitTheory.BITS_THM2, dimword_def,
       arithmeticTheory.ADD_DIV_RWT, arithmeticTheory.LESS_DIV_EQ_ZERO]
QED

Theorem f16_decode_even:
  c <= 0x7c00 ==>
  (~word_lsb (fp16_to_float (f16_with_sign s (n2w c))).Significand <=> EVEN c)
Proof
  strip_tac >> drule (cj 3 f16_decode_fields) >> strip_tac >>
  simp[word_lsb_n2w, arithmeticTheory.ODD_EVEN,
       arithmeticTheory.EVEN_MOD2] >>
  qspecl_then [`512`, `2`] mp_tac arithmeticTheory.MOD_MULT_MOD >>
  simp[]
QED

Theorem f16_decode_specials:
  fp16_to_float (f16_with_sign s (n2w 0)) =
    (if s then float_minus_zero (:10#5) else float_plus_zero (:10#5)) /\
  fp16_to_float (f16_with_sign s (n2w 0x7c00)) =
    (if s then float_minus_infinity (:10#5) else float_plus_infinity (:10#5))
Proof
  Cases_on `s` >>
  simp[binary_ieeeTheory.float_component_equality, f16_decode_fields,
       binary_ieeeTheory.float_minus_zero_def, binary_ieeeTheory.float_plus_zero_def,
       binary_ieeeTheory.float_minus_infinity_def, binary_ieeeTheory.float_plus_infinity_def] >>
  EVAL_TAC
QED

Theorem f16_signed_code_not_nan:
  c <= 0x7c00 ==>
  ~f16_is_nan (f16_with_sign s (n2w c))
Proof
  strip_tac >> Cases_on `s` >>
  simp[f16_is_nan_def, f16_exp_def, f16_frac_def,
       f16_code_def, f16_with_sign_def, dimword_def] >>
  strip_tac >>
  `c = c DIV 1024 * 1024 + c MOD 1024`
    by simp[arithmeticTheory.DIVISION] >>
  `c = 31744` by decide_tac >> simp[]
QED

Theorem f16_finite_code_cases:
  float_is_finite (a:(10,5)float) ==>
  ?s c. c < 0x7c00 /\
    a = fp16_to_float (f16_with_sign s (n2w c))
Proof
  strip_tac >>
  `w2n a.Exponent < 32` by
    (qspec_then `a.Exponent` mp_tac w2n_lt >> simp[dimword_def]) >>
  `w2n a.Significand < 1024` by
    (qspec_then `a.Significand` mp_tac w2n_lt >> simp[dimword_def]) >>
  `w2n a.Sign < 2` by
    (qspec_then `a.Sign` mp_tac w2n_lt >> simp[dimword_def]) >>
  `w2n a.Exponent <> 31` by
    (strip_tac >>
     `a.Exponent = 31w` by metis_tac[n2w_w2n] >>
     gvs[binary_ieeeTheory.float_is_finite_Exponent,
         wordsTheory.word_T_def, dimword_def]) >>
  qexistsl [`a.Sign <> 0w`, `w2n a.Exponent * 2 ** 10 + w2n a.Significand`] >>
  conj_asm1_tac >- simp[] >>
  simp[binary_ieeeTheory.float_component_equality, f16_decode_fields,
       arithmeticTheory.LESS_DIV_EQ_ZERO] >>
  Cases_on `a.Sign = 0w` >> simp[] >>
  `w2n a.Sign = 1` by wordsLib.WORD_DECIDE_TAC >>
  metis_tac[n2w_w2n]
QED

Theorem f16_decode_finite_value:
  c < 0x7c00 ==>
  float_is_finite (fp16_to_float (f16_with_sign s (n2w c))) /\
  float_to_real (fp16_to_float (f16_with_sign s (n2w c))) =
    (if s then -(&(f16_magnitude c) / 2r pow 24)
     else &(f16_magnitude c) / 2r pow 24)
Proof
  strip_tac >>
  `c <= 0x7c00` by simp[] >>
  `c DIV 1024 < 31` by simp[arithmeticTheory.DIV_LT_X] >>
  `c MOD 1024 < 1024` by simp[] >>
  conj_tac
  >- (simp[binary_ieeeTheory.float_is_finite_Exponent, f16_decode_fields,
           wordsTheory.word_T_def, dimword_def] >> wordsLib.WORD_DECIDE_TAC) >>
  Cases_on `c DIV 1024 = 0`
  >- (`c < 1024` by fs[arithmeticTheory.DIV_EQ_0] >>
      Cases_on `s`
      >- (simp[binary_ieeeTheory.float_to_real_def] >> simp[f16_decode_fields] >>
          simp[wordsTheory.INT_MAX_def, f16_magnitude_def, dimword_def])
      >> (simp[binary_ieeeTheory.float_to_real_def] >> simp[f16_decode_fields] >>
          simp[wordsTheory.INT_MAX_def, f16_magnitude_def, dimword_def])) >>
  `c DIV 1024 = SUC (c DIV 1024 - 1)` by decide_tac >>
  `2r pow (c DIV 1024) = 2 * 2r pow (c DIV 1024 - 1)`
    by metis_tac[realTheory.pow] >>
  qpat_x_assum `_ = SUC _` kall_tac >>
  Cases_on `s` >>
  pure_rewrite_tac[binary_ieeeTheory.float_to_real_def] >>
  asm_simp_tac bool_ss [f16_decode_fields] >>
  pure_rewrite_tac[wordsTheory.INT_MAX_def, f16_magnitude_def] >>
  asm_simp_tac arith_ss [dimword_def, EVAL ``dimindex (:5)``,
                        EVAL ``dimindex (:10)``] >>
  asm_simp_tac arith_ss [wordsTheory.INT_MIN_def, dimword_def,
    EVAL ``dimindex (:5)``, EVAL ``dimindex (:10)``, EVAL ``dimindex (:unit)``,
    wordsTheory.n2w_11, wordsTheory.w2n_n2w, arithmeticTheory.LESS_MOD,
    LET_THM, realTheory.pow, realTheory.POW_1] >>
  rewrite_tac[realTheory.REAL_OF_NUM_MUL, realTheory.REAL_OF_NUM_ADD] >>
  pure_rewrite_tac[GSYM realTheory.REAL_OF_NUM_MUL,
                   GSYM realTheory.REAL_OF_NUM_ADD,
                   GSYM realTheory.REAL_OF_NUM_POW] >>
  realLib.REAL_ARITH_TAC
QED

Theorem f16_signed_code_round_certificate[local]:
  0 < d /\
  n < ((2 ** 12 - 1) * 2 ** 28) * d /\
  k < 0x7c00 /\
  (!j. j < 0x7c00 ==>
    abs (&(f16_magnitude k * d) - (&n:real)) <=
    abs (&(f16_magnitude j * d) - &n)) /\
  (!j. j < 0x7c00 /\
    abs (&(f16_magnitude j * d) - (&n:real)) <=
    abs (&(f16_magnitude k * d) - &n) /\
    (EVEN k ==> EVEN j) ==> j = k) ==>
  fp16_to_float (f16_with_sign negative (n2w k)) =
  float_round roundTiesToEven negative
    (if negative then -(&n / (&d * 2r pow 24))
     else &n / (&d * 2r pow 24))
Proof
  strip_tac >>
  qpat_x_assum `!j. _ ==> j = k` (mk_asm "unique") >>
  qpat_x_assum `!j. _ ==> abs _ <= abs _` (mk_asm "minimal") >>
  qpat_x_assum `n < _` (mk_asm "threshold") >>
  qabbrev_tac `p = 2r pow 24` >>
  `0 < p /\ 0 < (&d:real) /\ 0 < &d * p` by
    (simp[Abbr `p`, realTheory.REAL_LT_MUL]) >>
  qabbrev_tac `x = &n / (&d * p)` >>
  qabbrev_tac `v = \c. &(f16_magnitude c) / p` >>
  `0 <= x /\ (!c. 0 <= v c)` by
    (simp[Abbr `x`, Abbr `v`, realTheory.REAL_LE_DIV,
          realTheory.REAL_LT_IMP_LE]) >>
  `!j. abs (v j - x) = abs (&(f16_magnitude j * d) - &n) / (&d * p)` by
    (gen_tac >> ASM_SIMP_TAC bool_ss
       [Abbr `v`, Abbr `x`, realTheory.REAL_OF_NUM_MUL,
        round_distance_scale]) >>
  `!j. j < 0x7c00 ==> abs (v k - x) <= abs (v j - x)` by
    (rpt strip_tac >> asm "minimal" assume_tac >>
     ASM_SIMP_TAC bool_ss [realTheory.REAL_LE_RDIV_CANCEL]) >>
  `!j. j < 0x7c00 /\ abs (v j - x) <= abs (v k - x) /\
       (EVEN k ==> EVEN j) ==> j = k` by
    (rpt strip_tac >> asm "unique" irule >>
     ASM_SIMP_TAC bool_ss [realTheory.REAL_LE_RDIV_CANCEL] >>
     metis_tac[realTheory.REAL_LE_RDIV_CANCEL]) >>
  qpat_x_assum `!j. _ ==> j = k` (mk_asm "scaled_unique") >>
  qpat_x_assum `!j. abs (v j - x) = _` (mk_asm "scale") >>
  `v 0 = 0` by simp[NoAsms, Abbr `v`, f16_magnitude_endpoints] >>
  `abs (v k - x) <= x` by
    (qpat_x_assum `!j. j < _ ==> abs (v k - x) <= _`
       (qspec_then `0` mp_tac) >>
     simp[] >> qpat_x_assum `0 <= x` mp_tac >> realLib.REAL_ARITH_TAC) >>
  `!s c. c < 0x7c00 ==>
     float_is_finite (fp16_to_float (f16_with_sign s (n2w c))) /\
     float_to_real (fp16_to_float (f16_with_sign s (n2w c))) =
       (if s then -(v c) else v c)` by
    (simp[Abbr `v`, Abbr `p`, f16_decode_finite_value]) >>
  sym_tac >> irule float_round_nearest_even_certificate >>
  conj_tac >- suspend "unique" >>
  conj_tac >- suspend "zero" >>
  conj_tac >- suspend "threshold" >>
  simp[binary_ieeeTheory.is_closest_def, pred_setTheory.IN_APP] >>
  qx_gen_tac `a` >> strip_tac >>
  drule f16_finite_code_cases >> strip_tac >> gvs[] >>
  rename1 `c < 0x7c00` >>
  `abs (v k - x) <= abs (v c - x)` by metis_tac[] >>
  `0 <= v c` by simp[] >>
  Cases_on `negative` >> Cases_on `s` >> simp[] >>
  map_every (fn q => qpat_x_assum q mp_tac)
    [`abs (v k - x) <= abs (v c - x)`, `abs (v k - x) <= x`,
     `0 <= x`, `0 <= v c`] >> realLib.REAL_ARITH_TAC
QED

Resume f16_signed_code_round_certificate[unique]:
  gen_tac >> strip_tac >>
  qpat_x_assum `is_closest _ _ _` mp_tac >>
  pure_rewrite_tac[binary_ieeeTheory.is_closest_def, pred_setTheory.IN_APP] >>
  strip_tac >> drule f16_finite_code_cases >> strip_tac >> gvs[] >>
  rename1 `c < 0x7c00` >>
  `k <= 0x7c00 /\ c <= 0x7c00` by simp[] >>
  `EVEN k ==> EVEN c` by metis_tac[f16_decode_even] >>
  `abs ((if s then -(v c) else v c) - (if negative then -x else x)) <=
   abs ((if negative then -(v k) else v k) - (if negative then -x else x))` by
    (qpat_x_assum `!b. float_is_finite b ==> _`
       (qspec_then `fp16_to_float (f16_with_sign negative (n2w k))` mp_tac) >>
     simp[]) >>
  `0 <= v c` by simp[] >>
  `abs (v c - x) <= abs (v k - x)` by
    (Cases_on `negative` >> Cases_on `s` >> simp[] >>
     map_every (fn q => qpat_x_assum q mp_tac)
       [`abs _ <= abs _`, `abs (v k - x) <= x`, `0 <= x`, `0 <= v c`] >>
     realLib.REAL_ARITH_TAC) >>
  `c = k` by (asm "scaled_unique" irule >> simp[]) >>
  gvs[] >> Cases_on `negative` >> Cases_on `s` >> simp[] >>
  map_every (fn q => qpat_x_assum q mp_tac)
    [`abs _ <= abs _`, `abs (v k - x) <= x`, `0 <= x`] >>
  realLib.REAL_ARITH_TAC
QED
Resume f16_signed_code_round_certificate[zero]:
  strip_tac >>
  `v k = 0` by
    (Cases_on `negative` >>
     gvs[binary_ieeeTheory.float_is_zero_to_real]) >>
  `f16_magnitude k = 0` by
    (qpat_x_assum `v k = 0` mp_tac >>
     simp[Abbr `v`, realTheory.REAL_DIV_ZERO] >>
     metis_tac[realTheory.REAL_LT_IMP_NE]) >>
  `k = 0` by
    (Cases_on `k = 0` >- simp[] >>
     `0 < k /\ k <= 0x7c00` by simp[] >>
     drule_all f16_magnitude_strict_mono >> simp[f16_magnitude_endpoints]) >>
  simp[f16_decode_specials]
QED
Resume f16_signed_code_round_certificate[threshold]:
  `abs (if negative then -x else x) = x` by
    (Cases_on `negative` >> simp[realTheory.ABS_NEG] >>
     metis_tac[realTheory.ABS_REFL]) >>
  `threshold (:10 # 5) = &((2 ** 12 - 1) * 2 ** 28) / p` by
    simp[Abbr `p`, f16_threshold_units] >>
  `x * p = &n / &d` by
    (ASM_SIMP_TAC bool_ss [Abbr `x`] >>
     map_every (fn q => qpat_x_assum q mp_tac) [`0 < p`, `0 < (&d:real)`] >>
     RealField.REAL_FIELD_TAC) >>
  asm "threshold" mp_tac >>
  ASM_SIMP_TAC bool_ss
    [realTheory.REAL_LT_RDIV_EQ, realTheory.REAL_LT_LDIV_EQ,
     GSYM realTheory.REAL_OF_NUM_MUL, realTheory.REAL_LT] >>
  pure_rewrite_tac[GSYM realTheory.REAL_OF_NUM_MUL, realTheory.REAL_LT] >>
  simp[NoAsms]
QED
Finalise f16_signed_code_round_certificate

Theorem f16_round_overflow_correct:
  0 < d /\ (2 ** 12 - 1) * 2 ** 28 * d <= n ==>
  fp16_to_float (f16_round negative n d) =
    float_round roundTiesToEven negative
      (if negative then -(&n / (&d * 2r pow 24))
       else &n / (&d * 2r pow 24))
Proof
  strip_tac >>
  qmatch_goalsub_abbrev_tac `if negative then -x else x` >>
  `0r < &d` by simp[] >>
  `0r < 2r pow 24` by simp[] >>
  `threshold (:10#5) <= x` by
    (simp[Abbr `x`, realTheory.REAL_LE_RDIV_EQ, f16_threshold_units,
          realTheory.REAL_DIV_RMUL, realTheory.REAL_MUL_ASSOC,
          realTheory.REAL_OF_NUM_MUL] >>
     gvs[]) >>
  `~(x <= -threshold (:10#5))` by
    (`0r < threshold (:10#5)` by simp[] >>
     RealField.REAL_ASM_ARITH_TAC) >>
  `~f16_is_nan f16_inf` by EVAL_TAC >>
  simp[f16_round_def, f16_round_magnitude_def] >>
  rewrite_tac[f16_inf_def, cj 2 f16_decode_specials] >>
  Cases_on `negative` >>
  simp[binary_ieeeTheory.float_round_def, binary_ieeeTheory.round_def,
       realTheory.real_ge]
QED

(* The numerator is in units of the minimum subnormal, 2^-24. *)
Theorem f16_round_correct:
  0 < denominator ⇒
  fp16_to_float (f16_round negative numerator denominator) =
    float_round roundTiesToEven negative
      (if negative then -(&numerator / (&denominator * 2r pow 24))
       else &numerator / (&denominator * 2r pow 24))
Proof
  strip_tac >>
  Cases_on `(2 ** 12 - 1) * 2 ** 28 * denominator <= numerator`
  >- (irule f16_round_overflow_correct >> simp[]) >>
  `numerator < (2 ** 12 - 1) * 2 ** 28 * denominator` by decide_tac >>
  `numerator < f16_magnitude 0x7c00 * denominator` by
    (irule LESS_TRANS >>
     qexists_tac `(2 ** 12 - 1) * 2 ** 28 * denominator` >>
     simp[f16_magnitude_endpoints, LT_MULT_RCANCEL]) >>
  qspec_then `15` mp_tac f16_bracket_correct >>
  disch_then (qspecl_then
    [`numerator`, `denominator`, `0`, `0x7c00`] mp_tac) >>
  (impl_tac >- simp[f16_magnitude_endpoints]) >>
  pure_rewrite_tac[LET_THM] >> BETA_TAC >> strip_tac >>
  `?k. f16_round_magnitude numerator denominator = (n2w k:word16) /\
       k < 0x7c00 /\
       (!j. j < 0x7c00 ==>
         abs (&(f16_magnitude k * denominator) - (&numerator:real)) <=
         abs (&(f16_magnitude j * denominator) - &numerator)) /\
       (!j. j < 0x7c00 /\
         abs (&(f16_magnitude j * denominator) - (&numerator:real)) <=
         abs (&(f16_magnitude k * denominator) - &numerator) /\
         (EVEN k ==> EVEN j) ==> j = k)` by
    (irule f16_round_magnitude_certificate >>
     simp[f16_magnitude_strict_mono]) >>
  `f16_with_sign F (n2w k) = (n2w k:word16)` by
    (qpat_x_assum `k < _` mp_tac >>
     simp[NoAsms, f16_with_sign_def, f16_code_def, dimword_def]) >>
  `~f16_is_nan (n2w k)` by
    metis_tac[f16_signed_code_not_nan, LESS_IMP_LESS_OR_EQ] >>
  asm_rewrite_tac[f16_round_def, LET_THM] >>
  metis_tac[f16_signed_code_round_certificate]
QED

Theorem f16_word_fields[local]:
  !w:word16.
    (fp16_to_float w).Exponent = n2w (f16_exp w) /\
    (fp16_to_float w).Significand = n2w (f16_frac w)
Proof
  gen_tac >> qspec_then `w` strip_assume_tac ranged_word_nchotomy >>
  gvs[dimword_def] >>
  simp[fp16_to_float_def, word_extract_n2w, bitTheory.BITS_THM2,
       f16_exp_def, f16_frac_def, f16_code_def, dimword_def] >>
  qspecl_then [`32`, `1024`] mp_tac MOD_MULT_MOD >> simp[]
QED

Theorem f16_decode_sign:
  !w. (fp16_to_float w).Sign = if f16_sign w then 1w else 0w
Proof
  gen_tac >> qspec_then `w` strip_assume_tac ranged_word_nchotomy >>
  gvs[dimword_def] >>
  simp[fp16_to_float_def, word_extract_n2w, bitTheory.BITS_THM2,
       f16_sign_def, dimword_def] >>
  Cases_on `32768 <= n`
  >- (`n DIV 32768 = 1` by simp[DIV_EQ_X] >> simp[])
  >> simp[LESS_DIV_EQ_ZERO]
QED

Theorem f16_decode_classification:
  !w. (f16_is_nan w <=> float_is_nan (fp16_to_float w)) /\
      (f16_is_inf w <=> float_is_infinite (fp16_to_float w)) /\
      (f16_is_zero w <=> float_is_zero (fp16_to_float w)) /\
      (f16_is_finite w <=> float_is_finite (fp16_to_float w))
Proof
  gen_tac >>
  `f16_exp w < 32` by
    simp[f16_exp_def, f16_code_def, DIV_LT_X] >>
  `f16_frac w < 1024` by
    simp[f16_frac_def] >>
  `f16_code w = f16_exp w * 1024 + f16_frac w` by
    (simp[f16_exp_def, f16_frac_def] >> intLib.COOPER_TAC) >>
  simp[f16_is_nan_def, f16_is_inf_def, f16_is_zero_def, f16_is_finite_def,
       binary_ieeeTheory.float_is_nan_def,
       binary_ieeeTheory.float_is_infinite_def,
       binary_ieeeTheory.float_value_def,
       binary_ieeeTheory.float_is_zero,
       binary_ieeeTheory.float_is_finite_Exponent,
       f16_word_fields, wordsTheory.word_T_def, dimword_def, n2w_11] >>
  Cases_on `f16_exp w = 31` >> Cases_on `f16_frac w = 0` >> simp[]
QED

Theorem f16_value_units:
  !w. f16_is_finite w ==>
    float_value (fp16_to_float w) =
      Float (real_of_int (f16_signed_units w) / 2r pow 24)
Proof
  rpt strip_tac >>
  `float_is_finite (fp16_to_float w)` by
    metis_tac[f16_decode_classification] >>
  drule f16_finite_code_cases >> strip_tac >>
  `w = f16_with_sign s (n2w c)` by metis_tac[fp16_to_float_11] >>
  gvs[] >>
  simp[binary_ieeePropsTheory.float_value_eq_float_to_real,
       f16_decode_finite_value] >>
  `c < 32768` by simp[] >>
  Cases_on `s` >>
  simp[f16_signed_units_def, f16_units_def, f16_with_sign_def,
       f16_sign_def, f16_code_def, dimword_def, realTheory.neg_rat]
QED

Definition f16_round_directed_def:
  f16_round_directed m negative n d =
    if f16_magnitude 0x7bff * d < n then
      if round_away m negative then 0x7c00 else 0x7bff
    else
      let lo = f16_bracket 15 n d 0 0x7c00 in
      if round_away m negative ∧ f16_magnitude lo * d < n then lo + 1
      else lo
End

Definition f16_round_mode_def:
  f16_round_mode m negative n d =
    if m = roundTiesToEven then f16_round negative n d
    else f16_with_sign negative (n2w (f16_round_directed m negative n d))
End

Theorem f16_largest_units:
  largest (:10 # 5) = &(f16_magnitude 0x7bff) / 2r pow 24
Proof
  simp[largest, f16_magnitude_def, UINT_MAX_def, INT_MAX_def, dimword_def] >>
  CONV_TAC RealField.REAL_RAT_REDUCE_CONV
QED

Triviality f16_decode_largest:
  fp16_to_float (f16_with_sign s (n2w 0x7bff)) =
    if s then float_bottom (:10 # 5) else float_top (:10 # 5)
Proof
  Cases_on `s` >>
  simp[float_component_equality, f16_decode_fields, float_bottom_def,
       float_top_def, float_negate_def, word_T_def, UINT_MAX_def, dimword_def]
QED

Triviality f16_round_directed_overflow:
  m ≠ roundTiesToEven ∧
  largest (:10 # 5) < x ∧
  f16_magnitude 0x7bff * d < n ⇒
  fp16_to_float (f16_with_sign s (n2w (f16_round_directed m s n d))) =
    float_round m s (if s then -x else x)
Proof
  strip_tac >>
  `0 < largest (:10 # 5)` by simp[] >>
  `¬(x < -largest (:10 # 5)) ∧ ¬(largest (:10 # 5) < -x) ∧
   -x < -largest (:10 # 5)` by REAL_ASM_ARITH_TAC >>
  Cases_on `m` >> Cases_on `s` >>
  gvs[f16_round_directed_def, round_away_def, f16_decode_largest,
      f16_decode_specials, round_def, float_round_def, real_gt,
      float_is_zero, float_top_def, float_bottom_def, float_negate_def,
      float_plus_infinity_def, float_minus_infinity_def, word_T_def,
      UINT_MAX_def, dimword_def]
QED

Triviality f16_round_directed_grid:
  0 < d ∧ n ≤ f16_magnitude 0x7bff * d ∧
  lo = f16_bracket 15 n d 0 0x7c00 ∧
  lo < 0x7c00 ∧ f16_magnitude lo * d ≤ n ∧
  n < f16_magnitude (lo + 1) * d ⇒
  ∃k. f16_round_directed m s n d = k ∧ k < 0x7c00 ∧
    if round_away m s then
      n ≤ f16_magnitude k * d ∧
      (∀j. j < 0x7c00 ∧ n ≤ f16_magnitude j * d ⇒
           f16_magnitude k ≤ f16_magnitude j)
    else
      f16_magnitude k * d ≤ n ∧
      (∀j. j < 0x7c00 ∧ f16_magnitude j * d ≤ n ⇒
           f16_magnitude j ≤ f16_magnitude k)
Proof
  strip_tac >>
  `∀a b. b ≤ 0x7c00 ∧ a ≤ b ⇒
           f16_magnitude a * d ≤ f16_magnitude b * d` by
    (rpt strip_tac >> Cases_on `a = b` >> simp[LE_MULT_RCANCEL] >>
     metis_tac[LESS_OR_EQ, f16_magnitude_strict_mono]) >>
  `∀a b. b ≤ 0x7c00 ∧ a < b ⇒
           f16_magnitude a * d < f16_magnitude b * d` by
    simp[f16_magnitude_strict_mono, LT_MULT_RCANCEL] >>
  Cases_on `round_away m s` >> Cases_on `f16_magnitude lo * d < n` >>
  qpat_x_assum `lo = f16_bracket _ _ _ _ _` (fn th =>
    simp[f16_round_directed_def, LET_THM, GSYM th]) >> gvs[NOT_LESS]
  >- (`lo + 1 < 0x7c00` by
        (spose_not_then assume_tac >>
         `lo = 0x7bff` by decide_tac >> gvs[]) >>
      simp[] >> rpt strip_tac >>
      `lo + 1 ≤ j` by
        (spose_not_then assume_tac >>
         `f16_magnitude j * d ≤ f16_magnitude lo * d` by
           (simp[LE_MULT_RCANCEL, LT_MULT_RCANCEL] >> first_x_assum irule >> decide_tac) >>
         decide_tac) >>
      metis_tac[LE_MULT_RCANCEL, LESS_OR_EQ])
  >- (rpt strip_tac >>
      `lo ≤ j` by
        (spose_not_then assume_tac >>
         `f16_magnitude j * d < f16_magnitude lo * d` by
           (simp[LE_MULT_RCANCEL, LT_MULT_RCANCEL] >> first_x_assum irule >> decide_tac) >>
         decide_tac) >>
      metis_tac[LE_MULT_RCANCEL, LESS_OR_EQ]) >>
  rpt strip_tac >>
  `j ≤ lo` by
    (spose_not_then assume_tac >>
     `f16_magnitude (lo + 1) * d ≤ f16_magnitude j * d` by
       (simp[LE_MULT_RCANCEL, LT_MULT_RCANCEL] >> first_x_assum irule >> decide_tac) >>
     decide_tac) >>
  metis_tac[LE_MULT_RCANCEL, LESS_OR_EQ]
QED

Theorem f16_round_mode_correct:
  0 < d ⇒
  fp16_to_float (f16_round_mode m s n d) =
    float_round m s (if s then -(&n / (&d * 2r pow 24))
                     else &n / (&d * 2r pow 24))
Proof
  strip_tac >>
  Cases_on `m = roundTiesToEven` >>
  ASM_SIMP_TAC bool_ss [f16_round_mode_def, f16_round_correct] >>
  qabbrev_tac `p = 2r pow 24` >>
  `0 < p ∧ 0 < (&d:real) ∧ 0 < &d * p` by
    simp[Abbr `p`, REAL_LT_MUL] >>
  qabbrev_tac `x = &n / (&d * p)` >>
  qabbrev_tac `v = λj. &(f16_magnitude j) / p` >>
  `0 ≤ x ∧ ∀j. 0 ≤ v j` by
    ASM_SIMP_TAC bool_ss
      [Abbr `x`, Abbr `v`, REAL_LE_DIV, REAL_POS, REAL_LT_IMP_LE] >>
  `∀j. (v j < x ⇔ f16_magnitude j * d < n) ∧
       (v j ≤ x ⇔ f16_magnitude j * d ≤ n) ∧
       (x ≤ v j ⇔ n ≤ f16_magnitude j * d)` by
    (ASM_SIMP_TAC bool_ss [Abbr `v`, Abbr `x`, GSYM REAL_NOT_LE,
                           positive_scale_order, REAL_OF_NUM_MUL, REAL_LE] >>
     decide_tac) >>
  `v 0x7bff = largest (:10 # 5)` by
    simp[Abbr `v`, Abbr `p`, f16_largest_units] >>
  `(largest (:10 # 5) < x ⇔ f16_magnitude 0x7bff * d < n) ∧
   (x ≤ largest (:10 # 5) ⇔ n ≤ f16_magnitude 0x7bff * d)` by
    metis_tac[] >>
  Cases_on `largest (:10 # 5) < x`
  >- metis_tac[f16_round_directed_overflow] >>
  `n < f16_magnitude 0x7c00 * d` by
    (irule LESS_EQ_LESS_TRANS >> qexists_tac `f16_magnitude 0x7bff * d` >>
     simp[LT_MULT_RCANCEL, f16_magnitude_strict_mono] >> metis_tac[REAL_NOT_LT, MULT_COMM]) >>
  qspec_then `15` mp_tac f16_bracket_correct >>
  disch_then (qspecl_then [`n`, `d`, `0`, `0x7c00`] mp_tac) >>
  (impl_tac >- simp[f16_magnitude_endpoints]) >>
  simp[LET_THM] >>
  qabbrev_tac `lo = f16_bracket 15 n d 0 0x7c00` >>
  strip_tac >>
  `n ≤ f16_magnitude 0x7bff * d` by metis_tac[REAL_NOT_LT] >>
  `∃k. f16_round_directed m s n d = k ∧ k < 0x7c00 ∧
    if round_away m s then
      n ≤ f16_magnitude k * d ∧
      (∀j. j < 0x7c00 ∧ n ≤ f16_magnitude j * d ⇒
           f16_magnitude k ≤ f16_magnitude j)
    else
      f16_magnitude k * d ≤ n ∧
      (∀j. j < 0x7c00 ∧ f16_magnitude j * d ≤ n ⇒
           f16_magnitude j ≤ f16_magnitude k)` by
    (irule f16_round_directed_grid >> simp[] >>
     qexists_tac `lo` >> simp[] >> simp[Abbr `lo`]) >>
  simp[] >>
  `∀i j. v i ≤ v j ⇔ f16_magnitude i ≤ f16_magnitude j` by
    simp[Abbr `v`, REAL_LE_RDIV_CANCEL] >>
  `∀t j. j < 0x7c00 ⇒
      float_is_finite (fp16_to_float (f16_with_sign t (n2w j))) ∧
      float_to_real (fp16_to_float (f16_with_sign t (n2w j))) =
        (if t then -v j else v j) ∧
      abs (float_to_real (fp16_to_float (f16_with_sign t (n2w j)))) = v j` by
    (ntac 2 gen_tac >> strip_tac >>
     drule f16_decode_finite_value >>
     disch_then (qspec_then `t` strip_assume_tac) >>
     `float_to_real (fp16_to_float (f16_with_sign t (n2w j))) =
        (if t then -v j else v j)` by
       ASM_SIMP_TAC bool_ss [Abbr `v`, Abbr `p`] >>
     Cases_on `t` >> ASM_SIMP_TAC bool_ss [ABS_NEG, ABS_REFL] >>
     metis_tac[ABS_REFL]) >>
  `x ≤ largest (:10 # 5)` by metis_tac[REAL_NOT_LT] >>
  sym_tac >> irule float_round_directed_certificate >> simp[] >>
  conj_tac
  >- (strip_tac >>
      `k = 0` suffices_by simp[f16_decode_specials] >>
      `v k = 0` by metis_tac[float_is_zero_to_real, ABS_0] >>
      `f16_magnitude k = 0` by
        (fs[Abbr `v`, REAL_DIV_ZERO] >> metis_tac[REAL_LT_IMP_NE]) >>
      Cases_on `k = 0` >> simp[] >>
      `0 < k ∧ k ≤ 0x7c00` by decide_tac >>
      drule f16_magnitude_strict_mono >> simp[f16_magnitude_endpoints]) >>
  qexists_tac `v k` >> simp[] >>
  Cases_on `round_away m s` >> gvs[] >>
  rpt strip_tac >>
  drule f16_finite_code_cases >> strip_tac >> gvs[] >> metis_tac[]
QED

val _ = List.app cv_auto_trans
  [f16_sign_def, f16_code_def, f16_exp_def, f16_frac_def,
   f16_nan_def, f16_inf_def, f16_is_nan_def, f16_is_inf_def,
   f16_is_zero_def, f16_is_finite_def, f16_with_sign_def,
   f16_magnitude_grid_def, f16_units_def, f16_signed_units_def,
   f16_bracket_grid_def, f16_round_magnitude_def, f16_round_def,
   f16_round_directed_def, f16_round_mode_def];
