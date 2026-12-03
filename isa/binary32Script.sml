(* Adapted from SequentAI/impcore-hol, js/jsFloatScript.sml and
   js/jsFloatRoundProofScript.sml at 24102f3967c17d5c679297804a485241596f2a9d. *)
Theory binary32
Ancestors arithmetic real integer words machine_ieee binary_ieee binary_ieeeProps cv_std binary64RoundProof binaryFloatGrid
Libs cv_transLib wordsLib realLib

Definition f32_sign_def:
  f32_sign (w:word32) = (2 ** 31 ≤ w2n w)
End

Definition f32_code_def:
  f32_code (w:word32) = w2n w MOD 2 ** 31
End

Definition f32_exp_def:
  f32_exp w = f32_code w DIV 2 ** 23
End

Definition f32_frac_def:
  f32_frac w = f32_code w MOD 2 ** 23
End

Definition f32_nan_def:
  f32_nan = (0x7fc00000w:word32)
End

Definition f32_inf_def:
  f32_inf = (0x7f800000w:word32)
End

Definition f32_is_nan_def:
  f32_is_nan w ⇔ f32_exp w = 255 ∧ f32_frac w ≠ 0
End

Definition f32_is_inf_def:
  f32_is_inf w ⇔ f32_code w = 0x7f800000
End

Definition f32_is_zero_def:
  f32_is_zero w ⇔ f32_code w = 0
End

Definition f32_is_finite_def:
  f32_is_finite w ⇔ f32_exp w < 255
End

Definition f32_with_sign_def:
  f32_with_sign negative (w:word32) =
    n2w (f32_code w + if negative then 2 ** 31 else 0) : word32
End

(* Ordered positive finite encodings have strictly increasing magnitudes. *)
Definition f32_magnitude_grid_def:
  f32_magnitude = float_grid_magnitude 23
End

Theorem f32_magnitude_def:
  f32_magnitude code =
    if code DIV 2 ** 23 = 0 then code
    else (2 ** 23 + code MOD 2 ** 23) * 2 ** (code DIV 2 ** 23 - 1)
Proof
  simp[f32_magnitude_grid_def, float_grid_magnitude_def]
QED

Definition f32_units_def:
  f32_units w = f32_magnitude (f32_code w)
End

Definition f32_signed_units_def:
  f32_signed_units w =
    if f32_sign w then -(&f32_units w) else (&f32_units w : int)
End

(* The upper endpoint is the infinity encoding, used only as a sentinel. *)
Definition f32_bracket_grid_def:
  f32_bracket = float_grid_bracket 23
End

Theorem f32_bracket_def:
  f32_bracket 0 numerator denominator lo hi = lo ∧
  f32_bracket (SUC steps) numerator denominator lo hi =
    if hi ≤ lo + 1 then lo else
    if f32_magnitude ((lo + hi) DIV 2) * denominator ≤ numerator then
      f32_bracket steps numerator denominator ((lo + hi) DIV 2) hi
    else f32_bracket steps numerator denominator lo ((lo + hi) DIV 2)
Proof
  simp[f32_bracket_grid_def, f32_magnitude_grid_def, float_grid_bracket_def]
QED

Definition f32_round_magnitude_def:
  f32_round_magnitude numerator denominator =
    if denominator = 0 then f32_nan
    else if (2 ** 25 - 1) * 2 ** 252 * denominator ≤ numerator then f32_inf
    else
      let lo = f32_bracket 31 numerator denominator 0 0x7f800000 in
      let hi = lo + 1 in
      if hi = 0x7f800000 then n2w lo else
      let down = numerator - f32_magnitude lo * denominator in
      let up = f32_magnitude hi * denominator - numerator in
      n2w (if down < up ∨ (down = up ∧ EVEN lo) then lo else hi) : word32
End

Definition f32_round_def:
  f32_round negative numerator denominator =
    let result = f32_round_magnitude numerator denominator in
    if f32_is_nan result then f32_nan else f32_with_sign negative result
End

Definition f32_sqrt_bracket_grid_def:
  f32_sqrt_bracket = float_grid_sqrt_bracket 23
End

Theorem f32_sqrt_bracket_def:
  f32_sqrt_bracket 0 target lo hi = lo ∧
  f32_sqrt_bracket (SUC steps) target lo hi =
    if hi ≤ lo + 1 then lo else
    if f32_magnitude ((lo + hi) DIV 2) * f32_magnitude ((lo + hi) DIV 2) ≤ target then
      f32_sqrt_bracket steps target ((lo + hi) DIV 2) hi
    else f32_sqrt_bracket steps target lo ((lo + hi) DIV 2)
Proof
  simp[f32_sqrt_bracket_grid_def, f32_magnitude_grid_def, float_grid_sqrt_bracket_def]
QED

(* Halving the interval needs at most the supplied logarithmic fuel. *)
Theorem f32_bracket_correct:
  !steps n d lo hi.
    lo < hi /\ hi - lo <= 2 ** steps /\
    f32_magnitude lo * d <= n /\ n < f32_magnitude hi * d ==>
    lo <= f32_bracket steps n d lo hi /\
    f32_bracket steps n d lo hi < hi /\
    f32_magnitude (f32_bracket steps n d lo hi) * d <= n /\
    n < f32_magnitude (f32_bracket steps n d lo hi + 1) * d
Proof
  PURE_REWRITE_TAC[f32_magnitude_grid_def, f32_bracket_grid_def] >>
  ACCEPT_TAC (Q.SPEC `23` float_grid_bracket_correct)
QED

(* Squared magnitudes obey the same halving invariant as rational search. *)
Theorem f32_sqrt_bracket_correct:
  !steps target lo hi k.
    lo < hi /\ hi - lo <= 2 ** steps /\
    f32_magnitude lo * f32_magnitude lo <= target /\
    target < f32_magnitude hi * f32_magnitude hi /\
    k = f32_sqrt_bracket steps target lo hi ==>
    lo <= k /\ k < hi /\
    f32_magnitude k * f32_magnitude k <= target /\
    target < f32_magnitude (k + 1) * f32_magnitude (k + 1)
Proof
  PURE_REWRITE_TAC[f32_magnitude_grid_def, f32_sqrt_bracket_grid_def] >>
  ACCEPT_TAC (Q.SPEC `23` float_grid_sqrt_bracket_correct)
QED

(* The magnitude grid, including its artificial infinity endpoint. *)

Theorem f32_magnitude_strict_mono:
  a < b /\ b <= 0x7f800000 ==>
  f32_magnitude a < f32_magnitude b
Proof
  simp[f32_magnitude_grid_def, float_grid_magnitude_strict_mono]
QED

Theorem f32_magnitude_endpoints:
  f32_magnitude 0 = 0 /\
  f32_magnitude 0x7f800000 = 2 ** 277 /\
  f32_magnitude (0x7f800000 - 1) =
    (2 ** 24 - 1) * 2 ** 253 /\
  (2 ** 25 - 1) * 2 ** 252 < f32_magnitude 0x7f800000
Proof
  EVAL_TAC
QED

Theorem f32_threshold_units:
  threshold (:23 # 8) = &((2 ** 25 - 1) * 2 ** 252) / 2r pow 149
Proof
  simp[binary_ieeeTheory.threshold, UINT_MAX_def, INT_MAX_def, dimword_def] >>
  CONV_TAC RealField.REAL_RAT_REDUCE_CONV
QED

Theorem f32_round_magnitude_certificate[local]:
  0 < d /\ n < (2 ** 25 - 1) * 2 ** 252 * d /\
  (!a b. a < b /\ b <= 0x7f800000 ==>
         f32_magnitude a < f32_magnitude b) /\
  lo = f32_bracket 31 n d 0 0x7f800000 /\
  lo < 0x7f800000 /\ f32_magnitude lo * d <= n /\
  n < f32_magnitude (lo + 1) * d ==>
  ?k. f32_round_magnitude n d = (n2w k:word32) /\
      k < 0x7f800000 /\
      (!j. j < 0x7f800000 ==>
           abs (&(f32_magnitude k * d) - (&n:real)) <=
           abs (&(f32_magnitude j * d) - &n)) /\
      (!j. j < 0x7f800000 /\
           abs (&(f32_magnitude j * d) - (&n:real)) <=
           abs (&(f32_magnitude k * d) - &n) /\
           (EVEN k ==> EVEN j) ==> j = k)
Proof
  strip_tac >>
  qpat_x_assum `lo = f32_bracket _ _ _ _ _` (assume_tac o SYM) >>
  `~((2 ** 25 - 1) * 2 ** 252 * d <= n)` by decide_tac >>
  qabbrev_tac `k =
    if lo + 1 = 0x7f800000 then lo
    else if n - f32_magnitude lo * d < f32_magnitude (lo + 1) * d - n \/
      (n - f32_magnitude lo * d = f32_magnitude (lo + 1) * d - n /\ EVEN lo)
    then lo else lo + 1` >>
  qexists_tac `k` >> conj_tac
  >- (Cases_on `lo + 1 = 0x7f800000` >>
      simp[f32_round_magnitude_def, Abbr `k`]) >>
  `k < 0x7f800000` by
    (rw[Abbr `k`] >> decide_tac) >>
  conj_tac >- simp[] >>
  ho_match_mp_tac round_nearest_grid_point >>
  conj_tac >- (simp[LT_MULT_RCANCEL] >> metis_tac[]) >>
  qpat_x_assum `n < (2 ** 25 - 1) * 2 ** 252 * d` kall_tac >>
  qpat_x_assum `~((2 ** 25 - 1) * 2 ** 252 * d <= n)` kall_tac >>
  qpat_x_assum `f32_bracket _ _ _ _ _ = lo` kall_tac >>
  `abs (&(f32_magnitude lo * d) - (&n:real)) =
       &(n - f32_magnitude lo * d)` by simp[REAL_SUB] >>
  `abs (&(f32_magnitude (lo + 1) * d) - (&n:real)) =
       &(f32_magnitude (lo + 1) * d - n)` by simp[REAL_SUB] >>
  rw[Abbr `k`] >> gvs[EVEN_ADD]
QED

Theorem f32_decode_fields:
  c <= 0x7f800000 ==>
  (fp32_to_float (f32_with_sign s (n2w c))).Sign =
    (if s then 1w else 0w) /\
  (fp32_to_float (f32_with_sign s (n2w c))).Exponent =
    n2w (c DIV 2 ** 23) /\
  (fp32_to_float (f32_with_sign s (n2w c))).Significand =
    n2w (c MOD 2 ** 23)
Proof
  strip_tac >>
  `c < 2147483648` by simp[] >>
  Cases_on `s` >>
  simp[f32_with_sign_def, f32_code_def, fp32_to_float_def,
       word_extract_n2w, bitTheory.BITS_THM2, dimword_def,
       arithmeticTheory.ADD_DIV_RWT, arithmeticTheory.LESS_DIV_EQ_ZERO]
QED

Theorem f32_decode_even:
  c <= 0x7f800000 ==>
  (~word_lsb (fp32_to_float (f32_with_sign s (n2w c))).Significand <=> EVEN c)
Proof
  strip_tac >> drule (cj 3 f32_decode_fields) >> strip_tac >>
  simp[word_lsb_n2w, arithmeticTheory.ODD_EVEN,
       arithmeticTheory.EVEN_MOD2] >>
  qspecl_then [`4194304`, `2`] mp_tac arithmeticTheory.MOD_MULT_MOD >>
  simp[]
QED

Theorem f32_decode_specials:
  fp32_to_float (f32_with_sign s (n2w 0)) =
    (if s then float_minus_zero (:23#8) else float_plus_zero (:23#8)) /\
  fp32_to_float (f32_with_sign s (n2w 0x7f800000)) =
    (if s then float_minus_infinity (:23#8) else float_plus_infinity (:23#8))
Proof
  Cases_on `s` >>
  simp[binary_ieeeTheory.float_component_equality, f32_decode_fields,
       binary_ieeeTheory.float_minus_zero_def, binary_ieeeTheory.float_plus_zero_def,
       binary_ieeeTheory.float_minus_infinity_def, binary_ieeeTheory.float_plus_infinity_def] >>
  EVAL_TAC
QED

Theorem f32_signed_code_not_nan:
  c <= 0x7f800000 ==>
  ~f32_is_nan (f32_with_sign s (n2w c))
Proof
  strip_tac >> Cases_on `s` >>
  simp[f32_is_nan_def, f32_exp_def, f32_frac_def,
       f32_code_def, f32_with_sign_def, dimword_def] >>
  strip_tac >>
  `c = c DIV 8388608 * 8388608 + c MOD 8388608`
    by simp[arithmeticTheory.DIVISION] >>
  `c = 2139095040` by decide_tac >> simp[]
QED

Theorem f32_finite_code_cases:
  float_is_finite (a:(23,8)float) ==>
  ?s c. c < 0x7f800000 /\
    a = fp32_to_float (f32_with_sign s (n2w c))
Proof
  strip_tac >>
  `w2n a.Exponent < 256` by
    (qspec_then `a.Exponent` mp_tac w2n_lt >> simp[dimword_def]) >>
  `w2n a.Significand < 8388608` by
    (qspec_then `a.Significand` mp_tac w2n_lt >> simp[dimword_def]) >>
  `w2n a.Sign < 2` by
    (qspec_then `a.Sign` mp_tac w2n_lt >> simp[dimword_def]) >>
  `w2n a.Exponent <> 255` by
    (strip_tac >>
     `a.Exponent = 255w` by metis_tac[n2w_w2n] >>
     gvs[binary_ieeeTheory.float_is_finite_Exponent,
         wordsTheory.word_T_def, dimword_def]) >>
  qexistsl [`a.Sign <> 0w`, `w2n a.Exponent * 2 ** 23 + w2n a.Significand`] >>
  conj_asm1_tac >- simp[] >>
  simp[binary_ieeeTheory.float_component_equality, f32_decode_fields,
       arithmeticTheory.LESS_DIV_EQ_ZERO] >>
  Cases_on `a.Sign = 0w` >> simp[] >>
  `w2n a.Sign = 1` by wordsLib.WORD_DECIDE_TAC >>
  metis_tac[n2w_w2n]
QED

Theorem f32_decode_finite_value:
  c < 0x7f800000 ==>
  float_is_finite (fp32_to_float (f32_with_sign s (n2w c))) /\
  float_to_real (fp32_to_float (f32_with_sign s (n2w c))) =
    (if s then -(&(f32_magnitude c) / 2r pow 149)
     else &(f32_magnitude c) / 2r pow 149)
Proof
  strip_tac >>
  `c <= 0x7f800000` by simp[] >>
  `c DIV 8388608 < 255` by simp[arithmeticTheory.DIV_LT_X] >>
  `c MOD 8388608 < 8388608` by simp[] >>
  conj_tac
  >- (simp[binary_ieeeTheory.float_is_finite_Exponent, f32_decode_fields,
           wordsTheory.word_T_def, dimword_def] >> wordsLib.WORD_DECIDE_TAC) >>
  Cases_on `c DIV 8388608 = 0`
  >- (`c < 8388608` by fs[arithmeticTheory.DIV_EQ_0] >>
      Cases_on `s`
      >- (simp[binary_ieeeTheory.float_to_real_def] >> simp[f32_decode_fields] >>
          simp[wordsTheory.INT_MAX_def, f32_magnitude_def, dimword_def])
      >> (simp[binary_ieeeTheory.float_to_real_def] >> simp[f32_decode_fields] >>
          simp[wordsTheory.INT_MAX_def, f32_magnitude_def, dimword_def])) >>
  `c DIV 8388608 = SUC (c DIV 8388608 - 1)` by decide_tac >>
  `2r pow (c DIV 8388608) = 2 * 2r pow (c DIV 8388608 - 1)`
    by metis_tac[realTheory.pow] >>
  qpat_x_assum `_ = SUC _` kall_tac >>
  Cases_on `s` >>
  pure_rewrite_tac[binary_ieeeTheory.float_to_real_def] >>
  asm_simp_tac bool_ss [f32_decode_fields] >>
  pure_rewrite_tac[wordsTheory.INT_MAX_def, f32_magnitude_def] >>
  asm_simp_tac arith_ss [dimword_def, EVAL ``dimindex (:8)``,
                        EVAL ``dimindex (:23)``] >>
  asm_simp_tac arith_ss [wordsTheory.INT_MIN_def, dimword_def,
    EVAL ``dimindex (:8)``, EVAL ``dimindex (:23)``, EVAL ``dimindex (:unit)``,
    wordsTheory.n2w_11, wordsTheory.w2n_n2w, arithmeticTheory.LESS_MOD,
    LET_THM, realTheory.pow, realTheory.POW_1] >>
  rewrite_tac[realTheory.REAL_OF_NUM_MUL, realTheory.REAL_OF_NUM_ADD] >>
  pure_rewrite_tac[GSYM realTheory.REAL_OF_NUM_MUL,
                   GSYM realTheory.REAL_OF_NUM_ADD,
                   GSYM realTheory.REAL_OF_NUM_POW] >>
  realLib.REAL_ARITH_TAC
QED

Theorem f32_signed_code_round_certificate[local]:
  0 < d /\
  n < ((2 ** 25 - 1) * 2 ** 252) * d /\
  k < 0x7f800000 /\
  (!j. j < 0x7f800000 ==>
    abs (&(f32_magnitude k * d) - (&n:real)) <=
    abs (&(f32_magnitude j * d) - &n)) /\
  (!j. j < 0x7f800000 /\
    abs (&(f32_magnitude j * d) - (&n:real)) <=
    abs (&(f32_magnitude k * d) - &n) /\
    (EVEN k ==> EVEN j) ==> j = k) ==>
  fp32_to_float (f32_with_sign negative (n2w k)) =
  float_round roundTiesToEven negative
    (if negative then -(&n / (&d * 2r pow 149))
     else &n / (&d * 2r pow 149))
Proof
  strip_tac >>
  qpat_x_assum `!j. _ ==> j = k` (mk_asm "unique") >>
  qpat_x_assum `!j. _ ==> abs _ <= abs _` (mk_asm "minimal") >>
  qpat_x_assum `n < _` (mk_asm "threshold") >>
  qabbrev_tac `p = 2r pow 149` >>
  `0 < p /\ 0 < (&d:real) /\ 0 < &d * p` by
    (simp[Abbr `p`, realTheory.REAL_LT_MUL]) >>
  qabbrev_tac `x = &n / (&d * p)` >>
  qabbrev_tac `v = \c. &(f32_magnitude c) / p` >>
  `0 <= x /\ (!c. 0 <= v c)` by
    (simp[Abbr `x`, Abbr `v`, realTheory.REAL_LE_DIV,
          realTheory.REAL_LT_IMP_LE]) >>
  `!j. abs (v j - x) = abs (&(f32_magnitude j * d) - &n) / (&d * p)` by
    (gen_tac >> ASM_SIMP_TAC bool_ss
       [Abbr `v`, Abbr `x`, realTheory.REAL_OF_NUM_MUL,
        round_distance_scale]) >>
  `!j. j < 0x7f800000 ==> abs (v k - x) <= abs (v j - x)` by
    (rpt strip_tac >> asm "minimal" assume_tac >>
     ASM_SIMP_TAC bool_ss [realTheory.REAL_LE_RDIV_CANCEL]) >>
  `!j. j < 0x7f800000 /\ abs (v j - x) <= abs (v k - x) /\
       (EVEN k ==> EVEN j) ==> j = k` by
    (rpt strip_tac >> asm "unique" irule >>
     ASM_SIMP_TAC bool_ss [realTheory.REAL_LE_RDIV_CANCEL] >>
     metis_tac[realTheory.REAL_LE_RDIV_CANCEL]) >>
  qpat_x_assum `!j. _ ==> j = k` (mk_asm "scaled_unique") >>
  qpat_x_assum `!j. abs (v j - x) = _` (mk_asm "scale") >>
  `v 0 = 0` by simp[NoAsms, Abbr `v`, f32_magnitude_endpoints] >>
  `abs (v k - x) <= x` by
    (qpat_x_assum `!j. j < _ ==> abs (v k - x) <= _`
       (qspec_then `0` mp_tac) >>
     simp[] >> qpat_x_assum `0 <= x` mp_tac >> realLib.REAL_ARITH_TAC) >>
  `!s c. c < 0x7f800000 ==>
     float_is_finite (fp32_to_float (f32_with_sign s (n2w c))) /\
     float_to_real (fp32_to_float (f32_with_sign s (n2w c))) =
       (if s then -(v c) else v c)` by
    (simp[Abbr `v`, Abbr `p`, f32_decode_finite_value]) >>
  sym_tac >> irule float_round_nearest_even_certificate >>
  conj_tac >- suspend "unique" >>
  conj_tac >- suspend "zero" >>
  conj_tac >- suspend "threshold" >>
  simp[binary_ieeeTheory.is_closest_def, pred_setTheory.IN_APP] >>
  qx_gen_tac `a` >> strip_tac >>
  drule f32_finite_code_cases >> strip_tac >> gvs[] >>
  rename1 `c < 0x7f800000` >>
  `abs (v k - x) <= abs (v c - x)` by metis_tac[] >>
  `0 <= v c` by simp[] >>
  Cases_on `negative` >> Cases_on `s` >> simp[] >>
  map_every (fn q => qpat_x_assum q mp_tac)
    [`abs (v k - x) <= abs (v c - x)`, `abs (v k - x) <= x`,
     `0 <= x`, `0 <= v c`] >> realLib.REAL_ARITH_TAC
QED

Resume f32_signed_code_round_certificate[unique]:
  gen_tac >> strip_tac >>
  qpat_x_assum `is_closest _ _ _` mp_tac >>
  pure_rewrite_tac[binary_ieeeTheory.is_closest_def, pred_setTheory.IN_APP] >>
  strip_tac >> drule f32_finite_code_cases >> strip_tac >> gvs[] >>
  rename1 `c < 0x7f800000` >>
  `k <= 0x7f800000 /\ c <= 0x7f800000` by simp[] >>
  `EVEN k ==> EVEN c` by metis_tac[f32_decode_even] >>
  `abs ((if s then -(v c) else v c) - (if negative then -x else x)) <=
   abs ((if negative then -(v k) else v k) - (if negative then -x else x))` by
    (qpat_x_assum `!b. float_is_finite b ==> _`
       (qspec_then `fp32_to_float (f32_with_sign negative (n2w k))` mp_tac) >>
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
Resume f32_signed_code_round_certificate[zero]:
  strip_tac >>
  `v k = 0` by
    (Cases_on `negative` >>
     gvs[binary_ieeeTheory.float_is_zero_to_real]) >>
  `f32_magnitude k = 0` by
    (qpat_x_assum `v k = 0` mp_tac >>
     simp[Abbr `v`, realTheory.REAL_DIV_ZERO] >>
     metis_tac[realTheory.REAL_LT_IMP_NE]) >>
  `k = 0` by
    (Cases_on `k = 0` >- simp[] >>
     `0 < k /\ k <= 0x7f800000` by simp[] >>
     drule_all f32_magnitude_strict_mono >> simp[f32_magnitude_endpoints]) >>
  simp[f32_decode_specials]
QED
Resume f32_signed_code_round_certificate[threshold]:
  `abs (if negative then -x else x) = x` by
    (Cases_on `negative` >> simp[realTheory.ABS_NEG] >>
     metis_tac[realTheory.ABS_REFL]) >>
  `threshold (:23 # 8) = &((2 ** 25 - 1) * 2 ** 252) / p` by
    simp[Abbr `p`, f32_threshold_units] >>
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
Finalise f32_signed_code_round_certificate

Theorem f32_round_overflow_correct:
  0 < d /\ (2 ** 25 - 1) * 2 ** 252 * d <= n ==>
  fp32_to_float (f32_round negative n d) =
    float_round roundTiesToEven negative
      (if negative then -(&n / (&d * 2r pow 149))
       else &n / (&d * 2r pow 149))
Proof
  strip_tac >>
  qmatch_goalsub_abbrev_tac `if negative then -x else x` >>
  `0r < &d` by simp[] >>
  `0r < 2r pow 149` by simp[] >>
  `threshold (:23#8) <= x` by
    (simp[Abbr `x`, realTheory.REAL_LE_RDIV_EQ, f32_threshold_units,
          realTheory.REAL_DIV_RMUL, realTheory.REAL_MUL_ASSOC,
          realTheory.REAL_OF_NUM_MUL] >>
     gvs[]) >>
  `~(x <= -threshold (:23#8))` by
    (`0r < threshold (:23#8)` by simp[] >>
     RealField.REAL_ASM_ARITH_TAC) >>
  `~f32_is_nan f32_inf` by EVAL_TAC >>
  simp[f32_round_def, f32_round_magnitude_def] >>
  rewrite_tac[f32_inf_def, cj 2 f32_decode_specials] >>
  Cases_on `negative` >>
  simp[binary_ieeeTheory.float_round_def, binary_ieeeTheory.round_def,
       realTheory.real_ge]
QED

(* The numerator is in units of the minimum subnormal, 2^-149. *)
Theorem f32_round_correct:
  0 < denominator ⇒
  fp32_to_float (f32_round negative numerator denominator) =
    float_round roundTiesToEven negative
      (if negative then -(&numerator / (&denominator * 2r pow 149))
       else &numerator / (&denominator * 2r pow 149))
Proof
  strip_tac >>
  Cases_on `(2 ** 25 - 1) * 2 ** 252 * denominator <= numerator`
  >- (irule f32_round_overflow_correct >> simp[]) >>
  `numerator < (2 ** 25 - 1) * 2 ** 252 * denominator` by decide_tac >>
  `numerator < f32_magnitude 0x7f800000 * denominator` by
    (irule LESS_TRANS >>
     qexists_tac `(2 ** 25 - 1) * 2 ** 252 * denominator` >>
     simp[f32_magnitude_endpoints, LT_MULT_RCANCEL]) >>
  qspec_then `31` mp_tac f32_bracket_correct >>
  disch_then (qspecl_then
    [`numerator`, `denominator`, `0`, `0x7f800000`] mp_tac) >>
  (impl_tac >- simp[f32_magnitude_endpoints]) >>
  pure_rewrite_tac[LET_THM] >> BETA_TAC >> strip_tac >>
  `?k. f32_round_magnitude numerator denominator = (n2w k:word32) /\
       k < 0x7f800000 /\
       (!j. j < 0x7f800000 ==>
         abs (&(f32_magnitude k * denominator) - (&numerator:real)) <=
         abs (&(f32_magnitude j * denominator) - &numerator)) /\
       (!j. j < 0x7f800000 /\
         abs (&(f32_magnitude j * denominator) - (&numerator:real)) <=
         abs (&(f32_magnitude k * denominator) - &numerator) /\
         (EVEN k ==> EVEN j) ==> j = k)` by
    (irule f32_round_magnitude_certificate >>
     simp[f32_magnitude_strict_mono]) >>
  `f32_with_sign F (n2w k) = (n2w k:word32)` by
    (qpat_x_assum `k < _` mp_tac >>
     simp[NoAsms, f32_with_sign_def, f32_code_def, dimword_def]) >>
  `~f32_is_nan (n2w k)` by
    metis_tac[f32_signed_code_not_nan, LESS_IMP_LESS_OR_EQ] >>
  asm_rewrite_tac[f32_round_def, LET_THM] >>
  metis_tac[f32_signed_code_round_certificate]
QED

Triviality f32_sqrt_real_bracket:
  f32_magnitude lo * f32_magnitude lo ≤ target ∧
  target < f32_magnitude (lo + 1) * f32_magnitude (lo + 1) ∧
  x = sqrt (&target) / 2r pow 149 ∧
  v = (λj. &(f32_magnitude j) / 2r pow 149) ⇒
    v lo ≤ x ∧ x < v (lo + 1) ∧ (x = v lo ⇔ f32_magnitude lo * f32_magnitude lo = target)
Proof
  strip_tac >>
  map_every (fn term => qpat_x_assum term SUBST_ALL_TAC)
    [`x = sqrt _ / _`, `v = λj. _`] >>
  `0 < 2r pow 149` by simp[] >>
  `∀x y. x / 2r pow 149 = y / 2r pow 149 ⇔ x = y` by
    ASM_SIMP_TAC bool_ss [real_div, REAL_EQ_RMUL, REAL_INV_EQ_0, REAL_LT_IMP_NE] >>
  ASM_SIMP_TAC bool_ss [REAL_LE_RDIV_CANCEL, GSYM REAL_NOT_LE] >>
  `(&(f32_magnitude lo):real) pow 2 ≤ &target ∧
    (&target:real) < &(f32_magnitude (lo + 1)) pow 2` by ASM_SIMP_TAC bool_ss [POW_2, REAL_OF_NUM_MUL, REAL_LE, REAL_LT] >>
  conj_tac
  >- (`sqrt (&(f32_magnitude lo) pow 2) ≤ sqrt (&target)` by
        (irule SQRT_MONO_LE >> simp[]) >>
      fs[POW_2_SQRT]) >>
  conj_tac
  >- (`sqrt (&target) < sqrt (&(f32_magnitude (lo + 1)) pow 2)` by
        (irule SQRT_MONO_LT >> simp[]) >>
      fs[POW_2_SQRT, REAL_NOT_LE]) >>
  eq_tac >> strip_tac
  >- (`sqrt (&target) pow 2 = &(f32_magnitude lo) pow 2` by simp[] >>
      fs[SQRT_POW_2, POW_2]) >>
  qpat_x_assum `f32_magnitude lo * _ = target` (SUBST1_TAC o SYM) >>
  SIMP_TAC bool_ss [GSYM REAL_OF_NUM_MUL, GSYM POW_2, POW_2_SQRT, REAL_POS]
QED

Theorem f32_sqrt_midpoint_certificate[local]:
  lo + 1 < 0x7f800000 /\
  f32_magnitude lo * f32_magnitude lo <= target /\
  target < f32_magnitude (lo + 1) * f32_magnitude (lo + 1) /\
  sqrt (&target) / 2r pow 149 < threshold (:23 # 8) /\
  k = (if 4 * target <
           (f32_magnitude lo + f32_magnitude (lo + 1)) *
           (f32_magnitude lo + f32_magnitude (lo + 1)) \/
           (4 * target =
             (f32_magnitude lo + f32_magnitude (lo + 1)) *
             (f32_magnitude lo + f32_magnitude (lo + 1)) /\ EVEN lo)
       then lo else lo + 1) ==>
  fp32_to_float (n2w k) =
    float_round roundTiesToEven F (sqrt (&target) / 2r pow 149)
Proof
  strip_tac >>
  qpat_x_assum `k = if _ then _ else _` (mk_asm "selection") >>
  qabbrev_tac `p = 2r pow 149` >>
  qabbrev_tac `x = sqrt (&target) / p` >>
  qabbrev_tac `v = \c. &(f32_magnitude c) / p` >>
  `0 < p /\ 0 <= x /\ (!c. 0 <= v c)` by
    simp[Abbr `p`, Abbr `x`, Abbr `v`, SQRT_POS_LE, REAL_LE_DIV] >>
  `v lo <= x /\ x < v (lo + 1)` by suspend "bracket" >>
  `k < 0x7f800000 /\
   abs (v k - x) <= abs (v lo - x) /\
   abs (v k - x) <= abs (v (lo + 1) - x) /\
   (abs (v lo - x) = abs (v (lo + 1) - x) ==> EVEN k)`
    by suspend "midpoint" >>
  `(!j. j < 0x7f800000 ==>
        abs (v k - x) <= abs (v j - x)) /\
   (!j. j < 0x7f800000 /\
        abs (v j - x) <= abs (v k - x) /\
        (EVEN k ==> EVEN j) ==> j = k)` by
    (ho_match_mp_tac round_nearest_grid_point >>
     conj_tac >- simp[Abbr `v`, REAL_LT_RDIV, f32_magnitude_strict_mono] >>
     simp[] >> asm "selection" mp_tac >>
     IF_CASES_TAC >> strip_tac >> simp[]) >>
  qpat_x_assum `!j. _ ==> j = k` (mk_asm "unique") >>
  qpat_x_assum `!j. j < _ ==> abs (v k - x) <= _` (mk_asm "minimal") >>
  `v 0 = 0` by simp[NoAsms, Abbr `v`, f32_magnitude_endpoints] >>
  `abs (v k - x) <= x` by
    (asm "minimal" (qspec_then `0` mp_tac) >>
     simp[] >> metis_tac[ABS_REFL]) >>
  `!s c. c < 0x7f800000 ==>
     float_is_finite (fp32_to_float (f32_with_sign s (n2w c))) /\
     float_to_real (fp32_to_float (f32_with_sign s (n2w c))) =
       (if s then -(v c) else v c)` by
    simp[Abbr `v`, Abbr `p`, f32_decode_finite_value] >>
  `f32_with_sign F (n2w k) = (n2w k:word32)` by
    (qpat_x_assum `k < _` mp_tac >>
     simp[NoAsms, f32_with_sign_def, f32_code_def, dimword_def]) >>
  sym_tac >> irule float_round_nearest_even_certificate >>
  conj_tac >- suspend "unique" >>
  conj_tac >- suspend "zero" >>
  conj_tac >- metis_tac[ABS_REFL] >>
  suspend "closest"
QED

Resume f32_sqrt_midpoint_certificate[bracket]:
  mp_tac (Q.INST [`x` |-> `x`, `v` |-> `v`] f32_sqrt_real_bracket) >>
  ASM_SIMP_TAC bool_ss [Abbr `v`, Abbr `x`, Abbr `p`]
QED
Resume f32_sqrt_midpoint_certificate[midpoint]:
  `!a b:real. 0 <= a /\ 0 <= b ==>
     (a < b <=> a * a < b * b)` by
    (rpt gen_tac >> strip_tac >> eq_tac
     >- (strip_tac >> irule REAL_LT_MUL2 >> simp[]) >>
     strip_tac >> spose_not_then assume_tac >>
     `b <= a` by realLib.REAL_ASM_ARITH_TAC >>
     `b * b <= a * a` by (irule REAL_LE_MUL2 >> simp[]) >>
     realLib.REAL_ASM_ARITH_TAC) >>
  qabbrev_tac `m = f32_magnitude lo + f32_magnitude (lo + 1)` >>
  `0 <= sqrt (&target) /\ 0 <= (&m:real)` by simp[SQRT_POS_LE] >>
  `sqrt (&target) * sqrt (&target) = &target` by
    metis_tac[SQRT_POW_2, POW_2, REAL_POS] >>
  `(2 * sqrt (&target)) * (2 * sqrt (&target)) = &(4 * target)` by
    (qpat_x_assum `sqrt _ * sqrt _ = _` mp_tac >> simp[]) >>
  `(2 * sqrt (&target) < &m <=> 4 * target < m * m) /\
   (2 * sqrt (&target) = &m <=> 4 * target = m * m)` by
    suspend "squared_comparison" >>
  `(2 * x < v lo + v (lo + 1) <=> 4 * target < m * m) /\
   (2 * x = v lo + v (lo + 1) <=> 4 * target = m * m)` by
    suspend "scaled_midpoint" >>
  `abs (v lo - x) = x - v lo /\
   abs (v (lo + 1) - x) = v (lo + 1) - x` by
    (map_every (fn q => qpat_x_assum q mp_tac)
       [`v lo <= x`, `x < v (lo + 1)`] >>
     realLib.REAL_ARITH_TAC) >>
  Cases_on `4 * target < m * m`
  >- (asm "selection" mp_tac >> simp[] >> disch_then SUBST1_TAC >>
      `2 * x < v lo + v (lo + 1)` by metis_tac[] >>
      simp[] >> qpat_x_assum `2 * x < v lo + v (lo + 1)` mp_tac >>
      realLib.REAL_ARITH_TAC) >>
  Cases_on `4 * target = m * m`
  >- (`2 * x = v lo + v (lo + 1)` by metis_tac[] >>
      asm "selection" mp_tac >> Cases_on `EVEN lo` >> simp[] >>
      disch_then SUBST1_TAC >> simp[EVEN_ADD] >>
      qpat_x_assum `2 * x = v lo + v (lo + 1)` mp_tac >>
      realLib.REAL_ARITH_TAC) >>
  `v lo + v (lo + 1) < 2 * x` by metis_tac[REAL_LT_TOTAL] >>
  asm "selection" mp_tac >> simp[] >> disch_then SUBST1_TAC >>
  simp[] >> qpat_x_assum `v lo + v (lo + 1) < 2 * x` mp_tac >>
  realLib.REAL_ARITH_TAC
QED
Resume f32_sqrt_midpoint_certificate[squared_comparison]:
  `0 <= 2 * sqrt (&target)` by simp[REAL_LE_MUL] >>
  `2 * sqrt (&target) < &m <=>
     (2 * sqrt (&target)) * (2 * sqrt (&target)) < &m * &m` by
    metis_tac[] >>
  `&m < 2 * sqrt (&target) <=>
     &m * &m < (2 * sqrt (&target)) * (2 * sqrt (&target))` by
    metis_tac[] >>
  `2 * sqrt (&target) = &m <=>
     (2 * sqrt (&target)) * (2 * sqrt (&target)) = &m * &m` by
    metis_tac[REAL_LT_TOTAL, REAL_LT_REFL] >>
  qpat_x_assum `!a b. _` kall_tac >>
  ASM_SIMP_TAC bool_ss [REAL_OF_NUM_MUL, REAL_LT, REAL_INJ]
QED
Resume f32_sqrt_midpoint_certificate[scaled_midpoint]:
  qpat_x_assum `!a b. _` kall_tac >>
  `2 * x = (2 * sqrt (&target)) / p` by
    simp[NoAsms, Abbr `x`, realTheory.real_div, REAL_MUL_ASSOC] >>
  `v lo + v (lo + 1) = &m / p` by
    simp[NoAsms, Abbr `v`, Abbr `m`, REAL_DIV_ADD, REAL_OF_NUM_ADD] >>
  `p <> 0` by metis_tac[REAL_LT_IMP_NE] >>
  ASM_SIMP_TAC bool_ss [REAL_LT_RDIV, REAL_EQ_RDIV_EQ, REAL_DIV_RMUL]
QED
Resume f32_sqrt_midpoint_certificate[unique]:
  gen_tac >> strip_tac >>
  qpat_x_assum `is_closest _ _ _` mp_tac >>
  pure_rewrite_tac[binary_ieeeTheory.is_closest_def, pred_setTheory.IN_APP] >>
  strip_tac >> drule f32_finite_code_cases >> strip_tac >> gvs[] >>
  rename1 `c < 0x7f800000` >>
  `k <= 0x7f800000 /\ c <= 0x7f800000` by simp[] >>
  `EVEN k ==> EVEN c` by metis_tac[f32_decode_even] >>
  `abs ((if s then -(v c) else v c) - x) <= abs (v k - x)` by
    (qpat_x_assum `!b. float_is_finite b ==> _`
       (qspec_then `fp32_to_float (f32_with_sign F (n2w k))` mp_tac) >>
     simp[]) >>
  `0 <= v c` by simp[] >>
  `abs (v c - x) <= abs (v k - x)` by
    (Cases_on `s` >> simp[] >>
     map_every (fn q => qpat_x_assum q mp_tac)
       [`abs _ <= abs _`, `abs (v k - x) <= x`, `0 <= x`, `0 <= v c`] >>
     realLib.REAL_ARITH_TAC) >>
  `c = k` by (asm "unique" irule >> simp[]) >>
  `float_to_real (fp32_to_float (n2w k)) = v k` by metis_tac[] >>
  qpat_x_assum `c = k` SUBST_ALL_TAC >> Cases_on `s` >> simp[] >>
  qpat_x_assum `abs ((if _ then _ else _) - _) <= _` mp_tac >>
  pure_rewrite_tac[COND_CLAUSES] >>
  map_every (fn q => qpat_x_assum q mp_tac)
    [`abs (v k - x) <= x`, `0 <= x`, `0 <= v k`] >>
  realLib.REAL_ARITH_TAC
QED
Resume f32_sqrt_midpoint_certificate[zero]:
  strip_tac >>
  `v k = 0` by
    (gvs[binary_ieeeTheory.float_is_zero_to_real] >> metis_tac[]) >>
  `f32_magnitude k = 0` by
    (qpat_x_assum `v k = 0` mp_tac >>
     simp[Abbr `v`, realTheory.REAL_DIV_ZERO] >>
     metis_tac[realTheory.REAL_LT_IMP_NE]) >>
  `k = 0` by
    (Cases_on `k = 0` >- simp[] >>
     `0 < k /\ k <= 0x7f800000` by simp[] >>
     drule_all f32_magnitude_strict_mono >> simp[f32_magnitude_endpoints]) >>
  metis_tac[f32_decode_specials]
QED
Resume f32_sqrt_midpoint_certificate[closest]:
  simp[binary_ieeeTheory.is_closest_def, pred_setTheory.IN_APP] >>
  conj_tac >- metis_tac[] >>
  qx_gen_tac `a` >> strip_tac >>
  drule f32_finite_code_cases >> strip_tac >> gvs[] >>
  rename1 `c < 0x7f800000` >>
  `abs (v k - x) <= abs (v c - x)` by (asm "minimal" irule >> simp[]) >>
  `float_to_real (fp32_to_float (n2w k)) = v k` by metis_tac[] >>
  `0 <= v c` by simp[] >>
  Cases_on `s` >> simp[] >>
  map_every (fn q => qpat_x_assum q mp_tac)
    [`abs (v k - x) <= abs (v c - x)`, `abs (v k - x) <= x`,
     `0 <= x`, `0 <= v c`] >> realLib.REAL_ARITH_TAC
QED
Finalise f32_sqrt_midpoint_certificate

Theorem f32_word_fields[local]:
  !w:word32.
    (fp32_to_float w).Exponent = n2w (f32_exp w) /\
    (fp32_to_float w).Significand = n2w (f32_frac w)
Proof
  gen_tac >> qspec_then `w` strip_assume_tac ranged_word_nchotomy >>
  gvs[dimword_def] >>
  simp[fp32_to_float_def, word_extract_n2w, bitTheory.BITS_THM2,
       f32_exp_def, f32_frac_def, f32_code_def, dimword_def] >>
  qspecl_then [`256`, `8388608`] mp_tac MOD_MULT_MOD >> simp[]
QED

Theorem f32_decode_sign:
  !w. (fp32_to_float w).Sign = if f32_sign w then 1w else 0w
Proof
  gen_tac >> qspec_then `w` strip_assume_tac ranged_word_nchotomy >>
  gvs[dimword_def] >>
  simp[fp32_to_float_def, word_extract_n2w, bitTheory.BITS_THM2,
       f32_sign_def, dimword_def] >>
  Cases_on `2147483648 <= n`
  >- (`n DIV 2147483648 = 1` by simp[DIV_EQ_X] >> simp[])
  >> simp[LESS_DIV_EQ_ZERO]
QED

Theorem f32_decode_classification:
  !w. (f32_is_nan w <=> float_is_nan (fp32_to_float w)) /\
      (f32_is_inf w <=> float_is_infinite (fp32_to_float w)) /\
      (f32_is_zero w <=> float_is_zero (fp32_to_float w)) /\
      (f32_is_finite w <=> float_is_finite (fp32_to_float w))
Proof
  gen_tac >>
  `f32_exp w < 256` by
    simp[f32_exp_def, f32_code_def, DIV_LT_X] >>
  `f32_frac w < 8388608` by
    simp[f32_frac_def] >>
  `f32_code w = f32_exp w * 8388608 + f32_frac w` by
    (simp[f32_exp_def, f32_frac_def] >> intLib.COOPER_TAC) >>
  simp[f32_is_nan_def, f32_is_inf_def, f32_is_zero_def, f32_is_finite_def,
       binary_ieeeTheory.float_is_nan_def,
       binary_ieeeTheory.float_is_infinite_def,
       binary_ieeeTheory.float_value_def,
       binary_ieeeTheory.float_is_zero,
       binary_ieeeTheory.float_is_finite_Exponent,
       f32_word_fields, wordsTheory.word_T_def, dimword_def, n2w_11] >>
  Cases_on `f32_exp w = 255` >> Cases_on `f32_frac w = 0` >> simp[]
QED

Theorem f32_value_units:
  !w. f32_is_finite w ==>
    float_value (fp32_to_float w) =
      Float (real_of_int (f32_signed_units w) / 2r pow 149)
Proof
  rpt strip_tac >>
  `float_is_finite (fp32_to_float w)` by
    metis_tac[f32_decode_classification] >>
  drule f32_finite_code_cases >> strip_tac >>
  `w = f32_with_sign s (n2w c)` by metis_tac[fp32_to_float_11] >>
  gvs[] >>
  simp[binary_ieeePropsTheory.float_value_eq_float_to_real,
       f32_decode_finite_value] >>
  `c < 2147483648` by simp[] >>
  Cases_on `s` >>
  simp[f32_signed_units_def, f32_units_def, f32_with_sign_def,
       f32_sign_def, f32_code_def, dimword_def, realTheory.neg_rat]
QED

Definition f32_round_directed_def:
  f32_round_directed m negative n d =
    if f32_magnitude 0x7f7fffff * d < n then
      if round_away m negative then 0x7f800000 else 0x7f7fffff
    else
      let lo = f32_bracket 31 n d 0 0x7f800000 in
      if round_away m negative ∧ f32_magnitude lo * d < n then lo + 1
      else lo
End

Definition f32_round_mode_def:
  f32_round_mode m negative n d =
    if m = roundTiesToEven then f32_round negative n d
    else f32_with_sign negative (n2w (f32_round_directed m negative n d))
End

Theorem f32_largest_units:
  largest (:23 # 8) = &(f32_magnitude 0x7f7fffff) / 2r pow 149
Proof
  simp[largest, f32_magnitude_def, UINT_MAX_def, INT_MAX_def, dimword_def] >>
  CONV_TAC RealField.REAL_RAT_REDUCE_CONV
QED

Triviality f32_decode_largest:
  fp32_to_float (f32_with_sign s (n2w 0x7f7fffff)) =
    if s then float_bottom (:23 # 8) else float_top (:23 # 8)
Proof
  Cases_on `s` >>
  simp[float_component_equality, f32_decode_fields, float_bottom_def,
       float_top_def, float_negate_def, word_T_def, UINT_MAX_def, dimword_def]
QED

Triviality f32_round_directed_overflow:
  m ≠ roundTiesToEven ∧
  largest (:23 # 8) < x ∧
  f32_magnitude 0x7f7fffff * d < n ⇒
  fp32_to_float (f32_with_sign s (n2w (f32_round_directed m s n d))) =
    float_round m s (if s then -x else x)
Proof
  strip_tac >>
  `0 < largest (:23 # 8)` by simp[] >>
  `¬(x < -largest (:23 # 8)) ∧ ¬(largest (:23 # 8) < -x) ∧
   -x < -largest (:23 # 8)` by REAL_ASM_ARITH_TAC >>
  Cases_on `m` >> Cases_on `s` >>
  gvs[f32_round_directed_def, round_away_def, f32_decode_largest,
      f32_decode_specials, round_def, float_round_def, real_gt,
      float_is_zero, float_top_def, float_bottom_def, float_negate_def,
      float_plus_infinity_def, float_minus_infinity_def, word_T_def,
      UINT_MAX_def, dimword_def]
QED

Triviality f32_round_directed_grid:
  0 < d ∧ n ≤ f32_magnitude 0x7f7fffff * d ∧
  lo = f32_bracket 31 n d 0 0x7f800000 ∧
  lo < 0x7f800000 ∧ f32_magnitude lo * d ≤ n ∧
  n < f32_magnitude (lo + 1) * d ⇒
  ∃k. f32_round_directed m s n d = k ∧ k < 0x7f800000 ∧
    if round_away m s then
      n ≤ f32_magnitude k * d ∧
      (∀j. j < 0x7f800000 ∧ n ≤ f32_magnitude j * d ⇒
           f32_magnitude k ≤ f32_magnitude j)
    else
      f32_magnitude k * d ≤ n ∧
      (∀j. j < 0x7f800000 ∧ f32_magnitude j * d ≤ n ⇒
           f32_magnitude j ≤ f32_magnitude k)
Proof
  strip_tac >>
  `∀a b. b ≤ 0x7f800000 ∧ a ≤ b ⇒
           f32_magnitude a * d ≤ f32_magnitude b * d` by
    (rpt strip_tac >> Cases_on `a = b` >> simp[LE_MULT_RCANCEL] >>
     metis_tac[LESS_OR_EQ, f32_magnitude_strict_mono]) >>
  `∀a b. b ≤ 0x7f800000 ∧ a < b ⇒
           f32_magnitude a * d < f32_magnitude b * d` by
    simp[f32_magnitude_strict_mono, LT_MULT_RCANCEL] >>
  Cases_on `round_away m s` >> Cases_on `f32_magnitude lo * d < n` >>
  qpat_x_assum `lo = f32_bracket _ _ _ _ _` (fn th =>
    simp[f32_round_directed_def, LET_THM, GSYM th]) >> gvs[NOT_LESS]
  >- (`lo + 1 < 0x7f800000` by
        (spose_not_then assume_tac >>
         `lo = 0x7f7fffff` by decide_tac >> gvs[]) >>
      simp[] >> rpt strip_tac >>
      `lo + 1 ≤ j` by
        (spose_not_then assume_tac >>
         `f32_magnitude j * d ≤ f32_magnitude lo * d` by
           (simp[LE_MULT_RCANCEL, LT_MULT_RCANCEL] >> first_x_assum irule >> decide_tac) >>
         decide_tac) >>
      metis_tac[LE_MULT_RCANCEL, LESS_OR_EQ])
  >- (rpt strip_tac >>
      `lo ≤ j` by
        (spose_not_then assume_tac >>
         `f32_magnitude j * d < f32_magnitude lo * d` by
           (simp[LE_MULT_RCANCEL, LT_MULT_RCANCEL] >> first_x_assum irule >> decide_tac) >>
         decide_tac) >>
      metis_tac[LE_MULT_RCANCEL, LESS_OR_EQ]) >>
  rpt strip_tac >>
  `j ≤ lo` by
    (spose_not_then assume_tac >>
     `f32_magnitude (lo + 1) * d ≤ f32_magnitude j * d` by
       (simp[LE_MULT_RCANCEL, LT_MULT_RCANCEL] >> first_x_assum irule >> decide_tac) >>
     decide_tac) >>
  metis_tac[LE_MULT_RCANCEL, LESS_OR_EQ]
QED

Theorem f32_round_mode_correct:
  0 < d ⇒
  fp32_to_float (f32_round_mode m s n d) =
    float_round m s (if s then -(&n / (&d * 2r pow 149))
                     else &n / (&d * 2r pow 149))
Proof
  strip_tac >>
  Cases_on `m = roundTiesToEven` >>
  ASM_SIMP_TAC bool_ss [f32_round_mode_def, f32_round_correct] >>
  qabbrev_tac `p = 2r pow 149` >>
  `0 < p ∧ 0 < (&d:real) ∧ 0 < &d * p` by
    simp[Abbr `p`, REAL_LT_MUL] >>
  qabbrev_tac `x = &n / (&d * p)` >>
  qabbrev_tac `v = λj. &(f32_magnitude j) / p` >>
  `0 ≤ x ∧ ∀j. 0 ≤ v j` by
    ASM_SIMP_TAC bool_ss
      [Abbr `x`, Abbr `v`, REAL_LE_DIV, REAL_POS, REAL_LT_IMP_LE] >>
  `∀j. (v j < x ⇔ f32_magnitude j * d < n) ∧
       (v j ≤ x ⇔ f32_magnitude j * d ≤ n) ∧
       (x ≤ v j ⇔ n ≤ f32_magnitude j * d)` by
    (ASM_SIMP_TAC bool_ss [Abbr `v`, Abbr `x`, GSYM REAL_NOT_LE,
                           positive_scale_order, REAL_OF_NUM_MUL, REAL_LE] >>
     decide_tac) >>
  `v 0x7f7fffff = largest (:23 # 8)` by
    simp[Abbr `v`, Abbr `p`, f32_largest_units] >>
  `(largest (:23 # 8) < x ⇔ f32_magnitude 0x7f7fffff * d < n) ∧
   (x ≤ largest (:23 # 8) ⇔ n ≤ f32_magnitude 0x7f7fffff * d)` by
    metis_tac[] >>
  Cases_on `largest (:23 # 8) < x`
  >- metis_tac[f32_round_directed_overflow] >>
  `n < f32_magnitude 0x7f800000 * d` by
    (irule LESS_EQ_LESS_TRANS >> qexists_tac `f32_magnitude 0x7f7fffff * d` >>
     simp[LT_MULT_RCANCEL, f32_magnitude_strict_mono] >> metis_tac[REAL_NOT_LT, MULT_COMM]) >>
  qspec_then `31` mp_tac f32_bracket_correct >>
  disch_then (qspecl_then [`n`, `d`, `0`, `0x7f800000`] mp_tac) >>
  (impl_tac >- simp[f32_magnitude_endpoints]) >>
  simp[LET_THM] >>
  qabbrev_tac `lo = f32_bracket 31 n d 0 0x7f800000` >>
  strip_tac >>
  `n ≤ f32_magnitude 0x7f7fffff * d` by metis_tac[REAL_NOT_LT] >>
  `∃k. f32_round_directed m s n d = k ∧ k < 0x7f800000 ∧
    if round_away m s then
      n ≤ f32_magnitude k * d ∧
      (∀j. j < 0x7f800000 ∧ n ≤ f32_magnitude j * d ⇒
           f32_magnitude k ≤ f32_magnitude j)
    else
      f32_magnitude k * d ≤ n ∧
      (∀j. j < 0x7f800000 ∧ f32_magnitude j * d ≤ n ⇒
           f32_magnitude j ≤ f32_magnitude k)` by
    (irule f32_round_directed_grid >> simp[] >>
     qexists_tac `lo` >> simp[] >> simp[Abbr `lo`]) >>
  simp[] >>
  `∀i j. v i ≤ v j ⇔ f32_magnitude i ≤ f32_magnitude j` by
    simp[Abbr `v`, REAL_LE_RDIV_CANCEL] >>
  `∀t j. j < 0x7f800000 ⇒
      float_is_finite (fp32_to_float (f32_with_sign t (n2w j))) ∧
      float_to_real (fp32_to_float (f32_with_sign t (n2w j))) =
        (if t then -v j else v j) ∧
      abs (float_to_real (fp32_to_float (f32_with_sign t (n2w j)))) = v j` by
    (ntac 2 gen_tac >> strip_tac >>
     drule f32_decode_finite_value >>
     disch_then (qspec_then `t` strip_assume_tac) >>
     `float_to_real (fp32_to_float (f32_with_sign t (n2w j))) =
        (if t then -v j else v j)` by
       ASM_SIMP_TAC bool_ss [Abbr `v`, Abbr `p`] >>
     Cases_on `t` >> ASM_SIMP_TAC bool_ss [ABS_NEG, ABS_REFL] >>
     metis_tac[ABS_REFL]) >>
  `x ≤ largest (:23 # 8)` by metis_tac[REAL_NOT_LT] >>
  sym_tac >> irule float_round_directed_certificate >> simp[] >>
  conj_tac
  >- (strip_tac >>
      `k = 0` suffices_by simp[f32_decode_specials] >>
      `v k = 0` by metis_tac[float_is_zero_to_real, ABS_0] >>
      `f32_magnitude k = 0` by
        (fs[Abbr `v`, REAL_DIV_ZERO] >> metis_tac[REAL_LT_IMP_NE]) >>
      Cases_on `k = 0` >> simp[] >>
      `0 < k ∧ k ≤ 0x7f800000` by decide_tac >>
      drule f32_magnitude_strict_mono >> simp[f32_magnitude_endpoints]) >>
  qexists_tac `v k` >> simp[] >>
  Cases_on `round_away m s` >> gvs[] >>
  rpt strip_tac >>
  drule f32_finite_code_cases >> strip_tac >> gvs[] >> metis_tac[]
QED

Definition f32_sqrt_code_grid_def:
  f32_sqrt_code = float_grid_sqrt_code 23
End

Theorem f32_sqrt_code_def:
  f32_sqrt_code m target lo =
    if m = roundTiesToEven then
      if 4 * target < (f32_magnitude lo + f32_magnitude (lo + 1)) * (f32_magnitude lo + f32_magnitude (lo + 1)) ∨
         (4 * target = (f32_magnitude lo + f32_magnitude (lo + 1)) * (f32_magnitude lo + f32_magnitude (lo + 1)) ∧ EVEN lo)
      then lo else lo + 1
    else if m = roundTowardPositive ∧ f32_magnitude lo * f32_magnitude lo < target
    then lo + 1 else lo
Proof
  simp[f32_sqrt_code_grid_def, f32_magnitude_grid_def, float_grid_sqrt_code_def]
QED

Triviality f32_sqrt_bracket_bounds:
  0 < n ∧ n < 2 ** 277 ∧ target = n * 2 ** 149 ∧
  lo = f32_sqrt_bracket 31 target 0 0x7f800000 ⇒
    f32_magnitude lo * f32_magnitude lo ≤ target ∧
    target < f32_magnitude (lo + 1) * f32_magnitude (lo + 1) ∧
    lo + 1 ≤ 0x60000000
Proof
  strip_tac >>
  map_every (fn term => qpat_x_assum term
    (assume_tac o CONV_RULE (REWR_CONV (GSYM markerTheory.Abbrev_def))))
    [`target = n * 2 ** 149`, `lo = f32_sqrt_bracket _ _ _ _`] >>
  `target < (2 ** 277) * 2 ** 149` by simp[Abbr `target`] >>
  `target < f32_magnitude 0x60000000 *
            f32_magnitude 0x60000000` by
    (qpat_x_assum `target < _` mp_tac >> EVAL_TAC >> decide_tac) >>
  `0 ≤ lo ∧ lo < 0x7f800000 ∧
   f32_magnitude lo * f32_magnitude lo ≤ target ∧
   target < f32_magnitude (lo + 1) * f32_magnitude (lo + 1)` by
    (irule f32_sqrt_bracket_correct >>
     simp[cj 1 f32_magnitude_endpoints, cj 2 f32_magnitude_endpoints] >>
     reverse conj_tac
     >- (qexists_tac `31` >> simp[Abbr `lo`]) >>
     qpat_x_assum `target < (2 ** 277) * _` mp_tac >>
     EVAL_TAC >> decide_tac) >>
  ASM_SIMP_TAC bool_ss [] >>
  spose_not_then assume_tac >>
  `f32_magnitude 0x60000000 ≤ f32_magnitude lo` by
    (Cases_on `lo = 0x60000000` >> fs[] >>
     irule LESS_IMP_LESS_OR_EQ >> irule f32_magnitude_strict_mono >>
     decide_tac) >>
  `f32_magnitude 0x60000000 * f32_magnitude 0x60000000 ≤
   f32_magnitude lo * f32_magnitude lo` by
    (irule LESS_MONO_MULT2 >> simp[]) >>
  decide_tac
QED

Triviality f32_sqrt_scaled:
  sqrt (&(n * 2 ** 149)) / 2r pow 149 = sqrt (&n / 2r pow 149)
Proof
  sym_tac >> irule SQRT_POS_UNIQ >>
  simp[REAL_LE_DIV, SQRT_POS_LE, REAL_POW_DIV, SQRT_POW_2] >>
  REWRITE_TAC[POW_2, GSYM REAL_OF_NUM_MUL, GSYM REAL_OF_NUM_POW] >>
  qabbrev_tac `p = 2r pow 149` >>
  `0 < p` by simp[Abbr `p`] >>
  qpat_x_assum `0 < p` mp_tac >>
  RealField.REAL_FIELD_TAC
QED

Triviality f32_sqrt_directed_round:
  m ≠ roundTiesToEven ∧ 0 ≤ x ∧ x ≤ largest (:23 # 8) ∧ lo + 1 < 0x7f800000 ∧
  &(f32_magnitude lo) / 2r pow 149 ≤ x ∧ x < &(f32_magnitude (lo + 1)) / 2r pow 149 ∧
  k = (if m = roundTowardPositive ∧ &(f32_magnitude lo) / 2r pow 149 < x
       then lo + 1 else lo) ⇒
  fp32_to_float (f32_with_sign F (n2w k)) = float_round m F x
Proof
  strip_tac >>
  qabbrev_tac `p = 2r pow 149` >>
  qabbrev_tac `v = λj. &(f32_magnitude j) / p` >>
  `v lo ≤ x ∧ x < v (lo + 1) ∧
   k = (if m = roundTowardPositive ∧ v lo < x then lo + 1 else lo)` by
     ASM_SIMP_TAC bool_ss [Abbr `v`, Abbr `p`] >>
  `0 < p` by simp[Abbr `p`] >>
  `∀i j. i ≤ j ∧ j < 0x7f800000 ⇒ v i ≤ v j` by
    (rpt strip_tac >> ASM_SIMP_TAC bool_ss [Abbr `v`, REAL_LE_RDIV_CANCEL, REAL_LE] >>
     Cases_on `i = j` >> simp[] >>
     metis_tac[f32_magnitude_strict_mono, LESS_OR_EQ]) >>
  `k < 0x7f800000` by (Cases_on `m = roundTowardPositive ∧ v lo < x` >> gvs[]) >>
  `float_is_finite (fp32_to_float (f32_with_sign F (n2w k))) ∧
   float_to_real (fp32_to_float (f32_with_sign F (n2w k))) = v k` by
    (drule f32_decode_finite_value >> simp[Abbr `v`, Abbr `p`]) >>
  `∀j t. j < 0x7f800000 ⇒
    abs (float_to_real (fp32_to_float (f32_with_sign t (n2w j)))) = v j` by
    (rpt strip_tac >> drule f32_decode_finite_value >>
     disch_then (qspec_then `t` strip_assume_tac) >>
     `float_to_real (fp32_to_float (f32_with_sign t (n2w j))) =
        (if t then -v j else v j)` by
       ASM_SIMP_TAC bool_ss [Abbr `v`, Abbr `p`] >>
     `0 ≤ v j` by ASM_SIMP_TAC bool_ss [Abbr `v`, REAL_LE_DIV, REAL_POS, REAL_LT_IMP_LE] >>
     Cases_on `t` >> ASM_SIMP_TAC bool_ss [ABS_NEG, iffRL ABS_REFL]) >>
  sym_tac >> irule (SIMP_RULE bool_ss [COND_CLAUSES]
    (Q.INST [`negative` |-> `F`] float_round_directed_certificate)) >>
  ASM_SIMP_TAC bool_ss [round_away_def, COND_CLAUSES] >>
  conj_tac
  >- (strip_tac >>
      `f32_is_zero (f32_with_sign F (n2w k))` by metis_tac[f32_decode_classification] >>
      `k < 2147483648 ∧ k < dimword(:32)` by
        (rewrite_tac[EVAL ``dimword(:32)``] >> decide_tac) >>
      `k = 0` by
        fs[f32_is_zero_def, f32_with_sign_def, f32_code_def, dimword_def, LESS_MOD] >>
      `(if m = roundTowardPositive ∧ v lo < x then lo + 1 else lo) = 0` by metis_tac[] >>
      ASM_SIMP_TAC bool_ss [f32_decode_specials]) >>
  `0 ≤ v k` by ASM_SIMP_TAC bool_ss [Abbr `v`, REAL_LE_DIV, REAL_POS, REAL_LT_IMP_LE] >>
  `0 ≤ v (if m = roundTowardPositive ∧ v lo < x then lo + 1 else lo)` by metis_tac[] >>
  ASM_REWRITE_TAC[] >>
  Cases_on `m = roundTowardPositive`
  >- (Cases_on `v lo < x` >> ASM_SIMP_TAC bool_ss [REAL_LT_IMP_LE] >>
      rpt strip_tac
      >- (drule f32_finite_code_cases >> strip_tac >>
          rename1 `j < 0x7f800000` >>
          `abs (float_to_real z) = v j` by metis_tac[] >>
          `lo + 1 ≤ j` by
            (spose_not_then assume_tac >>
             `v j ≤ v lo` by
               (qpat_x_assum `∀i j. i ≤ j ∧ j < _ ⇒ v i ≤ v j` irule >> decide_tac) >>
             metis_tac[REAL_LE_TRANS, REAL_NOT_LE]) >>
          ASM_REWRITE_TAC[] >>
          qpat_x_assum `∀i j. i ≤ j ∧ j < _ ⇒ v i ≤ v j` irule >> simp[])
      >- metis_tac[REAL_NOT_LT] >>
      metis_tac[REAL_LE_TRANS]) >>
  ASM_REWRITE_TAC[] >>
  rpt strip_tac >> drule f32_finite_code_cases >> strip_tac >>
  rename1 `j < 0x7f800000` >>
  `abs (float_to_real z) = v j` by metis_tac[] >>
  `j ≤ lo` by
    (spose_not_then assume_tac >>
     `v (lo + 1) ≤ v j` by
       (qpat_x_assum `∀i j. i ≤ j ∧ j < _ ⇒ v i ≤ v j` irule >> decide_tac) >>
     metis_tac[REAL_LET_TRANS, REAL_NOT_LE]) >>
  ASM_REWRITE_TAC[] >>
  qpat_x_assum `∀i j. i ≤ j ∧ j < _ ⇒ v i ≤ v j` irule >> decide_tac
QED

Theorem f32_sqrt_round_correct:
  0 < n ∧ n < 2 ** 277 ∧ target = n * 2 ** 149 ∧
  lo = f32_sqrt_bracket 31 target 0 0x7f800000 ∧
  f = fp32_to_float (n2w (f32_sqrt_code m target lo)) ∧
  x = sqrt (&n / 2r pow 149) ⇒
    f = float_round m F x ∧ float_is_finite f ∧
    (float_to_real f = x ⇔ f32_magnitude lo * f32_magnitude lo = target) ∧
    x ≤ largest (:23 # 8) ∧ 2r pow 23 / 2r pow 149 ≤ x
Proof
  strip_tac >>
  map_every (fn term => qpat_x_assum term SUBST_ALL_TAC)
    [`x = sqrt _`, `f = fp32_to_float _`, `lo = f32_sqrt_bracket _ _ _ _`,
     `target = n * 2 ** 149`] >>
  qabbrev_tac `target = n * 2 ** 149` >>
  qabbrev_tac `lo = f32_sqrt_bracket 31 target 0 0x7f800000` >>
  qabbrev_tac `k = f32_sqrt_code m target lo` >>
  qabbrev_tac `p = 2r pow 149` >>
  qabbrev_tac `x = sqrt (&target) / p` >>
  qabbrev_tac `v = λj. &(f32_magnitude j) / p` >>
  `sqrt (&n / p) = x` by metis_tac[f32_sqrt_scaled, Abbr `p`, Abbr `target`, Abbr `x`] >>
  ASM_REWRITE_TAC[] >>
  `0 < p ∧ 0 ≤ x` by simp[Abbr `p`, Abbr `x`, SQRT_POS_LE, REAL_LE_DIV] >>
  `f32_magnitude lo * f32_magnitude lo ≤ target ∧
   target < f32_magnitude (lo + 1) * f32_magnitude (lo + 1) ∧
   lo + 1 ≤ 0x60000000` by
    (mp_tac (Q.INST [`n` |-> `n`, `target` |-> `target`, `lo` |-> `lo`]
       f32_sqrt_bracket_bounds) >>
     ASM_SIMP_TAC bool_ss [Abbr `target`, Abbr `lo`]) >>
  `v lo ≤ x ∧ x < v (lo + 1) ∧ (x = v lo ⇔ f32_magnitude lo * f32_magnitude lo = target)` by
    (irule f32_sqrt_real_bracket >>
     ASM_SIMP_TAC bool_ss [Abbr `v`, Abbr `x`, Abbr `p`]) >>
  `v (lo + 1) ≤ largest (:23 # 8)` by
    (ASM_SIMP_TAC bool_ss [f32_largest_units, Abbr `v`, GSYM (Abbr `p`),
      REAL_LE_RDIV_CANCEL, REAL_LE] >>
     irule LESS_IMP_LESS_OR_EQ >> irule f32_magnitude_strict_mono >> decide_tac) >>
  `x ≤ largest (:23 # 8) ∧ x < threshold (:23 # 8)` by
    metis_tac[REAL_LT_IMP_LE, REAL_LTE_TRANS, REAL_LET_TRANS, largest_lt_threshold] >>
  `(2r pow 23) pow 2 ≤ &target` by
    (ASM_SIMP_TAC bool_ss [Abbr `target`, REAL_OF_NUM_POW, REAL_LE] >>
     EVAL_TAC >> decide_tac) >>
  `2r pow 23 / p ≤ x` by
    (ASM_SIMP_TAC bool_ss [Abbr `x`, REAL_LE_RDIV_CANCEL] >>
     irule (SIMP_RULE bool_ss [POW_2_SQRT, POW_POS, REAL_POS]
       (Q.SPECL [`(2r pow 23) pow 2`, `&target`] SQRT_MONO_LE)) >>
     ASM_SIMP_TAC bool_ss [POW_POS, REAL_POS]) >>
  `lo + 1 < 0x7f800000` by decide_tac >>
  `k < 0x7f800000` by (rw[Abbr `k`, f32_sqrt_code_def] >> decide_tac) >>
  `f32_with_sign F (n2w k) = (n2w k : word32)` by
    (`k < 2147483648 ∧ k < dimword(:32)` by
       (rewrite_tac[EVAL ``dimword(:32)``] >> decide_tac) >>
     simp[f32_with_sign_def, f32_code_def, dimword_def, LESS_MOD]) >>
  `float_is_finite (fp32_to_float (n2w k)) ∧ float_to_real (fp32_to_float (n2w k)) = v k` by
    (drule f32_decode_finite_value >>
     disch_then (qspec_then `F` mp_tac) >>
     ASM_SIMP_TAC bool_ss [Abbr `v`, Abbr `p`]) >>
  `fp32_to_float (n2w k) = float_round m F x` by
    (Cases_on `m = roundTiesToEven`
     >- (mp_tac (Q.INST [`k` |-> `k`, `lo` |-> `lo`, `target` |-> `target`]
           f32_sqrt_midpoint_certificate) >>
         ASM_SIMP_TAC bool_ss [Abbr `k`, f32_sqrt_code_def, LET_THM,
           GSYM (Abbr `p`), GSYM (Abbr `x`)]) >>
     `f32_magnitude lo * f32_magnitude lo < target ⇔ v lo < (x:real)` by
       (Cases_on `f32_magnitude lo * f32_magnitude lo = target`
        >- (`(x:real) = v lo` by metis_tac[] >> simp[REAL_LT_REFL]) >>
        `f32_magnitude lo * f32_magnitude lo < target` by decide_tac >>
        `(x:real) ≠ v lo` by metis_tac[] >>
        ASM_REWRITE_TAC[] >>
        qpat_x_assum `v lo ≤ (x:real)` mp_tac >>
        qpat_x_assum `(x:real) ≠ v lo` mp_tac >> REAL_ARITH_TAC) >>
     mp_tac (Q.INST [`k` |-> `k`, `lo` |-> `lo`, `m` |-> `m`, `x` |-> `x`]
       f32_sqrt_directed_round) >>
     ASM_SIMP_TAC bool_ss [GSYM (Abbr `p`), GSYM (Abbr `v`),
       Abbr `k`, f32_sqrt_code_def, LET_THM] >>
     RULE_ASSUM_TAC (CONV_RULE (DEPTH_CONV BETA_CONV)) >> simp[]) >>
  `(float_to_real (fp32_to_float (n2w k)) = x ⇔ f32_magnitude lo * f32_magnitude lo = target)` suffices_by
    metis_tac[Abbr `p`] >>
  eq_tac
  >- (strip_tac >>
      `k = lo ∨ k = lo + 1` by (simp[Abbr `k`, f32_sqrt_code_def] >> metis_tac[]) >>
      metis_tac[REAL_LT_IMP_NE]) >>
  strip_tac >>
  `f32_magnitude lo < f32_magnitude (lo + 1)` by
    (irule f32_magnitude_strict_mono >> decide_tac) >>
  `(2 * f32_magnitude lo) * (2 * f32_magnitude lo) <
    (f32_magnitude lo + f32_magnitude (lo + 1)) *
    (f32_magnitude lo + f32_magnitude (lo + 1))` by
    (irule LESS_EQ_LESS_TRANS >>
     qexists_tac `(f32_magnitude lo + f32_magnitude (lo + 1)) * (2 * f32_magnitude lo)` >>
     conj_tac >- (simp[LT_MULT_LCANCEL] >> decide_tac) >>
     irule LESS_MONO_MULT >> decide_tac) >>
  `4 * target < (f32_magnitude lo + f32_magnitude (lo + 1)) *
    (f32_magnitude lo + f32_magnitude (lo + 1))` by
    (qpat_x_assum `f32_magnitude lo * f32_magnitude lo = target` (SUBST1_TAC o SYM) >>
     qpat_x_assum `(2 * f32_magnitude lo) * _ < _` mp_tac >>
     SIMP_TAC bool_ss [AC MULT_ASSOC MULT_COMM, EVAL ``2n * 2``]) >>
  `k = lo` by (simp[Abbr `k`, f32_sqrt_code_def] >> decide_tac) >>
  metis_tac[]
QED

val _ = List.app cv_auto_trans
  [f32_sign_def, f32_code_def, f32_exp_def, f32_frac_def,
   f32_nan_def, f32_inf_def, f32_is_nan_def, f32_is_inf_def,
   f32_is_zero_def, f32_is_finite_def, f32_with_sign_def,
   f32_magnitude_grid_def, f32_units_def, f32_signed_units_def,
   f32_bracket_grid_def, f32_round_magnitude_def, f32_round_def,
   f32_sqrt_bracket_grid_def,
   f32_round_directed_def, f32_round_mode_def, f32_sqrt_code_grid_def];
