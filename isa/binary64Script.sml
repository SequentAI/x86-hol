(* Adapted from SequentAI/impcore-hol, js/jsFloatScript.sml and
   js/jsFloatRoundProofScript.sml at 24102f3967c17d5c679297804a485241596f2a9d. *)
Theory binary64
Ancestors arithmetic real integer words machine_ieee binary_ieee binary_ieeeProps cv_std binary64RoundProof
Libs cv_transLib wordsLib realLib

Definition f64_sign_def:
  f64_sign (w:word64) = (2 ** 63 ≤ w2n w)
End

Definition f64_code_def:
  f64_code (w:word64) = w2n w MOD 2 ** 63
End

Definition f64_exp_def:
  f64_exp w = f64_code w DIV 2 ** 52
End

Definition f64_frac_def:
  f64_frac w = f64_code w MOD 2 ** 52
End

Definition f64_nan_def:
  f64_nan = (0x7ff8000000000000w:word64)
End

Definition f64_inf_def:
  f64_inf = (0x7ff0000000000000w:word64)
End

Definition f64_is_nan_def:
  f64_is_nan w ⇔ f64_exp w = 2047 ∧ f64_frac w ≠ 0
End

Definition f64_is_inf_def:
  f64_is_inf w ⇔ f64_code w = 0x7ff0000000000000
End

Definition f64_is_zero_def:
  f64_is_zero w ⇔ f64_code w = 0
End

Definition f64_is_finite_def:
  f64_is_finite w ⇔ f64_exp w < 2047
End

Definition f64_with_sign_def:
  f64_with_sign negative (w:word64) =
    n2w (f64_code w + if negative then 2 ** 63 else 0) : word64
End

(* Ordered positive finite encodings have strictly increasing magnitudes. *)
Definition f64_magnitude_def:
  f64_magnitude code =
    let exponent = code DIV 2 ** 52 in
    if exponent = 0 then code
    else (2 ** 52 + code MOD 2 ** 52) * 2 ** (exponent - 1)
End

Definition f64_units_def:
  f64_units w = f64_magnitude (f64_code w)
End

Definition f64_signed_units_def:
  f64_signed_units w =
    if f64_sign w then -(&f64_units w) else (&f64_units w : int)
End

(* The upper endpoint is the infinity encoding, used only as a sentinel. *)
Definition f64_bracket_def:
  f64_bracket 0 numerator denominator lo hi = lo ∧
  f64_bracket (SUC steps) numerator denominator lo hi =
    if hi ≤ lo + 1 then lo else
    let middle = (lo + hi) DIV 2 in
    if f64_magnitude middle * denominator ≤ numerator then
      f64_bracket steps numerator denominator middle hi
    else f64_bracket steps numerator denominator lo middle
End

Definition f64_round_magnitude_def:
  f64_round_magnitude numerator denominator =
    if denominator = 0 then f64_nan
    else if (2 ** 54 - 1) * 2 ** 2044 * denominator ≤ numerator then f64_inf
    else
      let lo = f64_bracket 63 numerator denominator 0 0x7ff0000000000000 in
      let hi = lo + 1 in
      if hi = 0x7ff0000000000000 then n2w lo else
      let down = numerator - f64_magnitude lo * denominator in
      let up = f64_magnitude hi * denominator - numerator in
      n2w (if down < up ∨ (down = up ∧ EVEN lo) then lo else hi) : word64
End

Definition f64_round_def:
  f64_round negative numerator denominator =
    let result = f64_round_magnitude numerator denominator in
    if f64_is_nan result then f64_nan else f64_with_sign negative result
End

Definition f64_sqrt_bracket_def:
  f64_sqrt_bracket 0 target lo hi = lo ∧
  f64_sqrt_bracket (SUC steps) target lo hi =
    if hi ≤ lo + 1 then lo else
    let middle = (lo + hi) DIV 2 in
    let magnitude = f64_magnitude middle in
    if magnitude * magnitude ≤ target then
      f64_sqrt_bracket steps target middle hi
    else f64_sqrt_bracket steps target lo middle
End

(* Halving the interval needs at most the supplied logarithmic fuel. *)
Theorem f64_bracket_correct:
  !steps n d lo hi.
    lo < hi /\ hi - lo <= 2 ** steps /\
    f64_magnitude lo * d <= n /\ n < f64_magnitude hi * d ==>
    lo <= f64_bracket steps n d lo hi /\
    f64_bracket steps n d lo hi < hi /\
    f64_magnitude (f64_bracket steps n d lo hi) * d <= n /\
    n < f64_magnitude (f64_bracket steps n d lo hi + 1) * d
Proof
  Induct_on `steps`
  >- (rpt strip_tac >>
      `hi = lo + 1` by (gvs[] >> decide_tac) >>
      gvs[f64_bracket_def]) >>
  rpt gen_tac >> strip_tac >>
  Cases_on `hi <= lo + 1`
  >- (`hi = lo + 1` by decide_tac >> gvs[f64_bracket_def]) >>
  `lo < (hi + lo) DIV 2 /\ (hi + lo) DIV 2 < hi /\
   (hi + lo) DIV 2 - lo <= 2 ** steps /\
   hi - (hi + lo) DIV 2 <= 2 ** steps` by
    (qpat_x_assum `!n d lo hi. _` kall_tac >>
     qpat_x_assum `f64_magnitude lo * d <= n` kall_tac >>
     qpat_x_assum `n < f64_magnitude hi * d` kall_tac >>
     gvs[arithmeticTheory.EXP] >> intLib.COOPER_TAC) >>
  simp[f64_bracket_def] >>
  IF_CASES_TAC
  >- (first_x_assum (qspecl_then [`n`, `d`, `(hi + lo) DIV 2`, `hi`] mp_tac) >>
      simp[] >> strip_tac >> gvs[] >> decide_tac) >>
  first_x_assum (qspecl_then [`n`, `d`, `lo`, `(hi + lo) DIV 2`] mp_tac) >>
  simp[] >> strip_tac >> gvs[] >> decide_tac
QED

(* Squared magnitudes obey the same halving invariant as rational search. *)
Theorem f64_sqrt_bracket_correct:
  !steps target lo hi k.
    lo < hi /\ hi - lo <= 2 ** steps /\
    f64_magnitude lo * f64_magnitude lo <= target /\
    target < f64_magnitude hi * f64_magnitude hi /\
    k = f64_sqrt_bracket steps target lo hi ==>
    lo <= k /\ k < hi /\
    f64_magnitude k * f64_magnitude k <= target /\
    target < f64_magnitude (k + 1) * f64_magnitude (k + 1)
Proof
  Induct_on `steps`
  >- (rpt strip_tac >>
      `hi = lo + 1` by (gvs[] >> decide_tac) >>
      gvs[f64_sqrt_bracket_def]) >>
  rpt gen_tac >> strip_tac >> gvs[] >>
  Cases_on `hi <= lo + 1`
  >- (`hi = lo + 1` by decide_tac >> gvs[f64_sqrt_bracket_def]) >>
  `lo < (hi + lo) DIV 2 /\ (hi + lo) DIV 2 < hi /\
   (hi + lo) DIV 2 - lo <= 2 ** steps /\
   hi - (hi + lo) DIV 2 <= 2 ** steps` by
    (qpat_x_assum `!target lo hi. _` kall_tac >>
     qpat_x_assum `(f64_magnitude lo) ** 2 <= target` kall_tac >>
     qpat_x_assum `target < (f64_magnitude hi) ** 2` kall_tac >>
     gvs[arithmeticTheory.EXP] >> intLib.COOPER_TAC) >>
  simp[f64_sqrt_bracket_def] >>
  IF_CASES_TAC
  >- (first_x_assum (qspecl_then
        [`target`, `(hi + lo) DIV 2`, `hi`] mp_tac) >>
      simp[] >> strip_tac >> gvs[] >> decide_tac) >>
  first_x_assum (qspecl_then
    [`target`, `lo`, `(hi + lo) DIV 2`] mp_tac) >>
  simp[] >> strip_tac >> gvs[] >> decide_tac
QED

(* The magnitude grid, including its artificial infinity endpoint. *)
Theorem f64_magnitude_adjacent[local]:
  !c. f64_magnitude c < f64_magnitude (SUC c)
Proof
  gen_tac >>
  qabbrev_tac `q = c DIV 2 ** 52` >>
  qabbrev_tac `r = c MOD 2 ** 52` >>
  `r < 2 ** 52 /\ c = q * 2 ** 52 + r` by
    (simp[Abbr `q`, Abbr `r`, DIVISION]) >>
  Cases_on `SUC r < 2 ** 52`
  >- (`SUC c DIV 2 ** 52 = q /\ SUC c MOD 2 ** 52 = SUC r` by
        (conj_tac
         >- (irule DIV_UNIQUE >> qexists_tac `SUC r` >> simp[])
         >> irule MOD_UNIQUE >> qexists_tac `q` >> simp[]) >>
      simp[f64_magnitude_def] >>
      Cases_on `q = 0` >> simp[]) >>
  `SUC r = 2 ** 52` by decide_tac >>
  `SUC c = SUC q * 2 ** 52` by
    gvs[ADD1, LEFT_ADD_DISTRIB] >>
  simp[f64_magnitude_def] >>
  Cases_on `q` >> gvs[EXP, MULT_ASSOC]
QED

Theorem f64_magnitude_strict_mono:
  a < b /\ b <= 0x7ff0000000000000 ==>
  f64_magnitude a < f64_magnitude b
Proof
  strip_tac >> irule STRICTLY_INCREASING_TC >>
  simp[f64_magnitude_adjacent]
QED

Theorem f64_magnitude_endpoints:
  f64_magnitude 0 = 0 /\
  f64_magnitude 0x7ff0000000000000 = 2 ** 2098 /\
  f64_magnitude (0x7ff0000000000000 - 1) =
    (2 ** 53 - 1) * 2 ** 2045 /\
  (2 ** 54 - 1) * 2 ** 2044 < f64_magnitude 0x7ff0000000000000
Proof
  EVAL_TAC
QED

Theorem f64_threshold_units:
  threshold (:52 # 11) = &((2 ** 54 - 1) * 2 ** 2044) / 2r pow 1074
Proof
  simp[binary_ieeeTheory.threshold, UINT_MAX_def, INT_MAX_def, dimword_def] >>
  CONV_TAC RealField.REAL_RAT_REDUCE_CONV
QED

Theorem f64_round_magnitude_certificate[local]:
  0 < d /\ n < (2 ** 54 - 1) * 2 ** 2044 * d /\
  (!a b. a < b /\ b <= 0x7ff0000000000000 ==>
         f64_magnitude a < f64_magnitude b) /\
  lo = f64_bracket 63 n d 0 0x7ff0000000000000 /\
  lo < 0x7ff0000000000000 /\ f64_magnitude lo * d <= n /\
  n < f64_magnitude (lo + 1) * d ==>
  ?k. f64_round_magnitude n d = (n2w k:word64) /\
      k < 0x7ff0000000000000 /\
      (!j. j < 0x7ff0000000000000 ==>
           abs (&(f64_magnitude k * d) - (&n:real)) <=
           abs (&(f64_magnitude j * d) - &n)) /\
      (!j. j < 0x7ff0000000000000 /\
           abs (&(f64_magnitude j * d) - (&n:real)) <=
           abs (&(f64_magnitude k * d) - &n) /\
           (EVEN k ==> EVEN j) ==> j = k)
Proof
  strip_tac >>
  qpat_x_assum `lo = f64_bracket _ _ _ _ _` (assume_tac o SYM) >>
  `~((2 ** 54 - 1) * 2 ** 2044 * d <= n)` by decide_tac >>
  qabbrev_tac `k =
    if lo + 1 = 0x7ff0000000000000 then lo
    else if n - f64_magnitude lo * d < f64_magnitude (lo + 1) * d - n \/
      (n - f64_magnitude lo * d = f64_magnitude (lo + 1) * d - n /\ EVEN lo)
    then lo else lo + 1` >>
  qexists_tac `k` >> conj_tac
  >- (Cases_on `lo + 1 = 0x7ff0000000000000` >>
      simp[f64_round_magnitude_def, Abbr `k`]) >>
  `k < 0x7ff0000000000000` by
    (rw[Abbr `k`] >> decide_tac) >>
  conj_tac >- simp[] >>
  ho_match_mp_tac round_nearest_grid_point >>
  conj_tac >- (simp[LT_MULT_RCANCEL] >> metis_tac[]) >>
  qpat_x_assum `n < (2 ** 54 - 1) * 2 ** 2044 * d` kall_tac >>
  qpat_x_assum `~((2 ** 54 - 1) * 2 ** 2044 * d <= n)` kall_tac >>
  qpat_x_assum `f64_bracket _ _ _ _ _ = lo` kall_tac >>
  `abs (&(f64_magnitude lo * d) - (&n:real)) =
       &(n - f64_magnitude lo * d)` by simp[REAL_SUB] >>
  `abs (&(f64_magnitude (lo + 1) * d) - (&n:real)) =
       &(f64_magnitude (lo + 1) * d - n)` by simp[REAL_SUB] >>
  rw[Abbr `k`] >> gvs[EVEN_ADD]
QED

Theorem f64_decode_fields:
  c <= 0x7ff0000000000000 ==>
  (fp64_to_float (f64_with_sign s (n2w c))).Sign =
    (if s then 1w else 0w) /\
  (fp64_to_float (f64_with_sign s (n2w c))).Exponent =
    n2w (c DIV 2 ** 52) /\
  (fp64_to_float (f64_with_sign s (n2w c))).Significand =
    n2w (c MOD 2 ** 52)
Proof
  strip_tac >>
  `c < 9223372036854775808` by simp[] >>
  Cases_on `s` >>
  simp[f64_with_sign_def, f64_code_def, fp64_to_float_def,
       word_extract_n2w, bitTheory.BITS_THM2, dimword_def,
       arithmeticTheory.ADD_DIV_RWT, arithmeticTheory.LESS_DIV_EQ_ZERO]
QED

Theorem f64_decode_even:
  c <= 0x7ff0000000000000 ==>
  (~word_lsb (fp64_to_float (f64_with_sign s (n2w c))).Significand <=> EVEN c)
Proof
  strip_tac >> drule (cj 3 f64_decode_fields) >> strip_tac >>
  simp[word_lsb_n2w, arithmeticTheory.ODD_EVEN,
       arithmeticTheory.EVEN_MOD2] >>
  qspecl_then [`2251799813685248`, `2`] mp_tac arithmeticTheory.MOD_MULT_MOD >>
  simp[]
QED

Theorem f64_decode_specials:
  fp64_to_float (f64_with_sign s (n2w 0)) =
    (if s then float_minus_zero (:52#11) else float_plus_zero (:52#11)) /\
  fp64_to_float (f64_with_sign s (n2w 0x7ff0000000000000)) =
    (if s then float_minus_infinity (:52#11) else float_plus_infinity (:52#11))
Proof
  Cases_on `s` >>
  simp[binary_ieeeTheory.float_component_equality, f64_decode_fields,
       binary_ieeeTheory.float_minus_zero_def, binary_ieeeTheory.float_plus_zero_def,
       binary_ieeeTheory.float_minus_infinity_def, binary_ieeeTheory.float_plus_infinity_def] >>
  EVAL_TAC
QED

Theorem f64_signed_code_not_nan:
  c <= 0x7ff0000000000000 ==>
  ~f64_is_nan (f64_with_sign s (n2w c))
Proof
  strip_tac >> Cases_on `s` >>
  simp[f64_is_nan_def, f64_exp_def, f64_frac_def,
       f64_code_def, f64_with_sign_def, dimword_def] >>
  strip_tac >>
  `c = c DIV 4503599627370496 * 4503599627370496 + c MOD 4503599627370496`
    by simp[arithmeticTheory.DIVISION] >>
  `c = 9218868437227405312` by decide_tac >> simp[]
QED

Theorem f64_finite_code_cases:
  float_is_finite (a:(52,11)float) ==>
  ?s c. c < 0x7ff0000000000000 /\
    a = fp64_to_float (f64_with_sign s (n2w c))
Proof
  strip_tac >>
  `w2n a.Exponent < 2048` by
    (qspec_then `a.Exponent` mp_tac w2n_lt >> simp[dimword_def]) >>
  `w2n a.Significand < 4503599627370496` by
    (qspec_then `a.Significand` mp_tac w2n_lt >> simp[dimword_def]) >>
  `w2n a.Sign < 2` by
    (qspec_then `a.Sign` mp_tac w2n_lt >> simp[dimword_def]) >>
  `w2n a.Exponent <> 2047` by
    (strip_tac >>
     `a.Exponent = 2047w` by metis_tac[n2w_w2n] >>
     gvs[binary_ieeeTheory.float_is_finite_Exponent,
         wordsTheory.word_T_def, dimword_def]) >>
  qexistsl [`a.Sign <> 0w`, `w2n a.Exponent * 2 ** 52 + w2n a.Significand`] >>
  conj_asm1_tac >- simp[] >>
  simp[binary_ieeeTheory.float_component_equality, f64_decode_fields,
       arithmeticTheory.LESS_DIV_EQ_ZERO] >>
  Cases_on `a.Sign = 0w` >> simp[] >>
  `w2n a.Sign = 1` by wordsLib.WORD_DECIDE_TAC >>
  metis_tac[n2w_w2n]
QED

Theorem f64_decode_finite_value:
  c < 0x7ff0000000000000 ==>
  float_is_finite (fp64_to_float (f64_with_sign s (n2w c))) /\
  float_to_real (fp64_to_float (f64_with_sign s (n2w c))) =
    (if s then -(&(f64_magnitude c) / 2r pow 1074)
     else &(f64_magnitude c) / 2r pow 1074)
Proof
  strip_tac >>
  `c <= 0x7ff0000000000000` by simp[] >>
  `c DIV 4503599627370496 < 2047` by simp[arithmeticTheory.DIV_LT_X] >>
  `c MOD 4503599627370496 < 4503599627370496` by simp[] >>
  conj_tac
  >- (simp[binary_ieeeTheory.float_is_finite_Exponent, f64_decode_fields,
           wordsTheory.word_T_def, dimword_def] >> wordsLib.WORD_DECIDE_TAC) >>
  Cases_on `c DIV 4503599627370496 = 0`
  >- (`c < 4503599627370496` by fs[arithmeticTheory.DIV_EQ_0] >>
      Cases_on `s`
      >- (simp[binary_ieeeTheory.float_to_real_def] >> simp[f64_decode_fields] >>
          simp[wordsTheory.INT_MAX_def, f64_magnitude_def, dimword_def])
      >> (simp[binary_ieeeTheory.float_to_real_def] >> simp[f64_decode_fields] >>
          simp[wordsTheory.INT_MAX_def, f64_magnitude_def, dimword_def])) >>
  `c DIV 4503599627370496 = SUC (c DIV 4503599627370496 - 1)` by decide_tac >>
  `2r pow (c DIV 4503599627370496) = 2 * 2r pow (c DIV 4503599627370496 - 1)`
    by metis_tac[realTheory.pow] >>
  qpat_x_assum `_ = SUC _` kall_tac >>
  Cases_on `s` >>
  pure_rewrite_tac[binary_ieeeTheory.float_to_real_def] >>
  asm_simp_tac bool_ss [f64_decode_fields] >>
  pure_rewrite_tac[wordsTheory.INT_MAX_def, f64_magnitude_def] >>
  asm_simp_tac arith_ss [dimword_def, EVAL ``dimindex (:11)``,
                        EVAL ``dimindex (:52)``] >>
  asm_simp_tac arith_ss [wordsTheory.INT_MIN_def, dimword_def,
    EVAL ``dimindex (:11)``, EVAL ``dimindex (:52)``, EVAL ``dimindex (:unit)``,
    wordsTheory.n2w_11, wordsTheory.w2n_n2w, arithmeticTheory.LESS_MOD,
    LET_THM, realTheory.pow, realTheory.POW_1] >>
  rewrite_tac[realTheory.REAL_OF_NUM_MUL, realTheory.REAL_OF_NUM_ADD] >>
  pure_rewrite_tac[GSYM realTheory.REAL_OF_NUM_MUL,
                   GSYM realTheory.REAL_OF_NUM_ADD,
                   GSYM realTheory.REAL_OF_NUM_POW] >>
  realLib.REAL_ARITH_TAC
QED

Theorem f64_signed_code_round_certificate[local]:
  0 < d /\
  n < ((2 ** 54 - 1) * 2 ** 2044) * d /\
  k < 0x7ff0000000000000 /\
  (!j. j < 0x7ff0000000000000 ==>
    abs (&(f64_magnitude k * d) - (&n:real)) <=
    abs (&(f64_magnitude j * d) - &n)) /\
  (!j. j < 0x7ff0000000000000 /\
    abs (&(f64_magnitude j * d) - (&n:real)) <=
    abs (&(f64_magnitude k * d) - &n) /\
    (EVEN k ==> EVEN j) ==> j = k) ==>
  fp64_to_float (f64_with_sign negative (n2w k)) =
  float_round roundTiesToEven negative
    (if negative then -(&n / (&d * 2r pow 1074))
     else &n / (&d * 2r pow 1074))
Proof
  strip_tac >>
  qpat_x_assum `!j. _ ==> j = k` (mk_asm "unique") >>
  qpat_x_assum `!j. _ ==> abs _ <= abs _` (mk_asm "minimal") >>
  qpat_x_assum `n < _` (mk_asm "threshold") >>
  qabbrev_tac `p = 2r pow 1074` >>
  `0 < p /\ 0 < (&d:real) /\ 0 < &d * p` by
    (simp[Abbr `p`, realTheory.REAL_LT_MUL]) >>
  qabbrev_tac `x = &n / (&d * p)` >>
  qabbrev_tac `v = \c. &(f64_magnitude c) / p` >>
  `0 <= x /\ (!c. 0 <= v c)` by
    (simp[Abbr `x`, Abbr `v`, realTheory.REAL_LE_DIV,
          realTheory.REAL_LT_IMP_LE]) >>
  `!j. abs (v j - x) = abs (&(f64_magnitude j * d) - &n) / (&d * p)` by
    (gen_tac >> ASM_SIMP_TAC bool_ss
       [Abbr `v`, Abbr `x`, realTheory.REAL_OF_NUM_MUL,
        round_distance_scale]) >>
  `!j. j < 0x7ff0000000000000 ==> abs (v k - x) <= abs (v j - x)` by
    (rpt strip_tac >> asm "minimal" assume_tac >>
     ASM_SIMP_TAC bool_ss [realTheory.REAL_LE_RDIV_CANCEL]) >>
  `!j. j < 0x7ff0000000000000 /\ abs (v j - x) <= abs (v k - x) /\
       (EVEN k ==> EVEN j) ==> j = k` by
    (rpt strip_tac >> asm "unique" irule >>
     ASM_SIMP_TAC bool_ss [realTheory.REAL_LE_RDIV_CANCEL] >>
     metis_tac[realTheory.REAL_LE_RDIV_CANCEL]) >>
  qpat_x_assum `!j. _ ==> j = k` (mk_asm "scaled_unique") >>
  qpat_x_assum `!j. abs (v j - x) = _` (mk_asm "scale") >>
  `v 0 = 0` by simp[NoAsms, Abbr `v`, f64_magnitude_endpoints] >>
  `abs (v k - x) <= x` by
    (qpat_x_assum `!j. j < _ ==> abs (v k - x) <= _`
       (qspec_then `0` mp_tac) >>
     simp[] >> qpat_x_assum `0 <= x` mp_tac >> realLib.REAL_ARITH_TAC) >>
  `!s c. c < 0x7ff0000000000000 ==>
     float_is_finite (fp64_to_float (f64_with_sign s (n2w c))) /\
     float_to_real (fp64_to_float (f64_with_sign s (n2w c))) =
       (if s then -(v c) else v c)` by
    (simp[Abbr `v`, Abbr `p`, f64_decode_finite_value]) >>
  sym_tac >> irule float_round_nearest_even_certificate >>
  conj_tac >- suspend "unique" >>
  conj_tac >- suspend "zero" >>
  conj_tac >- suspend "threshold" >>
  simp[binary_ieeeTheory.is_closest_def, pred_setTheory.IN_APP] >>
  qx_gen_tac `a` >> strip_tac >>
  drule f64_finite_code_cases >> strip_tac >> gvs[] >>
  rename1 `c < 0x7ff0000000000000` >>
  `abs (v k - x) <= abs (v c - x)` by metis_tac[] >>
  `0 <= v c` by simp[] >>
  Cases_on `negative` >> Cases_on `s` >> simp[] >>
  map_every (fn q => qpat_x_assum q mp_tac)
    [`abs (v k - x) <= abs (v c - x)`, `abs (v k - x) <= x`,
     `0 <= x`, `0 <= v c`] >> realLib.REAL_ARITH_TAC
QED

Resume f64_signed_code_round_certificate[unique]:
  gen_tac >> strip_tac >>
  qpat_x_assum `is_closest _ _ _` mp_tac >>
  pure_rewrite_tac[binary_ieeeTheory.is_closest_def, pred_setTheory.IN_APP] >>
  strip_tac >> drule f64_finite_code_cases >> strip_tac >> gvs[] >>
  rename1 `c < 0x7ff0000000000000` >>
  `k <= 0x7ff0000000000000 /\ c <= 0x7ff0000000000000` by simp[] >>
  `EVEN k ==> EVEN c` by metis_tac[f64_decode_even] >>
  `abs ((if s then -(v c) else v c) - (if negative then -x else x)) <=
   abs ((if negative then -(v k) else v k) - (if negative then -x else x))` by
    (qpat_x_assum `!b. float_is_finite b ==> _`
       (qspec_then `fp64_to_float (f64_with_sign negative (n2w k))` mp_tac) >>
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
Resume f64_signed_code_round_certificate[zero]:
  strip_tac >>
  `v k = 0` by
    (Cases_on `negative` >>
     gvs[binary_ieeeTheory.float_is_zero_to_real]) >>
  `f64_magnitude k = 0` by
    (qpat_x_assum `v k = 0` mp_tac >>
     simp[Abbr `v`, realTheory.REAL_DIV_ZERO] >>
     metis_tac[realTheory.REAL_LT_IMP_NE]) >>
  `k = 0` by
    (Cases_on `k = 0` >- simp[] >>
     `0 < k /\ k <= 0x7ff0000000000000` by simp[] >>
     drule_all f64_magnitude_strict_mono >> simp[f64_magnitude_endpoints]) >>
  simp[f64_decode_specials]
QED
Resume f64_signed_code_round_certificate[threshold]:
  `abs (if negative then -x else x) = x` by
    (Cases_on `negative` >> simp[realTheory.ABS_NEG] >>
     metis_tac[realTheory.ABS_REFL]) >>
  `threshold (:52 # 11) = &((2 ** 54 - 1) * 2 ** 2044) / p` by
    simp[Abbr `p`, f64_threshold_units] >>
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
Finalise f64_signed_code_round_certificate

Theorem f64_round_overflow_correct:
  0 < d /\ (2 ** 54 - 1) * 2 ** 2044 * d <= n ==>
  fp64_to_float (f64_round negative n d) =
    float_round roundTiesToEven negative
      (if negative then -(&n / (&d * 2r pow 1074))
       else &n / (&d * 2r pow 1074))
Proof
  strip_tac >>
  qmatch_goalsub_abbrev_tac `if negative then -x else x` >>
  `0r < &d` by simp[] >>
  `0r < 2r pow 1074` by simp[] >>
  `threshold (:52#11) <= x` by
    (simp[Abbr `x`, realTheory.REAL_LE_RDIV_EQ, f64_threshold_units,
          realTheory.REAL_DIV_RMUL, realTheory.REAL_MUL_ASSOC,
          realTheory.REAL_OF_NUM_MUL] >>
     gvs[]) >>
  `~(x <= -threshold (:52#11))` by
    (`0r < threshold (:52#11)` by simp[] >>
     RealField.REAL_ASM_ARITH_TAC) >>
  `~f64_is_nan f64_inf` by EVAL_TAC >>
  simp[f64_round_def, f64_round_magnitude_def] >>
  rewrite_tac[f64_inf_def, cj 2 f64_decode_specials] >>
  Cases_on `negative` >>
  simp[binary_ieeeTheory.float_round_def, binary_ieeeTheory.round_def,
       realTheory.real_ge]
QED

(* Frozen reference refinement: denominator is positive, and numerator is
   measured in units of the minimum positive subnormal, 2^-1074. *)
Theorem f64_round_correct:
  0 < denominator ⇒
  fp64_to_float (f64_round negative numerator denominator) =
    float_round roundTiesToEven negative
      (if negative then -(&numerator / (&denominator * 2r pow 1074))
       else &numerator / (&denominator * 2r pow 1074))
Proof
  strip_tac >>
  Cases_on `(2 ** 54 - 1) * 2 ** 2044 * denominator <= numerator`
  >- (irule f64_round_overflow_correct >> simp[]) >>
  `numerator < (2 ** 54 - 1) * 2 ** 2044 * denominator` by decide_tac >>
  `numerator < f64_magnitude 0x7ff0000000000000 * denominator` by
    (irule LESS_TRANS >>
     qexists_tac `(2 ** 54 - 1) * 2 ** 2044 * denominator` >>
     simp[f64_magnitude_endpoints, LT_MULT_RCANCEL]) >>
  qspec_then `63` mp_tac f64_bracket_correct >>
  disch_then (qspecl_then
    [`numerator`, `denominator`, `0`, `0x7ff0000000000000`] mp_tac) >>
  (impl_tac >- simp[f64_magnitude_endpoints]) >>
  pure_rewrite_tac[LET_THM] >> BETA_TAC >> strip_tac >>
  `?k. f64_round_magnitude numerator denominator = (n2w k:word64) /\
       k < 0x7ff0000000000000 /\
       (!j. j < 0x7ff0000000000000 ==>
         abs (&(f64_magnitude k * denominator) - (&numerator:real)) <=
         abs (&(f64_magnitude j * denominator) - &numerator)) /\
       (!j. j < 0x7ff0000000000000 /\
         abs (&(f64_magnitude j * denominator) - (&numerator:real)) <=
         abs (&(f64_magnitude k * denominator) - &numerator) /\
         (EVEN k ==> EVEN j) ==> j = k)` by
    (irule f64_round_magnitude_certificate >>
     simp[f64_magnitude_strict_mono]) >>
  `f64_with_sign F (n2w k) = (n2w k:word64)` by
    (qpat_x_assum `k < _` mp_tac >>
     simp[NoAsms, f64_with_sign_def, f64_code_def, dimword_def]) >>
  `~f64_is_nan (n2w k)` by
    metis_tac[f64_signed_code_not_nan, LESS_IMP_LESS_OR_EQ] >>
  asm_rewrite_tac[f64_round_def, LET_THM] >>
  metis_tac[f64_signed_code_round_certificate]
QED

Theorem f64_sqrt_midpoint_certificate[local]:
  lo + 1 < 0x7ff0000000000000 /\
  f64_magnitude lo * f64_magnitude lo <= target /\
  target < f64_magnitude (lo + 1) * f64_magnitude (lo + 1) /\
  sqrt (&target) / 2r pow 1074 < threshold (:52 # 11) /\
  k = (if 4 * target <
           (f64_magnitude lo + f64_magnitude (lo + 1)) *
           (f64_magnitude lo + f64_magnitude (lo + 1)) \/
           (4 * target =
             (f64_magnitude lo + f64_magnitude (lo + 1)) *
             (f64_magnitude lo + f64_magnitude (lo + 1)) /\ EVEN lo)
       then lo else lo + 1) ==>
  fp64_to_float (n2w k) =
    float_round roundTiesToEven F (sqrt (&target) / 2r pow 1074)
Proof
  strip_tac >>
  qpat_x_assum `k = if _ then _ else _` (mk_asm "selection") >>
  qabbrev_tac `p = 2r pow 1074` >>
  qabbrev_tac `x = sqrt (&target) / p` >>
  qabbrev_tac `v = \c. &(f64_magnitude c) / p` >>
  `0 < p /\ 0 <= x /\ (!c. 0 <= v c)` by
    simp[Abbr `p`, Abbr `x`, Abbr `v`, SQRT_POS_LE, REAL_LE_DIV] >>
  `v lo <= x /\ x < v (lo + 1)` by suspend "bracket" >>
  `k < 0x7ff0000000000000 /\
   abs (v k - x) <= abs (v lo - x) /\
   abs (v k - x) <= abs (v (lo + 1) - x) /\
   (abs (v lo - x) = abs (v (lo + 1) - x) ==> EVEN k)`
    by suspend "midpoint" >>
  `(!j. j < 0x7ff0000000000000 ==>
        abs (v k - x) <= abs (v j - x)) /\
   (!j. j < 0x7ff0000000000000 /\
        abs (v j - x) <= abs (v k - x) /\
        (EVEN k ==> EVEN j) ==> j = k)` by
    (ho_match_mp_tac round_nearest_grid_point >>
     conj_tac >- simp[Abbr `v`, REAL_LT_RDIV, f64_magnitude_strict_mono] >>
     simp[] >> asm "selection" mp_tac >>
     IF_CASES_TAC >> strip_tac >> simp[]) >>
  qpat_x_assum `!j. _ ==> j = k` (mk_asm "unique") >>
  qpat_x_assum `!j. j < _ ==> abs (v k - x) <= _` (mk_asm "minimal") >>
  `v 0 = 0` by simp[NoAsms, Abbr `v`, f64_magnitude_endpoints] >>
  `abs (v k - x) <= x` by
    (asm "minimal" (qspec_then `0` mp_tac) >>
     simp[] >> metis_tac[ABS_REFL]) >>
  `!s c. c < 0x7ff0000000000000 ==>
     float_is_finite (fp64_to_float (f64_with_sign s (n2w c))) /\
     float_to_real (fp64_to_float (f64_with_sign s (n2w c))) =
       (if s then -(v c) else v c)` by
    simp[Abbr `v`, Abbr `p`, f64_decode_finite_value] >>
  `f64_with_sign F (n2w k) = (n2w k:word64)` by
    (qpat_x_assum `k < _` mp_tac >>
     simp[NoAsms, f64_with_sign_def, f64_code_def, dimword_def]) >>
  sym_tac >> irule float_round_nearest_even_certificate >>
  conj_tac >- suspend "unique" >>
  conj_tac >- suspend "zero" >>
  conj_tac >- metis_tac[ABS_REFL] >>
  suspend "closest"
QED

Resume f64_sqrt_midpoint_certificate[bracket]:
  `sqrt (&(f64_magnitude lo) pow 2) <= sqrt (&target)` by
    (irule SQRT_MONO_LE >> gvs[POW_2, REAL_OF_NUM_MUL]) >>
  `sqrt (&target) < sqrt (&(f64_magnitude (lo + 1)) pow 2)` by
    (irule SQRT_MONO_LT >> gvs[POW_2, REAL_OF_NUM_MUL]) >>
  fs[POW_2_SQRT] >>
  ASM_SIMP_TAC bool_ss [Abbr `v`, Abbr `x`, REAL_LE_RDIV_CANCEL, REAL_LT_RDIV]
QED
Resume f64_sqrt_midpoint_certificate[midpoint]:
  `!a b:real. 0 <= a /\ 0 <= b ==>
     (a < b <=> a * a < b * b)` by
    (rpt gen_tac >> strip_tac >> eq_tac
     >- (strip_tac >> irule REAL_LT_MUL2 >> simp[]) >>
     strip_tac >> spose_not_then assume_tac >>
     `b <= a` by realLib.REAL_ASM_ARITH_TAC >>
     `b * b <= a * a` by (irule REAL_LE_MUL2 >> simp[]) >>
     realLib.REAL_ASM_ARITH_TAC) >>
  qabbrev_tac `m = f64_magnitude lo + f64_magnitude (lo + 1)` >>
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
Resume f64_sqrt_midpoint_certificate[squared_comparison]:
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
Resume f64_sqrt_midpoint_certificate[scaled_midpoint]:
  qpat_x_assum `!a b. _` kall_tac >>
  `2 * x = (2 * sqrt (&target)) / p` by
    simp[NoAsms, Abbr `x`, realTheory.real_div, REAL_MUL_ASSOC] >>
  `v lo + v (lo + 1) = &m / p` by
    simp[NoAsms, Abbr `v`, Abbr `m`, REAL_DIV_ADD, REAL_OF_NUM_ADD] >>
  `p <> 0` by metis_tac[REAL_LT_IMP_NE] >>
  ASM_SIMP_TAC bool_ss [REAL_LT_RDIV, REAL_EQ_RDIV_EQ, REAL_DIV_RMUL]
QED
Resume f64_sqrt_midpoint_certificate[unique]:
  gen_tac >> strip_tac >>
  qpat_x_assum `is_closest _ _ _` mp_tac >>
  pure_rewrite_tac[binary_ieeeTheory.is_closest_def, pred_setTheory.IN_APP] >>
  strip_tac >> drule f64_finite_code_cases >> strip_tac >> gvs[] >>
  rename1 `c < 0x7ff0000000000000` >>
  `k <= 0x7ff0000000000000 /\ c <= 0x7ff0000000000000` by simp[] >>
  `EVEN k ==> EVEN c` by metis_tac[f64_decode_even] >>
  `abs ((if s then -(v c) else v c) - x) <= abs (v k - x)` by
    (qpat_x_assum `!b. float_is_finite b ==> _`
       (qspec_then `fp64_to_float (f64_with_sign F (n2w k))` mp_tac) >>
     simp[]) >>
  `0 <= v c` by simp[] >>
  `abs (v c - x) <= abs (v k - x)` by
    (Cases_on `s` >> simp[] >>
     map_every (fn q => qpat_x_assum q mp_tac)
       [`abs _ <= abs _`, `abs (v k - x) <= x`, `0 <= x`, `0 <= v c`] >>
     realLib.REAL_ARITH_TAC) >>
  `c = k` by (asm "unique" irule >> simp[]) >>
  `float_to_real (fp64_to_float (n2w k)) = v k` by metis_tac[] >>
  qpat_x_assum `c = k` SUBST_ALL_TAC >> Cases_on `s` >> simp[] >>
  qpat_x_assum `abs ((if _ then _ else _) - _) <= _` mp_tac >>
  pure_rewrite_tac[COND_CLAUSES] >>
  map_every (fn q => qpat_x_assum q mp_tac)
    [`abs (v k - x) <= x`, `0 <= x`, `0 <= v k`] >>
  realLib.REAL_ARITH_TAC
QED
Resume f64_sqrt_midpoint_certificate[zero]:
  strip_tac >>
  `v k = 0` by
    (gvs[binary_ieeeTheory.float_is_zero_to_real] >> metis_tac[]) >>
  `f64_magnitude k = 0` by
    (qpat_x_assum `v k = 0` mp_tac >>
     simp[Abbr `v`, realTheory.REAL_DIV_ZERO] >>
     metis_tac[realTheory.REAL_LT_IMP_NE]) >>
  `k = 0` by
    (Cases_on `k = 0` >- simp[] >>
     `0 < k /\ k <= 0x7ff0000000000000` by simp[] >>
     drule_all f64_magnitude_strict_mono >> simp[f64_magnitude_endpoints]) >>
  metis_tac[f64_decode_specials]
QED
Resume f64_sqrt_midpoint_certificate[closest]:
  simp[binary_ieeeTheory.is_closest_def, pred_setTheory.IN_APP] >>
  conj_tac >- metis_tac[] >>
  qx_gen_tac `a` >> strip_tac >>
  drule f64_finite_code_cases >> strip_tac >> gvs[] >>
  rename1 `c < 0x7ff0000000000000` >>
  `abs (v k - x) <= abs (v c - x)` by (asm "minimal" irule >> simp[]) >>
  `float_to_real (fp64_to_float (n2w k)) = v k` by metis_tac[] >>
  `0 <= v c` by simp[] >>
  Cases_on `s` >> simp[] >>
  map_every (fn q => qpat_x_assum q mp_tac)
    [`abs (v k - x) <= abs (v c - x)`, `abs (v k - x) <= x`,
     `0 <= x`, `0 <= v c`] >> realLib.REAL_ARITH_TAC
QED
Finalise f64_sqrt_midpoint_certificate

Theorem f64_word_fields[local]:
  !w:word64.
    (fp64_to_float w).Exponent = n2w (f64_exp w) /\
    (fp64_to_float w).Significand = n2w (f64_frac w)
Proof
  gen_tac >> qspec_then `w` strip_assume_tac ranged_word_nchotomy >>
  gvs[dimword_def] >>
  simp[fp64_to_float_def, word_extract_n2w, bitTheory.BITS_THM2,
       f64_exp_def, f64_frac_def, f64_code_def, dimword_def] >>
  qspecl_then [`2048`, `4503599627370496`] mp_tac MOD_MULT_MOD >> simp[]
QED

Theorem f64_decode_sign:
  !w. (fp64_to_float w).Sign = if f64_sign w then 1w else 0w
Proof
  gen_tac >> qspec_then `w` strip_assume_tac ranged_word_nchotomy >>
  gvs[dimword_def] >>
  simp[fp64_to_float_def, word_extract_n2w, bitTheory.BITS_THM2,
       f64_sign_def, dimword_def] >>
  Cases_on `9223372036854775808 <= n`
  >- (`n DIV 9223372036854775808 = 1` by simp[DIV_EQ_X] >> simp[])
  >> simp[LESS_DIV_EQ_ZERO]
QED

Theorem f64_decode_classification:
  !w. (f64_is_nan w <=> float_is_nan (fp64_to_float w)) /\
      (f64_is_inf w <=> float_is_infinite (fp64_to_float w)) /\
      (f64_is_zero w <=> float_is_zero (fp64_to_float w)) /\
      (f64_is_finite w <=> float_is_finite (fp64_to_float w))
Proof
  gen_tac >>
  `f64_exp w < 2048` by
    simp[f64_exp_def, f64_code_def, DIV_LT_X] >>
  `f64_frac w < 4503599627370496` by
    simp[f64_frac_def] >>
  `f64_code w = f64_exp w * 4503599627370496 + f64_frac w` by
    (simp[f64_exp_def, f64_frac_def] >> intLib.COOPER_TAC) >>
  simp[f64_is_nan_def, f64_is_inf_def, f64_is_zero_def, f64_is_finite_def,
       binary_ieeeTheory.float_is_nan_def,
       binary_ieeeTheory.float_is_infinite_def,
       binary_ieeeTheory.float_value_def,
       binary_ieeeTheory.float_is_zero,
       binary_ieeeTheory.float_is_finite_Exponent,
       f64_word_fields, wordsTheory.word_T_def, dimword_def, n2w_11] >>
  Cases_on `f64_exp w = 2047` >> Cases_on `f64_frac w = 0` >> simp[]
QED

Theorem f64_value_units:
  !w. f64_is_finite w ==>
    float_value (fp64_to_float w) =
      Float (real_of_int (f64_signed_units w) / 2r pow 1074)
Proof
  rpt strip_tac >>
  `float_is_finite (fp64_to_float w)` by
    metis_tac[f64_decode_classification] >>
  drule f64_finite_code_cases >> strip_tac >>
  `w = f64_with_sign s (n2w c)` by metis_tac[fp64_to_float_11] >>
  gvs[] >>
  simp[binary_ieeePropsTheory.float_value_eq_float_to_real,
       f64_decode_finite_value] >>
  `c < 9223372036854775808` by simp[] >>
  Cases_on `s` >>
  simp[f64_signed_units_def, f64_units_def, f64_with_sign_def,
       f64_sign_def, f64_code_def, dimword_def, realTheory.neg_rat]
QED

Definition f64_round_directed_def:
  f64_round_directed m negative n d =
    if f64_magnitude 0x7fefffffffffffff * d < n then
      if round_away m negative then 0x7ff0000000000000 else 0x7fefffffffffffff
    else
      let lo = f64_bracket 63 n d 0 0x7ff0000000000000 in
      if round_away m negative ∧ f64_magnitude lo * d < n then lo + 1
      else lo
End

Definition f64_round_mode_def:
  f64_round_mode m negative n d =
    if m = roundTiesToEven then f64_round negative n d
    else f64_with_sign negative (n2w (f64_round_directed m negative n d))
End

Theorem f64_largest_units:
  largest (:52 # 11) = &(f64_magnitude 0x7fefffffffffffff) / 2r pow 1074
Proof
  simp[largest, f64_magnitude_def, UINT_MAX_def, INT_MAX_def, dimword_def] >>
  CONV_TAC RealField.REAL_RAT_REDUCE_CONV
QED

Triviality f64_decode_largest:
  fp64_to_float (f64_with_sign s (n2w 0x7fefffffffffffff)) =
    if s then float_bottom (:52 # 11) else float_top (:52 # 11)
Proof
  Cases_on `s` >>
  simp[float_component_equality, f64_decode_fields, float_bottom_def,
       float_top_def, float_negate_def, word_T_def, UINT_MAX_def, dimword_def]
QED

Triviality f64_round_directed_overflow:
  m ≠ roundTiesToEven ∧
  largest (:52 # 11) < x ∧
  f64_magnitude 0x7fefffffffffffff * d < n ⇒
  fp64_to_float (f64_with_sign s (n2w (f64_round_directed m s n d))) =
    float_round m s (if s then -x else x)
Proof
  strip_tac >>
  `0 < largest (:52 # 11)` by simp[] >>
  `¬(x < -largest (:52 # 11)) ∧ ¬(largest (:52 # 11) < -x) ∧
   -x < -largest (:52 # 11)` by REAL_ASM_ARITH_TAC >>
  Cases_on `m` >> Cases_on `s` >>
  gvs[f64_round_directed_def, round_away_def, f64_decode_largest,
      f64_decode_specials, round_def, float_round_def, real_gt,
      float_is_zero, float_top_def, float_bottom_def, float_negate_def,
      float_plus_infinity_def, float_minus_infinity_def, word_T_def,
      UINT_MAX_def, dimword_def]
QED

Triviality f64_round_directed_grid:
  0 < d ∧ n ≤ f64_magnitude 0x7fefffffffffffff * d ∧
  lo = f64_bracket 63 n d 0 0x7ff0000000000000 ∧
  lo < 0x7ff0000000000000 ∧ f64_magnitude lo * d ≤ n ∧
  n < f64_magnitude (lo + 1) * d ⇒
  ∃k. f64_round_directed m s n d = k ∧ k < 0x7ff0000000000000 ∧
    if round_away m s then
      n ≤ f64_magnitude k * d ∧
      (∀j. j < 0x7ff0000000000000 ∧ n ≤ f64_magnitude j * d ⇒
           f64_magnitude k ≤ f64_magnitude j)
    else
      f64_magnitude k * d ≤ n ∧
      (∀j. j < 0x7ff0000000000000 ∧ f64_magnitude j * d ≤ n ⇒
           f64_magnitude j ≤ f64_magnitude k)
Proof
  strip_tac >>
  `∀a b. b ≤ 0x7ff0000000000000 ∧ a ≤ b ⇒
           f64_magnitude a * d ≤ f64_magnitude b * d` by
    (rpt strip_tac >> Cases_on `a = b` >> simp[LE_MULT_RCANCEL] >>
     metis_tac[LESS_OR_EQ, f64_magnitude_strict_mono]) >>
  `∀a b. b ≤ 0x7ff0000000000000 ∧ a < b ⇒
           f64_magnitude a * d < f64_magnitude b * d` by
    simp[f64_magnitude_strict_mono, LT_MULT_RCANCEL] >>
  Cases_on `round_away m s` >> Cases_on `f64_magnitude lo * d < n` >>
  qpat_x_assum `lo = f64_bracket _ _ _ _ _` (fn th =>
    simp[f64_round_directed_def, LET_THM, GSYM th]) >> gvs[NOT_LESS]
  >- (`lo + 1 < 0x7ff0000000000000` by
        (spose_not_then assume_tac >>
         `lo = 0x7fefffffffffffff` by decide_tac >> gvs[]) >>
      simp[] >> rpt strip_tac >>
      `lo + 1 ≤ j` by
        (spose_not_then assume_tac >>
         `f64_magnitude j * d ≤ f64_magnitude lo * d` by
           (simp[LE_MULT_RCANCEL, LT_MULT_RCANCEL] >> first_x_assum irule >> decide_tac) >>
         decide_tac) >>
      metis_tac[LE_MULT_RCANCEL, LESS_OR_EQ])
  >- (rpt strip_tac >>
      `lo ≤ j` by
        (spose_not_then assume_tac >>
         `f64_magnitude j * d < f64_magnitude lo * d` by
           (simp[LE_MULT_RCANCEL, LT_MULT_RCANCEL] >> first_x_assum irule >> decide_tac) >>
         decide_tac) >>
      metis_tac[LE_MULT_RCANCEL, LESS_OR_EQ]) >>
  rpt strip_tac >>
  `j ≤ lo` by
    (spose_not_then assume_tac >>
     `f64_magnitude (lo + 1) * d ≤ f64_magnitude j * d` by
       (simp[LE_MULT_RCANCEL, LT_MULT_RCANCEL] >> first_x_assum irule >> decide_tac) >>
     decide_tac) >>
  metis_tac[LE_MULT_RCANCEL, LESS_OR_EQ]
QED

Theorem f64_round_mode_correct:
  0 < d ⇒
  fp64_to_float (f64_round_mode m s n d) =
    float_round m s (if s then -(&n / (&d * 2r pow 1074))
                     else &n / (&d * 2r pow 1074))
Proof
  strip_tac >>
  Cases_on `m = roundTiesToEven` >>
  ASM_SIMP_TAC bool_ss [f64_round_mode_def, f64_round_correct] >>
  qabbrev_tac `p = 2r pow 1074` >>
  `0 < p ∧ 0 < (&d:real) ∧ 0 < &d * p` by
    simp[Abbr `p`, REAL_LT_MUL] >>
  qabbrev_tac `x = &n / (&d * p)` >>
  qabbrev_tac `v = λj. &(f64_magnitude j) / p` >>
  `0 ≤ x ∧ ∀j. 0 ≤ v j` by
    ASM_SIMP_TAC bool_ss
      [Abbr `x`, Abbr `v`, REAL_LE_DIV, REAL_POS, REAL_LT_IMP_LE] >>
  `∀j. (v j < x ⇔ f64_magnitude j * d < n) ∧
       (v j ≤ x ⇔ f64_magnitude j * d ≤ n) ∧
       (x ≤ v j ⇔ n ≤ f64_magnitude j * d)` by
    (ASM_SIMP_TAC bool_ss [Abbr `v`, Abbr `x`, GSYM REAL_NOT_LE,
                           positive_scale_order, REAL_OF_NUM_MUL, REAL_LE] >>
     decide_tac) >>
  `v 0x7fefffffffffffff = largest (:52 # 11)` by
    simp[Abbr `v`, Abbr `p`, f64_largest_units] >>
  `(largest (:52 # 11) < x ⇔ f64_magnitude 0x7fefffffffffffff * d < n) ∧
   (x ≤ largest (:52 # 11) ⇔ n ≤ f64_magnitude 0x7fefffffffffffff * d)` by
    metis_tac[] >>
  Cases_on `largest (:52 # 11) < x`
  >- metis_tac[f64_round_directed_overflow] >>
  `n < f64_magnitude 0x7ff0000000000000 * d` by
    (irule LESS_EQ_LESS_TRANS >> qexists_tac `f64_magnitude 0x7fefffffffffffff * d` >>
     simp[LT_MULT_RCANCEL, f64_magnitude_strict_mono] >> metis_tac[REAL_NOT_LT, MULT_COMM]) >>
  qspec_then `63` mp_tac f64_bracket_correct >>
  disch_then (qspecl_then [`n`, `d`, `0`, `0x7ff0000000000000`] mp_tac) >>
  (impl_tac >- simp[f64_magnitude_endpoints]) >>
  simp[LET_THM] >>
  qabbrev_tac `lo = f64_bracket 63 n d 0 0x7ff0000000000000` >>
  strip_tac >>
  `n ≤ f64_magnitude 0x7fefffffffffffff * d` by metis_tac[REAL_NOT_LT] >>
  `∃k. f64_round_directed m s n d = k ∧ k < 0x7ff0000000000000 ∧
    if round_away m s then
      n ≤ f64_magnitude k * d ∧
      (∀j. j < 0x7ff0000000000000 ∧ n ≤ f64_magnitude j * d ⇒
           f64_magnitude k ≤ f64_magnitude j)
    else
      f64_magnitude k * d ≤ n ∧
      (∀j. j < 0x7ff0000000000000 ∧ f64_magnitude j * d ≤ n ⇒
           f64_magnitude j ≤ f64_magnitude k)` by
    (irule f64_round_directed_grid >> simp[] >>
     qexists_tac `lo` >> simp[] >> simp[Abbr `lo`]) >>
  simp[] >>
  `∀i j. v i ≤ v j ⇔ f64_magnitude i ≤ f64_magnitude j` by
    simp[Abbr `v`, REAL_LE_RDIV_CANCEL] >>
  `∀t j. j < 0x7ff0000000000000 ⇒
      float_is_finite (fp64_to_float (f64_with_sign t (n2w j))) ∧
      float_to_real (fp64_to_float (f64_with_sign t (n2w j))) =
        (if t then -v j else v j) ∧
      abs (float_to_real (fp64_to_float (f64_with_sign t (n2w j)))) = v j` by
    (ntac 2 gen_tac >> strip_tac >>
     drule f64_decode_finite_value >>
     disch_then (qspec_then `t` strip_assume_tac) >>
     `float_to_real (fp64_to_float (f64_with_sign t (n2w j))) =
        (if t then -v j else v j)` by
       ASM_SIMP_TAC bool_ss [Abbr `v`, Abbr `p`] >>
     Cases_on `t` >> ASM_SIMP_TAC bool_ss [ABS_NEG, ABS_REFL] >>
     metis_tac[ABS_REFL]) >>
  `x ≤ largest (:52 # 11)` by metis_tac[REAL_NOT_LT] >>
  sym_tac >> irule float_round_directed_certificate >> simp[] >>
  conj_tac
  >- (strip_tac >>
      `k = 0` suffices_by simp[f64_decode_specials] >>
      `v k = 0` by metis_tac[float_is_zero_to_real, ABS_0] >>
      `f64_magnitude k = 0` by
        (fs[Abbr `v`, REAL_DIV_ZERO] >> metis_tac[REAL_LT_IMP_NE]) >>
      Cases_on `k = 0` >> simp[] >>
      `0 < k ∧ k ≤ 0x7ff0000000000000` by decide_tac >>
      drule f64_magnitude_strict_mono >> simp[f64_magnitude_endpoints]) >>
  qexists_tac `v k` >> simp[] >>
  Cases_on `round_away m s` >> gvs[] >>
  rpt strip_tac >>
  drule f64_finite_code_cases >> strip_tac >> gvs[] >> metis_tac[]
QED

Definition f64_sqrt_code_def:
  f64_sqrt_code m target lo =
    let l = f64_magnitude lo;
        midpoint = l + f64_magnitude (lo + 1)
    in if m = roundTiesToEven then
         if 4 * target < midpoint * midpoint ∨
            (4 * target = midpoint * midpoint ∧ EVEN lo) then lo else lo + 1
       else if m = roundTowardPositive ∧ l * l < target then lo + 1 else lo
End

Triviality f64_sqrt_bracket_bounds:
  0 < n ∧ n < 2 ** 2098 ∧ target = n * 2 ** 1074 ∧
  lo = f64_sqrt_bracket 63 target 0 0x7ff0000000000000 ⇒
    f64_magnitude lo * f64_magnitude lo ≤ target ∧
    target < f64_magnitude (lo + 1) * f64_magnitude (lo + 1) ∧
    lo + 1 ≤ 0x6000000000000000
Proof
  strip_tac >>
  map_every (fn term => qpat_x_assum term
    (assume_tac o CONV_RULE (REWR_CONV (GSYM markerTheory.Abbrev_def))))
    [`target = n * 2 ** 1074`, `lo = f64_sqrt_bracket _ _ _ _`] >>
  `target < (2 ** 2098) * 2 ** 1074` by simp[Abbr `target`] >>
  `target < f64_magnitude 0x6000000000000000 *
            f64_magnitude 0x6000000000000000` by
    (qpat_x_assum `target < _` mp_tac >> EVAL_TAC >> decide_tac) >>
  `0 ≤ lo ∧ lo < 0x7ff0000000000000 ∧
   f64_magnitude lo * f64_magnitude lo ≤ target ∧
   target < f64_magnitude (lo + 1) * f64_magnitude (lo + 1)` by
    (irule f64_sqrt_bracket_correct >>
     simp[cj 1 f64_magnitude_endpoints, cj 2 f64_magnitude_endpoints] >>
     reverse conj_tac
     >- (qexists_tac `63` >> simp[Abbr `lo`]) >>
     qpat_x_assum `target < (2 ** 2098) * _` mp_tac >>
     EVAL_TAC >> decide_tac) >>
  ASM_SIMP_TAC bool_ss [] >>
  spose_not_then assume_tac >>
  `f64_magnitude 0x6000000000000000 ≤ f64_magnitude lo` by
    (Cases_on `lo = 0x6000000000000000` >> fs[] >>
     irule LESS_IMP_LESS_OR_EQ >> irule f64_magnitude_strict_mono >>
     decide_tac) >>
  `f64_magnitude 0x6000000000000000 * f64_magnitude 0x6000000000000000 ≤
   f64_magnitude lo * f64_magnitude lo` by
    (irule LESS_MONO_MULT2 >> simp[]) >>
  decide_tac
QED

Triviality f64_sqrt_scaled:
  sqrt (&(n * 2 ** 1074)) / 2r pow 1074 = sqrt (&n / 2r pow 1074)
Proof
  sym_tac >> irule SQRT_POS_UNIQ >>
  simp[REAL_LE_DIV, SQRT_POS_LE, REAL_POW_DIV, SQRT_POW_2] >>
  REWRITE_TAC[POW_2, GSYM REAL_OF_NUM_MUL, GSYM REAL_OF_NUM_POW] >>
  qabbrev_tac `p = 2r pow 1074` >>
  `0 < p` by simp[Abbr `p`] >>
  qpat_x_assum `0 < p` mp_tac >>
  RealField.REAL_FIELD_TAC
QED

Triviality f64_sqrt_real_bracket:
  f64_magnitude lo * f64_magnitude lo ≤ target ∧
  target < f64_magnitude (lo + 1) * f64_magnitude (lo + 1) ∧
  x = sqrt (&target) / 2r pow 1074 ∧
  v = (λj. &(f64_magnitude j) / 2r pow 1074) ⇒
    v lo ≤ x ∧ x < v (lo + 1) ∧ (x = v lo ⇔ f64_magnitude lo * f64_magnitude lo = target)
Proof
  strip_tac >>
  map_every (fn term => qpat_x_assum term SUBST_ALL_TAC)
    [`x = sqrt _ / _`, `v = λj. _`] >>
  `0 < 2r pow 1074` by simp[] >>
  `∀x y. x / 2r pow 1074 = y / 2r pow 1074 ⇔ x = y` by
    ASM_SIMP_TAC bool_ss [real_div, REAL_EQ_RMUL, REAL_INV_EQ_0, REAL_LT_IMP_NE] >>
  ASM_SIMP_TAC bool_ss [REAL_LE_RDIV_CANCEL, GSYM REAL_NOT_LE] >>
  `(&(f64_magnitude lo):real) pow 2 ≤ &target ∧
    (&target:real) < &(f64_magnitude (lo + 1)) pow 2` by ASM_SIMP_TAC bool_ss [POW_2, REAL_OF_NUM_MUL, REAL_LE, REAL_LT] >>
  conj_tac
  >- (`sqrt (&(f64_magnitude lo) pow 2) ≤ sqrt (&target)` by
        (irule SQRT_MONO_LE >> simp[]) >>
      fs[POW_2_SQRT]) >>
  conj_tac
  >- (`sqrt (&target) < sqrt (&(f64_magnitude (lo + 1)) pow 2)` by
        (irule SQRT_MONO_LT >> simp[]) >>
      fs[POW_2_SQRT, REAL_NOT_LE]) >>
  eq_tac >> strip_tac
  >- (`sqrt (&target) pow 2 = &(f64_magnitude lo) pow 2` by simp[] >>
      fs[SQRT_POW_2, POW_2]) >>
  qpat_x_assum `f64_magnitude lo * _ = target` (SUBST1_TAC o SYM) >>
  SIMP_TAC bool_ss [GSYM REAL_OF_NUM_MUL, GSYM POW_2, POW_2_SQRT, REAL_POS]
QED

Triviality f64_sqrt_directed_round:
  m ≠ roundTiesToEven ∧ 0 ≤ x ∧ x ≤ largest (:52 # 11) ∧ lo + 1 < 0x7ff0000000000000 ∧
  &(f64_magnitude lo) / 2r pow 1074 ≤ x ∧ x < &(f64_magnitude (lo + 1)) / 2r pow 1074 ∧
  k = (if m = roundTowardPositive ∧ &(f64_magnitude lo) / 2r pow 1074 < x
       then lo + 1 else lo) ⇒
  fp64_to_float (f64_with_sign F (n2w k)) = float_round m F x
Proof
  strip_tac >>
  qabbrev_tac `p = 2r pow 1074` >>
  qabbrev_tac `v = λj. &(f64_magnitude j) / p` >>
  `v lo ≤ x ∧ x < v (lo + 1) ∧
   k = (if m = roundTowardPositive ∧ v lo < x then lo + 1 else lo)` by
     ASM_SIMP_TAC bool_ss [Abbr `v`, Abbr `p`] >>
  `0 < p` by simp[Abbr `p`] >>
  `∀i j. i ≤ j ∧ j < 0x7ff0000000000000 ⇒ v i ≤ v j` by
    (rpt strip_tac >> ASM_SIMP_TAC bool_ss [Abbr `v`, REAL_LE_RDIV_CANCEL, REAL_LE] >>
     Cases_on `i = j` >> simp[] >>
     metis_tac[f64_magnitude_strict_mono, LESS_OR_EQ]) >>
  `k < 0x7ff0000000000000` by (Cases_on `m = roundTowardPositive ∧ v lo < x` >> gvs[]) >>
  `float_is_finite (fp64_to_float (f64_with_sign F (n2w k))) ∧
   float_to_real (fp64_to_float (f64_with_sign F (n2w k))) = v k` by
    (drule f64_decode_finite_value >> simp[Abbr `v`, Abbr `p`]) >>
  `∀j t. j < 0x7ff0000000000000 ⇒
    abs (float_to_real (fp64_to_float (f64_with_sign t (n2w j)))) = v j` by
    (rpt strip_tac >> drule f64_decode_finite_value >>
     disch_then (qspec_then `t` strip_assume_tac) >>
     `float_to_real (fp64_to_float (f64_with_sign t (n2w j))) =
        (if t then -v j else v j)` by
       ASM_SIMP_TAC bool_ss [Abbr `v`, Abbr `p`] >>
     `0 ≤ v j` by ASM_SIMP_TAC bool_ss [Abbr `v`, REAL_LE_DIV, REAL_POS, REAL_LT_IMP_LE] >>
     Cases_on `t` >> ASM_SIMP_TAC bool_ss [ABS_NEG, iffRL ABS_REFL]) >>
  sym_tac >> irule (SIMP_RULE bool_ss [COND_CLAUSES]
    (Q.INST [`negative` |-> `F`] float_round_directed_certificate)) >>
  ASM_SIMP_TAC bool_ss [round_away_def, COND_CLAUSES] >>
  conj_tac
  >- (strip_tac >>
      `f64_is_zero (f64_with_sign F (n2w k))` by metis_tac[f64_decode_classification] >>
      `k < 9223372036854775808 ∧ k < dimword(:64)` by
        (rewrite_tac[EVAL ``dimword(:64)``] >> decide_tac) >>
      `k = 0` by
        fs[f64_is_zero_def, f64_with_sign_def, f64_code_def, dimword_def, LESS_MOD] >>
      `(if m = roundTowardPositive ∧ v lo < x then lo + 1 else lo) = 0` by metis_tac[] >>
      ASM_SIMP_TAC bool_ss [f64_decode_specials]) >>
  `0 ≤ v k` by ASM_SIMP_TAC bool_ss [Abbr `v`, REAL_LE_DIV, REAL_POS, REAL_LT_IMP_LE] >>
  `0 ≤ v (if m = roundTowardPositive ∧ v lo < x then lo + 1 else lo)` by metis_tac[] >>
  ASM_REWRITE_TAC[] >>
  Cases_on `m = roundTowardPositive`
  >- (Cases_on `v lo < x` >> ASM_SIMP_TAC bool_ss [REAL_LT_IMP_LE] >>
      rpt strip_tac
      >- (drule f64_finite_code_cases >> strip_tac >>
          rename1 `j < 0x7ff0000000000000` >>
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
  rpt strip_tac >> drule f64_finite_code_cases >> strip_tac >>
  rename1 `j < 0x7ff0000000000000` >>
  `abs (float_to_real z) = v j` by metis_tac[] >>
  `j ≤ lo` by
    (spose_not_then assume_tac >>
     `v (lo + 1) ≤ v j` by
       (qpat_x_assum `∀i j. i ≤ j ∧ j < _ ⇒ v i ≤ v j` irule >> decide_tac) >>
     metis_tac[REAL_LET_TRANS, REAL_NOT_LE]) >>
  ASM_REWRITE_TAC[] >>
  qpat_x_assum `∀i j. i ≤ j ∧ j < _ ⇒ v i ≤ v j` irule >> decide_tac
QED

Theorem f64_sqrt_round_correct:
  0 < n ∧ n < 2 ** 2098 ∧ target = n * 2 ** 1074 ∧
  lo = f64_sqrt_bracket 63 target 0 0x7ff0000000000000 ∧
  f = fp64_to_float (n2w (f64_sqrt_code m target lo)) ∧
  x = sqrt (&n / 2r pow 1074) ⇒
    f = float_round m F x ∧ float_is_finite f ∧
    (float_to_real f = x ⇔ f64_magnitude lo * f64_magnitude lo = target) ∧
    x ≤ largest (:52 # 11) ∧ 2r pow 52 / 2r pow 1074 ≤ x
Proof
  strip_tac >>
  map_every (fn term => qpat_x_assum term SUBST_ALL_TAC)
    [`x = sqrt _`, `f = fp64_to_float _`, `lo = f64_sqrt_bracket _ _ _ _`,
     `target = n * 2 ** 1074`] >>
  qabbrev_tac `target = n * 2 ** 1074` >>
  qabbrev_tac `lo = f64_sqrt_bracket 63 target 0 0x7ff0000000000000` >>
  qabbrev_tac `k = f64_sqrt_code m target lo` >>
  qabbrev_tac `p = 2r pow 1074` >>
  qabbrev_tac `x = sqrt (&target) / p` >>
  qabbrev_tac `v = λj. &(f64_magnitude j) / p` >>
  `sqrt (&n / p) = x` by metis_tac[f64_sqrt_scaled, Abbr `p`, Abbr `target`, Abbr `x`] >>
  ASM_REWRITE_TAC[] >>
  `0 < p ∧ 0 ≤ x` by simp[Abbr `p`, Abbr `x`, SQRT_POS_LE, REAL_LE_DIV] >>
  `f64_magnitude lo * f64_magnitude lo ≤ target ∧
   target < f64_magnitude (lo + 1) * f64_magnitude (lo + 1) ∧
   lo + 1 ≤ 0x6000000000000000` by
    (mp_tac (Q.INST [`n` |-> `n`, `target` |-> `target`, `lo` |-> `lo`]
       f64_sqrt_bracket_bounds) >>
     ASM_SIMP_TAC bool_ss [Abbr `target`, Abbr `lo`]) >>
  `v lo ≤ x ∧ x < v (lo + 1) ∧ (x = v lo ⇔ f64_magnitude lo * f64_magnitude lo = target)` by
    (irule f64_sqrt_real_bracket >>
     ASM_SIMP_TAC bool_ss [Abbr `v`, Abbr `x`, Abbr `p`]) >>
  `v (lo + 1) ≤ largest (:52 # 11)` by
    (ASM_SIMP_TAC bool_ss [f64_largest_units, Abbr `v`, GSYM (Abbr `p`),
      REAL_LE_RDIV_CANCEL, REAL_LE] >>
     irule LESS_IMP_LESS_OR_EQ >> irule f64_magnitude_strict_mono >> decide_tac) >>
  `x ≤ largest (:52 # 11) ∧ x < threshold (:52 # 11)` by
    metis_tac[REAL_LT_IMP_LE, REAL_LTE_TRANS, REAL_LET_TRANS, largest_lt_threshold] >>
  `(2r pow 52) pow 2 ≤ &target` by
    (ASM_SIMP_TAC bool_ss [Abbr `target`, REAL_OF_NUM_POW, REAL_LE] >>
     EVAL_TAC >> decide_tac) >>
  `2r pow 52 / p ≤ x` by
    (ASM_SIMP_TAC bool_ss [Abbr `x`, REAL_LE_RDIV_CANCEL] >>
     irule (SIMP_RULE bool_ss [POW_2_SQRT, POW_POS, REAL_POS]
       (Q.SPECL [`(2r pow 52) pow 2`, `&target`] SQRT_MONO_LE)) >>
     ASM_SIMP_TAC bool_ss [POW_POS, REAL_POS]) >>
  `lo + 1 < 0x7ff0000000000000` by decide_tac >>
  `k < 0x7ff0000000000000` by (rw[Abbr `k`, f64_sqrt_code_def] >> decide_tac) >>
  `f64_with_sign F (n2w k) = (n2w k : word64)` by
    (`k < 9223372036854775808 ∧ k < dimword(:64)` by
       (rewrite_tac[EVAL ``dimword(:64)``] >> decide_tac) >>
     simp[f64_with_sign_def, f64_code_def, dimword_def, LESS_MOD]) >>
  `float_is_finite (fp64_to_float (n2w k)) ∧ float_to_real (fp64_to_float (n2w k)) = v k` by
    (drule f64_decode_finite_value >>
     disch_then (qspec_then `F` mp_tac) >>
     ASM_SIMP_TAC bool_ss [Abbr `v`, Abbr `p`]) >>
  `fp64_to_float (n2w k) = float_round m F x` by
    (Cases_on `m = roundTiesToEven`
     >- (mp_tac (Q.INST [`k` |-> `k`, `lo` |-> `lo`, `target` |-> `target`]
           f64_sqrt_midpoint_certificate) >>
         ASM_SIMP_TAC bool_ss [Abbr `k`, f64_sqrt_code_def, LET_THM,
           GSYM (Abbr `p`), GSYM (Abbr `x`)]) >>
     `f64_magnitude lo * f64_magnitude lo < target ⇔ v lo < (x:real)` by
       (Cases_on `f64_magnitude lo * f64_magnitude lo = target`
        >- (`(x:real) = v lo` by metis_tac[] >> simp[REAL_LT_REFL]) >>
        `f64_magnitude lo * f64_magnitude lo < target` by decide_tac >>
        `(x:real) ≠ v lo` by metis_tac[] >>
        ASM_REWRITE_TAC[] >>
        qpat_x_assum `v lo ≤ (x:real)` mp_tac >>
        qpat_x_assum `(x:real) ≠ v lo` mp_tac >> REAL_ARITH_TAC) >>
     mp_tac (Q.INST [`k` |-> `k`, `lo` |-> `lo`, `m` |-> `m`, `x` |-> `x`]
       f64_sqrt_directed_round) >>
     ASM_SIMP_TAC bool_ss [GSYM (Abbr `p`), GSYM (Abbr `v`),
       Abbr `k`, f64_sqrt_code_def, LET_THM] >>
     RULE_ASSUM_TAC (CONV_RULE (DEPTH_CONV BETA_CONV)) >> simp[]) >>
  `(float_to_real (fp64_to_float (n2w k)) = x ⇔ f64_magnitude lo * f64_magnitude lo = target)` suffices_by
    metis_tac[Abbr `p`] >>
  eq_tac
  >- (strip_tac >>
      `k = lo ∨ k = lo + 1` by (simp[Abbr `k`, f64_sqrt_code_def] >> metis_tac[]) >>
      metis_tac[REAL_LT_IMP_NE]) >>
  strip_tac >>
  `f64_magnitude lo < f64_magnitude (lo + 1)` by
    (irule f64_magnitude_strict_mono >> decide_tac) >>
  `(2 * f64_magnitude lo) * (2 * f64_magnitude lo) <
    (f64_magnitude lo + f64_magnitude (lo + 1)) *
    (f64_magnitude lo + f64_magnitude (lo + 1))` by
    (irule LESS_EQ_LESS_TRANS >>
     qexists_tac `(f64_magnitude lo + f64_magnitude (lo + 1)) * (2 * f64_magnitude lo)` >>
     conj_tac >- (simp[LT_MULT_LCANCEL] >> decide_tac) >>
     irule LESS_MONO_MULT >> decide_tac) >>
  `4 * target < (f64_magnitude lo + f64_magnitude (lo + 1)) *
    (f64_magnitude lo + f64_magnitude (lo + 1))` by
    (qpat_x_assum `f64_magnitude lo * f64_magnitude lo = target` (SUBST1_TAC o SYM) >>
     qpat_x_assum `(2 * f64_magnitude lo) * _ < _` mp_tac >>
     SIMP_TAC bool_ss [AC MULT_ASSOC MULT_COMM, EVAL ``2n * 2``]) >>
  `k = lo` by (simp[Abbr `k`, f64_sqrt_code_def] >> decide_tac) >>
  metis_tac[]
QED

val _ = List.app cv_auto_trans
  [f64_sign_def, f64_code_def, f64_exp_def, f64_frac_def,
   f64_nan_def, f64_inf_def, f64_is_nan_def, f64_is_inf_def,
   f64_is_zero_def, f64_is_finite_def, f64_with_sign_def,
   f64_magnitude_def, f64_units_def, f64_signed_units_def,
   f64_bracket_def, f64_round_magnitude_def, f64_round_def,
   round_away_def, f64_sqrt_bracket_def,
   f64_round_directed_def, f64_round_mode_def, f64_sqrt_code_def];
