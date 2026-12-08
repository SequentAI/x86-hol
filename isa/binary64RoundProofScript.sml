(* Adapted from SequentAI/impcore-hol, js/jsFloatScript.sml and
   js/jsFloatRoundProofScript.sml at 24102f3967c17d5c679297804a485241596f2a9d. *)
Theory binary64RoundProof
Ancestors
  binary_ieee binary_ieeeProps real arithmetic intreal integer pair
Libs
  realLib wordsLib

Theorem float_round_nearest_even_certificate:
  abs x < threshold (:'t # 'w) /\
  is_closest float_is_finite x (y:('t,'w) float) /\
  (!a : ('t,'w) float. is_closest float_is_finite x a /\
       (~word_lsb y.Significand ==> ~word_lsb a.Significand) ==>
       float_to_real a = float_to_real y) /\
  (float_is_zero y ==>
     y = (if negative then float_minus_zero (:'t # 'w)
          else float_plus_zero (:'t # 'w))) ==>
  float_round roundTiesToEven negative x = y
Proof
  strip_tac >>
  qmatch_asmsub_abbrev_tac `abs x < t` >>
  `~(x <= -t) /\ ~(x >= t)` by
    (fs[realTheory.ABS_BOUNDS_LT, realTheory.real_ge,
        realTheory.REAL_NOT_LE]) >>
  simp[float_round_def, round_def] >>
  qmatch_goalsub_abbrev_tac `float_is_zero c` >>
  `is_closest float_is_finite x c /\
   (!b : ('t,'w) float. is_closest float_is_finite x b /\
        ~word_lsb b.Significand ==> ~word_lsb c.Significand)` by
    (simp[Abbr `c`, closest_such_def] >>
     SELECT_ELIM_TAC >>
     conj_tac >- simp[is_closestP_finite_float_exists] >>
     metis_tac[]) >>
  `float_to_real c = float_to_real y` by metis_tac[] >>
  fs[float_to_real_eq] >>
  Cases_on `float_is_zero c` >> gvs[]
QED

Theorem round_distance_strict[local]:
  (!a b x:real. a < b /\ b <= x ==>
     abs (b - x) < abs (a - x)) /\
  (!a b x:real. x <= a /\ a < b ==>
     abs (a - x) < abs (b - x))
Proof
  rpt strip_tac >> rw[abs] >> RealField.REAL_ASM_ARITH_TAC
QED

(* A nearest point on an ordered grid must be a bracketing endpoint.
   The upper endpoint may instead be the non-finite sentinel. *)
Theorem round_nearest_grid_point:
  (!a b. a < b /\ b <= limit ==> grid a < grid b) /\
  lo < limit /\ grid lo <= x /\ x < grid (lo + 1) /\
  k < limit /\ (k = lo \/ k = lo + 1) /\
  abs (grid k - x) <= abs (grid lo - x) /\
  (lo + 1 < limit ==> abs (grid k - x) <= abs (grid (lo + 1) - x)) /\
  (lo + 1 < limit /\ abs (grid lo - x) = abs (grid (lo + 1) - x)
   ==> EVEN k) ==>
  (!j. j < limit ==> abs (grid k - x) <= abs (grid j - x)) /\
  (!j. j < limit /\ abs (grid j - x) <= abs (grid k - x) /\
       (EVEN k ==> EVEN j) ==> j = k)
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `!j. j < lo ==> abs (grid lo - x) < abs (grid j - x)` by
    (metis_tac[round_distance_strict, LESS_IMP_LESS_OR_EQ]) >>
  `!j. lo + 1 < j /\ j < limit ==>
       abs (grid (lo + 1) - x) < abs (grid j - x)` by
    (metis_tac[round_distance_strict, LESS_IMP_LESS_OR_EQ, REAL_LT_IMP_LE]) >>
  conj_tac
  >- (rpt strip_tac >>
      Cases_on `j < lo` >- (metis_tac[REAL_LE_TRANS, REAL_LT_IMP_LE, REAL_LET_TRANS, REAL_NOT_LT]) >>
      Cases_on `j = lo` >- gvs[] >>
      `lo + 1 < limit` by decide_tac >>
      Cases_on `j = lo + 1` >- metis_tac[] >>
      `lo + 1 < j` by decide_tac >>
      metis_tac[REAL_LE_TRANS, REAL_LT_IMP_LE, REAL_LET_TRANS, REAL_NOT_LT]) >>
  rpt strip_tac >>
  Cases_on `j < lo` >- (metis_tac[REAL_LE_TRANS, REAL_LT_IMP_LE, REAL_LET_TRANS, REAL_NOT_LT]) >>
  Cases_on `lo + 1 < j`
  >- (`lo + 1 < limit` by decide_tac >> metis_tac[REAL_LE_TRANS, REAL_LT_IMP_LE, REAL_LET_TRANS, REAL_NOT_LT]) >>
  `j <> lo ==> j = lo + 1` by decide_tac >>
  Cases_on `j = k` >- simp[] >>
  `lo + 1 < limit` by decide_tac >>
  `abs (grid lo - x) = abs (grid (lo + 1) - x)` by
    (Cases_on `j = lo` >> Cases_on `k = lo` >> gvs[] >>
     metis_tac[REAL_LE_ANTISYM]) >>
  `EVEN k /\ EVEN j` by metis_tac[] >>
  Cases_on `j = lo` >> Cases_on `k = lo` >> gvs[EVEN_ADD]
QED

Theorem round_distance_scale:
  !a n d p:real. 0 < d /\ 0 < p ==>
    abs (a / p - n / (d * p)) = abs (a * d - n) / (d * p)
Proof
  rpt strip_tac >>
  `a / p - n / (d * p) = (a * d - n) / (d * p)` by
    (map_every (fn q => qpat_x_assum q mp_tac) [`0 < d`, `0 < p`] >>
     RealField.REAL_FIELD_TAC) >>
  `abs d = d /\ abs p = p` by
    (metis_tac[realTheory.ABS_REFL, realTheory.REAL_LT_IMP_LE]) >>
  simp[realTheory.REAL_ABS_DIV, realTheory.ABS_MUL]
QED

Theorem float_round_closest_directed[local]:
  (round m x = closest s x) ∧
  y IN s ∧
  (∀z. z IN s ∧ float_to_real z ≠ float_to_real y ⇒
       abs (float_to_real y - x) < abs (float_to_real z - x)) ∧
  (float_is_zero y ⇒
   y = if negative then float_minus_zero (:'t # 'w)
       else float_plus_zero (:'t # 'w)) ⇒
  float_round m negative x = (y:('t,'w) float)
Proof
  strip_tac >>
  `is_closest s x y` by
    (simp[is_closest_def] >> rpt strip_tac >>
     Cases_on `float_to_real b = float_to_real y` >> simp[] >>
     metis_tac[REAL_LT_IMP_LE]) >>
  qabbrev_tac `z = closest s x` >>
  `is_closest s x z` by
    (simp[Abbr `z`, closest_def, closest_such_def] >>
     SELECT_ELIM_TAC >> metis_tac[]) >>
  `float_to_real z = float_to_real y` by
    (unabbrev_all_tac >>
     fs[is_closest_def] >> metis_tac[REAL_NOT_LE]) >>
  fs[float_to_real_eq, float_round_def] >> rw[] >> gvs[]
QED

Definition round_away_def:
  round_away m negative ⇔
    if negative then m = roundTowardNegative else m = roundTowardPositive
End

Theorem float_round_directed_certificate:
  m ≠ roundTiesToEven ∧ 0 ≤ x ∧ x ≤ largest (:'t # 'w) ∧
  float_is_finite (y:('t,'w) float) ∧ 0 ≤ v ∧
  float_to_real y = (if negative then -v else v) ∧
  (float_is_zero y ⇒
   y = if negative then float_minus_zero (:'t # 'w)
       else float_plus_zero (:'t # 'w)) ∧
  (if round_away m negative then
     x ≤ v ∧
     (∀z:('t,'w) float. float_is_finite z ∧ x ≤ abs (float_to_real z) ⇒
          v ≤ abs (float_to_real z))
   else
     v ≤ x ∧
     (∀z:('t,'w) float. float_is_finite z ∧ abs (float_to_real z) ≤ x ⇒
          abs (float_to_real z) ≤ v)) ⇒
  float_round m negative (if negative then -x else x) = y
Proof
  strip_tac >>
  Cases_on `m` >> Cases_on `negative` >> gvs[round_away_def] >>
  irule float_round_closest_directed >>
  `¬(x < -largest (:'t # 'w)) ∧ ¬(-x < -largest (:'t # 'w)) ∧
   ¬(largest (:'t # 'w) < -x) ∧ ¬(largest (:'t # 'w) < x)` by
    (map_every mp_tac [ASSUME ``0r ≤ x``,
                       ASSUME ``x ≤ largest (:'t # 'w)``] >>
     realLib.REAL_ARITH_TAC) >>
  simp[Once round_def, real_gt] >>
  qmatch_goalsub_abbrev_tac `closest candidates _` >>
  qexists_tac `candidates` >>
  simp[Abbr `candidates`, pred_setTheory.IN_APP] >>
  qpat_x_assum `∀z. _ ⇒ _` (fn th =>
    rpt strip_tac >> mp_tac (Q.SPEC `z` th)) >>
  gvs[] >> realLib.REAL_ASM_ARITH_TAC
QED

Definition round_candidates_def[nocompute]:
  round_candidates m x : ('t,'w) float set =
    {f | float_is_finite f ∧
         (case m of
           roundTiesToEven => T
         | roundTowardZero => abs (float_to_real f) ≤ abs x
         | roundTowardPositive => x ≤ float_to_real f
         | roundTowardNegative => float_to_real f ≤ x)}
End

Theorem round_inside_choice:
  (if m = roundTiesToEven then abs x < threshold (:'t # 'w)
   else abs x ≤ largest (:'t # 'w)) ∧
  (round_candidates m x : ('t,'w) float set) ≠ {} ⇒
  is_closest (round_candidates m x) x (round m x : ('t,'w) float) ∧
  (m = roundTiesToEven ⇒
   ∀b:('t,'w) float. is_closest (round_candidates m x) x b ∧
      ¬word_lsb b.Significand ⇒
      ¬word_lsb (round m x : ('t,'w) float).Significand)
Proof
  strip_tac >>
  Cases_on `m = roundTiesToEven`
  >- (gvs[] >>
      `round_candidates roundTiesToEven x = (float_is_finite : ('t,'w) float set)` by
        simp[round_candidates_def, pred_setTheory.EXTENSION, pred_setTheory.IN_APP] >>
      `¬(x ≤ -threshold (:'t # 'w)) ∧ ¬(threshold (:'t # 'w) ≤ x)` by
        (qpat_x_assum `abs x < _` mp_tac >> realLib.REAL_ARITH_TAC) >>
      ASM_SIMP_TAC bool_ss [round_def, TypeBase.case_def_of ``:rounding``,
                            LET_THM, real_ge, closest_such_def] >>
      SELECT_ELIM_TAC >> simp[is_closestP_finite_float_exists]) >>
  `¬(x < -largest (:'t # 'w)) ∧ ¬(largest (:'t # 'w) < x)` by
    (gvs[] >> qpat_x_assum `abs x ≤ _` mp_tac >> realLib.REAL_ARITH_TAC) >>
  `(round m x : ('t,'w) float) = closest (round_candidates m x) x` by
    (Cases_on `m` >>
     gvs[Once round_def, round_candidates_def, LET_THM, real_gt, real_ge]) >>
  simp[] >>
  qabbrev_tac `c = round_candidates m x : ('t,'w) float set` >>
  simp[closest_def, closest_such_def] >>
  SELECT_ELIM_TAC >> metis_tac[is_closest_exists]
QED

Theorem positive_scale_order:
  0 < (d:real) ∧ 0 < p ⇒
  (a / p ≤ b / (d * p) ⇔ a * d ≤ b) ∧
  (b / (d * p) ≤ a / p ⇔ b ≤ a * d)
Proof
  strip_tac >>
  `a / p = (a * d) / (d * p)` by
    (map_every (fn q => qpat_x_assum q mp_tac) [`0 < p`, `0 < d`] >>
     RealField.REAL_FIELD_TAC) >>
  asm_simp_tac bool_ss [REAL_LE_RDIV_CANCEL, REAL_LT_MUL]
QED

Theorem closest_tie:
  is_closest s x y ∧ z IN s ∧
  abs (float_to_real z - x) = abs (float_to_real y - x) ⇒
  is_closest s x z
Proof
  simp[is_closest_def, pred_setTheory.IN_APP] >> metis_tac[]
QED

Theorem scaled_midpoint:
  0 < (d:real) ∧ 0 < p ⇒
  (2 * (n / (d * p)) < lo / (2 * p) + hi / p ⇔ 4 * n < (lo + 2 * hi) * d)
Proof
  strip_tac >>
  `2 * (n / (d * p)) = (4 * n) / (d * (2 * p)) ∧
   lo / (2 * p) + hi / p = (lo + 2 * hi) / (2 * p)` by
    (map_every (fn q => qpat_x_assum q mp_tac) [`0 < p`, `0 < d`] >>
     RealField.REAL_FIELD_TAC) >>
  ASM_SIMP_TAC bool_ss [GSYM REAL_NOT_LE, positive_scale_order, REAL_LT_MUL, REAL_ARITH ``0r < 2``]
QED

Theorem scaled_half:
  0 < (d:real) ∧ 0 < p ⇒
  (n / (d * p) ≤ lo / (2 * p) ⇔ 2 * n ≤ lo * d)
Proof
  strip_tac >>
  `n / (d * p) = (2 * n) / (d * (2 * p))` by
    (map_every (fn q => qpat_x_assum q mp_tac) [`0 < p`, `0 < d`] >>
     RealField.REAL_FIELD_TAC) >>
  ASM_SIMP_TAC bool_ss [positive_scale_order, REAL_LT_MUL, REAL_ARITH ``0r < 2``]
QED

Theorem scale_eq:
  0 < (d:real) ∧ 0 < p ⇒
  (a / p = b / (d * p) ⇔ a * d = b)
Proof
  strip_tac >>
  `a / p * (d * p) = a * d` by
    (qpat_x_assum `0 < p` mp_tac >> RealField.REAL_FIELD_TAC) >>
  ASM_SIMP_TAC bool_ss [REAL_EQ_RDIV_EQ, REAL_LT_MUL]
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

Theorem signed_integral_units:
  (if (z:int) < 0 then -(&Num (ABS z) / p) else &Num (ABS z) / p) =
  real_of_int z / p
Proof
  `&(Num (ABS z)) = ABS z` by simp[INT_ABS_POS, INT_OF_NUM] >>
  Cases_on `z < 0` >> ASM_SIMP_TAC bool_ss
    [neg_rat, GSYM real_of_int_neg, GSYM real_of_int_num, INT_ABS] >>
  simp[]
QED

Triviality fma_sign:
  ∀a b c:word1.
    ((a ?? b = c) ⇔ (a ≠ b) = (c = 1w)) ∧ ((a ?? b = 1w) ⇔ a ≠ b)
Proof
  WORD_DECIDE_TAC
QED

Theorem float_mul_add_finite_units:
  0 < (d:num) ∧
  float_value a = Float (real_of_int x / &d) ∧
  float_value b = Float (real_of_int y / &d) ∧
  float_value c = Float (real_of_int z / &d) ∧
  sum_units = x * y + z * &d ∧
  negative = (if sum_units = 0 then
    if (float_is_zero a ∨ float_is_zero b) ∧ float_is_zero c ∧
       (a.Sign ≠ b.Sign) = (c.Sign = 1w)
    then a.Sign ≠ b.Sign else m = roundTowardNegative
    else sum_units < 0) ⇒
  float_mul_add m a b c =
    float_round_with_flags m negative
      (if negative then -(&Num (ABS sum_units) / (&d * &d))
       else &Num (ABS sum_units) / (&d * &d))
Proof
  strip_tac >>
  `float_to_real a = real_of_int x / &d ∧
   float_to_real b = real_of_int y / &d ∧
   float_to_real c = real_of_int z / &d` by
    metis_tac[float_value_float_to_real] >>
  qabbrev_tac `denom = (&d:real)` >>
  `0 < denom ∧ 0 < denom * denom` by simp[Abbr `denom`, REAL_LT_MUL] >>
  `float_to_real a * float_to_real b + float_to_real c =
   real_of_int sum_units / (denom * denom)` by
    (ASM_REWRITE_TAC [real_of_int_add, real_of_int_mul, real_of_int_num] >>
     qpat_x_assum `0 < denom` mp_tac >>
     SIMP_TAC bool_ss [GSYM (Abbr `denom`)] >> RealField.REAL_FIELD_TAC) >>
  `(real_of_int sum_units / (denom * denom) = 0 ⇔ sum_units = 0) ∧
   (real_of_int sum_units / (denom * denom) < 0 ⇔ sum_units < 0)` by
    ASM_SIMP_TAC bool_ss [REAL_EQ_LDIV_EQ, REAL_LT_LDIV_EQ, REAL_MUL_LZERO,
      GSYM (Q.INST [`n` |-> `0n`] real_of_int_num), real_of_int_11, real_of_int_lt] >>
  qpat_x_assum `sum_units = _` kall_tac >>
  ASM_SIMP_TAC bool_ss [float_mul_add_def, LET_THM, float_is_nan_def,
    float_is_infinite_def, TypeBase.case_def_of ``:float_value``,
    REAL_ENTIRE, GSYM float_is_zero_to_real, fma_sign] >>
  Cases_on `sum_units = 0` >>
  ASM_SIMP_TAC bool_ss [signed_integral_units, REAL_LT_REFL, INT_LT_REFL, REAL_DIV_LZERO,
    real_of_int_num, INT_ABS_NUM, NUM_OF_INT, REAL_NEG_0, COND_ID, COND_CLAUSES]
QED

Triviality signed_float_zero:
  (float_is_zero (float_plus_zero (:'t # 'w)) ∧
   float_is_zero (float_minus_zero (:'t # 'w))) ∧
  (float_value (float_plus_zero (:'t # 'w)) = Float 0 ∧
   float_value (float_minus_zero (:'t # 'w)) = Float 0) ∧
  (¬float_is_infinite (float_plus_zero (:'t # 'w)) ∧
   ¬float_is_infinite (float_minus_zero (:'t # 'w))) ∧
  ((float_plus_zero (:'t # 'w)).Exponent = 0w ∧
   (float_minus_zero (:'t # 'w)).Exponent = 0w)
Proof
  simp[float_is_zero_float_value_EQ0, float_value_eq_float_to_real,
       float_is_infinite_def, float_minus_zero_def, float_plus_zero_def, float_negate_def]
QED

Theorem float_round_change_zero_sign:
  float_round_with_flags m s r : flags # ('t,'w) float =
    (FST (float_round_with_flags m t r : flags # ('t,'w) float),
     if float_is_zero (SND (float_round_with_flags m t r : flags # ('t,'w) float)) then
       if s then float_minus_zero (:'t # 'w) else float_plus_zero (:'t # 'w)
     else SND (float_round_with_flags m t r))
Proof
  SIMP_TAC bool_ss [float_round_with_flags_def, float_round_def, LET_THM,
                    pairTheory.FST, pairTheory.SND] >>
  Cases_on `s` >> Cases_on `t` >>
  Cases_on `float_is_zero (round m r : ('t,'w) float)` >>
  Cases_on `float_is_zero (round m r : ('t,'w + 1) float)` >>
  ASM_SIMP_TAC bool_ss [signed_float_zero]
QED
