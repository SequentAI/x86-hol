(* Adapted from SequentAI/impcore-hol, js/jsFloatScript.sml and
   js/jsFloatRoundProofScript.sml at 24102f3967c17d5c679297804a485241596f2a9d. *)
Theory binary64RoundProof
Ancestors
  binary_ieee binary_ieeeProps real arithmetic
Libs
  realLib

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
