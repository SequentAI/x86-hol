Theory binaryFloatRoundProof
Ancestors arithmetic binary80 binaryFloatGrid binaryFloatRound binary64RoundProof x86Fp
          words real real_arith binary_ieee binary_ieeeProps
Libs realLib wordsLib

Definition float_grid_value_def[nocompute]:
  float_grid_value negative k : ('f,'e) float =
    <|Sign := (if negative then 1w else 0w);
      Exponent := n2w (k DIV dimword (:'f));
      Significand := n2w (k MOD dimword (:'f))|>
End

Theorem float_grid_value_fields:
  k ≤ float_grid_limit (dimindex (:'f)) (dimindex (:'e)) ⇒
    w2n (float_grid_value s k : ('f,'e) float).Exponent = k DIV dimword (:'f) ∧
    w2n (float_grid_value s k : ('f,'e) float).Significand = k MOD dimword (:'f) ∧
    (float_grid_value s k : ('f,'e) float).Sign = if s then 1w else 0w
Proof
  strip_tac >>
  `k < dimword (:'e) * dimword (:'f)` by
    (irule LESS_EQ_LESS_TRANS >> qexists_tac `float_grid_limit (dimindex (:'f)) (dimindex (:'e))` >>
     simp[float_grid_limit_def, dimword_def, SUB_RIGHT_LESS, LT_MULT_RCANCEL]) >>
  `k DIV dimword (:'f) < dimword (:'e)` by simp[DIV_LT_X] >>
  simp[float_grid_value_def, w2n_n2w, LESS_MOD]
QED

Theorem float_grid_value_finite:
  k < float_grid_limit (dimindex (:'f)) (dimindex (:'e)) ⇒
  float_is_finite (float_grid_value s k : ('f,'e) float)
Proof
  strip_tac >>
  `k ≤ float_grid_limit (dimindex (:'f)) (dimindex (:'e))` by decide_tac >>
  drule float_grid_value_fields >>
  disch_then (qspec_then `s` strip_assume_tac) >>
  simp[float_is_finite_Exponent] >>
  PURE_ONCE_REWRITE_TAC[GSYM (CONJUNCT2 WORD_LO_word_T)] >>
  `UINT_MAX (:'e) < dimword (:'e)` by simp[UINT_MAX_def] >>
  simp[WORD_LO, WORD_NEG_1, w2n_n2w, word_T_def, LESS_MOD, DIV_LT_X] >>
  fs[UINT_MAX_def, float_grid_limit_def, dimword_def]
QED

Theorem float_finite_grid_value:
  float_is_finite (a : ('f,'e) float) ⇒
  ∃s k. k < float_grid_limit (dimindex (:'f)) (dimindex (:'e)) ∧
        a = float_grid_value s k
Proof
  simp[float_is_finite_Exponent] >>
  PURE_ONCE_REWRITE_TAC[GSYM (CONJUNCT2 WORD_LO_word_T)] >>
  strip_tac >>
  qexistsl_tac [`a.Sign = 1w`, `w2n a.Exponent * dimword (:'f) + w2n a.Significand`] >>
  `UINT_MAX (:'e) < dimword (:'e)` by simp[UINT_MAX_def] >>
  `w2n a.Exponent < UINT_MAX (:'e)` by fs[WORD_LO, WORD_NEG_1, w2n_n2w, word_T_def, LESS_MOD] >>
  conj_tac
  >- (simp[float_grid_limit_def, GSYM dimword_def, GSYM UINT_MAX_def] >>
      `w2n a.Significand < dimword (:'f)` by irule w2n_lt >>
      irule LESS_LESS_EQ_TRANS >>
      qexists_tac `SUC (w2n a.Exponent) * dimword (:'f)` >>
      simp[MULT_CLAUSES, LE_MULT_RCANCEL]) >>
  simp[float_component_equality, float_grid_value_def, ADD_DIV_RWT, MOD_MULT,
       LESS_DIV_EQ_ZERO, LESS_MOD, MULT_DIV, w2n_lt] >>
  wordsLib.WORD_DECIDE_TAC
QED

Theorem float_grid_value_real:
  k ≤ float_grid_limit (dimindex (:'f)) (dimindex (:'e)) ⇒
  float_to_real (float_grid_value s k : ('f,'e) float) =
    (if s then -1 else 1) * & (float_grid_magnitude (dimindex (:'f)) k) /
    (2r pow (INT_MAX (:'e)) * 2r pow (dimindex (:'f)) / 2)
Proof
  strip_tac >>
  drule float_grid_value_fields >>
  disch_then (qspec_then `s` strip_assume_tac) >>
  qabbrev_tac `q = k DIV dimword (:'f)` >>
  qabbrev_tac `r = k MOD dimword (:'f)` >>
  `((float_grid_value s k : ('f,'e) float).Exponent = 0w) ⇔ q = 0` by
    metis_tac[w2n_eq_0] >>
  ASM_REWRITE_TAC[float_to_real_def] >>
  `0r < 2 pow INT_MAX (:'e) ∧ 0r < 2 pow dimindex (:'f)` by
    simp[REAL_POW_LT] >>
  Cases_on `q`
  >- (`float_grid_magnitude (dimindex (:'f)) k = k` by
        (qpat_x_assum `Abbrev (0 = _)`
           (assume_tac o SYM o REWRITE_RULE[markerTheory.Abbrev_def]) >>
         asm_simp_tac bool_ss [float_grid_magnitude_def, LET_THM, GSYM dimword_def]) >>
      `r = k` by
        (qpat_x_assum `Abbrev (0 = _)` mp_tac >>
         simp[Abbr `r`, markerTheory.Abbrev_def, DIV_0_IMP_LT, LESS_MOD]) >>
      Cases_on `s` >>
      ASM_SIMP_TAC bool_ss [EVAL ``w2n (1w:word1)``, EVAL ``w2n (0w:word1)``, POW_0, POW_1] >>
      RealField.REAL_FIELD_TAC) >>
  `float_grid_magnitude (dimindex (:'f)) k = (dimword (:'f) + r) * 2 ** n` by
    (PURE_REWRITE_TAC[float_grid_magnitude_def, LET_THM, GSYM dimword_def] >>
     qpat_x_assum `Abbrev (SUC n = _)` mp_tac >>
     qpat_x_assum `Abbrev (r = _)` mp_tac >>
     PURE_REWRITE_TAC[markerTheory.Abbrev_def] >>
     rpt (disch_then (ASSUME_TAC o SYM)) >> simp[]) >>
  Cases_on `s` >>
  ASM_SIMP_TAC bool_ss [SUC_NOT_ZERO, EVAL ``w2n (1w:word1)``, EVAL ``w2n (0w:word1)``, POW_0, POW_1,
    dimword_def, pow, GSYM REAL_OF_NUM_POW, GSYM REAL_OF_NUM_MUL,
    GSYM REAL_OF_NUM_ADD, REAL_MUL_LID] >>
  RealField.REAL_FIELD_TAC
QED

Triviality grid_bracket_round_bounds:
  0 < e ∧ 0 < d ∧ limit = float_grid_limit f e ∧
  n ≤ float_grid_magnitude f (limit - 1) * d ∧
  lo = float_grid_bracket f (e + f) n d 0 limit ∧
  (k,up) = float_grid_round_code f e m negative n d ⇒
  lo < limit ∧ k < limit ∧
  float_grid_magnitude f lo * d ≤ n ∧ n < float_grid_magnitude f (lo + 1) * d ∧
  (k = if up then lo + 1 else lo)
Proof
  strip_tac >>
  `1 < 2 ** e` by simp[ONE_LT_EXP] >>
  `0 < limit ∧ limit ≤ 2 ** (e + f)` by
    gvs[float_grid_limit_def, EXP_ADD, LE_MULT_RCANCEL, GSYM SUB_LESS_0, ONE_LT_EXP] >>
  `float_grid_magnitude f (limit - 1) < float_grid_magnitude f limit` by
    (irule float_grid_magnitude_strict_mono >> decide_tac) >>
  `n < float_grid_magnitude f limit * d` by
    (irule LESS_EQ_LESS_TRANS >> qexists_tac `float_grid_magnitude f (limit - 1) * d` >>
     simp[LT_MULT_RCANCEL]) >>
  `float_grid_magnitude f 0 = 0` by simp[float_grid_magnitude_def] >>
  `lo < limit ∧ float_grid_magnitude f lo * d ≤ n ∧
    n < float_grid_magnitude f (lo + 1) * d` by
    (mp_tac (Q.SPECL [`f`, `e + f`, `n`, `d`, `0`, `limit`]
       float_grid_bracket_correct) >> gs[]) >>
  qpat_x_assum `limit = _` (assume_tac o SYM) >>
  qpat_x_assum `lo = _` (assume_tac o SYM) >>
  qpat_x_assum `(k,up) = _` mp_tac >>
  ASM_SIMP_TAC bool_ss [float_grid_round_code_def, LET_THM, pairTheory.PAIR_EQ] >>
  strip_tac >>
  `k = lo + (if up then 1 else 0)` by (Cases_on `up` >> fs[]) >>
  Cases_on `lo + 1 = limit`
  >- (`lo = limit - 1` by decide_tac >>
      `¬up` suffices_by simp[] >>
      `n = float_grid_magnitude f lo * d` by
        metis_tac[LESS_EQUAL_ANTISYM] >>
      mp_tac (Q.SPECL [`float_grid_magnitude f lo * d`,
                       `float_grid_magnitude f (lo + 1) * d`, `n`]
        (DECIDE ``∀(a:num) b n. n = a ∧ n < b ⇒
                   ¬(a + b < 2 * n) ∧ a + b ≠ 2 * n ∧ ¬(a < n)``)) >>
      ASM_SIMP_TAC bool_ss [] >> strip_tac >>
      qpat_x_assum `up ⇔ _` (fn th => PURE_REWRITE_TAC [th]) >>
      ASM_SIMP_TAC bool_ss []) >>
  `lo + 1 < limit` by decide_tac >>
  Cases_on `up` >> gvs[]
QED

Triviality float_grid_even:
  ¬word_lsb ((float_grid_value s k : ('f,'e) float).Significand) ⇔ EVEN k
Proof
  simp[float_grid_value_def, word_lsb_n2w, GSYM EVEN_ODD] >>
  `EVEN (dimword (:'f))` by
    simp[dimword_def, EVEN_EXP_IFF, DIMINDEX_GT_0] >>
  `k DIV dimword (:'f) * dimword (:'f) + k MOD dimword (:'f) = k` by
    simp[DIVISION] >>
  pop_assum (mp_tac o AP_TERM ``EVEN``) >>
  simp[EVEN_ADD, EVEN_MULT]
QED

Triviality float_grid_zero:
  k < float_grid_limit (dimindex (:'f)) (dimindex (:'e)) ∧
  float_is_zero (float_grid_value s k : ('f,'e) float) ⇒ k = 0
Proof
  strip_tac >>
  `k ≤ float_grid_limit (dimindex (:'f)) (dimindex (:'e))` by decide_tac >>
  drule float_grid_value_fields >>
  disch_then (qspec_then `s` strip_assume_tac) >>
  fs[float_is_zero] >>
  `k DIV dimword (:'f) = 0 ∧ k MOD dimword (:'f) = 0` by metis_tac[w2n_eq_0] >>
  `k DIV dimword (:'f) * dimword (:'f) + k MOD dimword (:'f) = k` by
    simp[DIVISION] >>
  pop_assum mp_tac >>
  ASM_SIMP_TAC bool_ss [MULT_CLAUSES, ADD_CLAUSES]
QED

Triviality float_grid_signed_zero:
  float_grid_value s 0 : ('f,'e) float =
    if s then float_minus_zero (:'f # 'e) else float_plus_zero (:'f # 'e)
Proof
  Cases_on `s` >>
  simp[float_grid_value_def, float_minus_zero_def, float_plus_zero_def, float_negate_def]
QED

Triviality float_grid_code_top:
  float_grid_value F (float_grid_limit (dimindex (:'f)) (dimindex (:'e)) - 1)
    : ('f,'e) float = float_top (:'f # 'e)
Proof
  `∀a b:num. 0 < a ∧ 0 < b ⇒ a * b - 1 = (a - 1) * b + (b - 1)` by
    (Cases >> simp[] >> qx_gen_tac `b` >> Cases_on `b` >> simp[] >>
     simp[MULT, SUC_SUB1, ADD_CLAUSES]) >>
  `(UINT_MAX (:'e) * dimword (:'f) - 1) =
    (UINT_MAX (:'e) - 1) * dimword (:'f) + (dimword (:'f) - 1)` by
    (first_x_assum irule >> simp[UINT_MAX_def, dimword_def, GSYM SUB_LESS_0, ONE_LT_EXP]) >>
  `dimword (:'f) - 1 < dimword (:'f)` by simp[SUB_RIGHT_LESS] >>
  `1 ≤ UINT_MAX (:'e)` by simp[UINT_MAX_def, dimword_def, SUB_LEFT_LESS_EQ, ONE_LE_EXP] >>
  qabbrev_tac `top = UINT_MAX (:'e) * dimword (:'f) - 1` >>
  `top DIV dimword (:'f) = UINT_MAX (:'e) - 1` by
    (irule DIV_UNIQUE >> qexists_tac `dimword (:'f) - 1` >> simp[Abbr `top`]) >>
  `top MOD dimword (:'f) = dimword (:'f) - 1` by
    (irule MOD_UNIQUE >> qexists_tac `UINT_MAX (:'e) - 1` >> simp[Abbr `top`]) >>
  PURE_REWRITE_TAC[float_grid_limit_def, GSYM dimword_def, GSYM UINT_MAX_def] >>
  qpat_x_assum `Abbrev (top = _)`
    (fn th => PURE_REWRITE_TAC [GSYM (REWRITE_RULE[markerTheory.Abbrev_def] th)]) >>
  ASM_SIMP_TAC bool_ss [float_grid_value_def, float_top_def, COND_CLAUSES,
                        word_T_def, UINT_MAX_def, GSYM dimword_def] >>
  `1 ≤ dimword (:'e) - 1` by fs[UINT_MAX_def] >>
  ASM_SIMP_TAC bool_ss [n2w_sub]
QED

Triviality nearest_grid_endpoints:
  lo < cap ∧ float_grid_magnitude f lo * d ≤ n ∧
  n < float_grid_magnitude f (lo + 1) * d ∧ 0 < d ∧ k < cap ∧
  k = (if (float_grid_magnitude f lo + float_grid_magnitude f (lo + 1)) * d < 2 * n ∨
          (float_grid_magnitude f lo + float_grid_magnitude f (lo + 1)) * d = 2 * n ∧ ODD lo
       then lo + 1 else lo) ⇒
  (∀j. j < cap ⇒ abs (&(float_grid_magnitude f k * d) - &n) ≤
                         abs (&(float_grid_magnitude f j * d) - &n)) ∧
  (∀j. j < cap ∧ abs (&(float_grid_magnitude f j * d) - &n) ≤
                         abs (&(float_grid_magnitude f k * d) - &n) ∧
                         (EVEN k ⇒ EVEN j) ⇒ j = k)
Proof
  strip_tac >>
  ho_match_mp_tac round_nearest_grid_point >>
  ASM_SIMP_TAC bool_ss [REAL_LT, REAL_LE, LT_MULT_RCANCEL,
                        float_grid_magnitude_strict_mono] >>
  qabbrev_tac `l = float_grid_magnitude f lo * d` >>
  qabbrev_tac `h = float_grid_magnitude f (lo + 1) * d` >>
  `abs ((&l:real) - &n) = &n - &l ∧ abs ((&h:real) - &n) = &h - &n` by
    (simp[abs, REAL_SUB_LE, REAL_LE, LESS_IMP_LESS_OR_EQ] >>
     IF_CASES_TAC >- (`l = n` by decide_tac >> simp[]) >> REAL_ARITH_TAC) >>
  qpat_x_assum `k = if _ then _ else _` mp_tac >>
  PURE_REWRITE_TAC[RIGHT_ADD_DISTRIB] >>
  Cases_on `l + h < 2 * n ∨ l + h = 2 * n ∧ ODD lo` >>
  ASM_SIMP_TAC bool_ss [] >> disch_then SUBST_ALL_TAC >>
  simp[EVEN_ADD, EVEN_ODD] >>
  FIRST [qpat_x_assum `l + h < 2 * n ∨ _` mp_tac,
         qpat_x_assum `¬(l + h < 2 * n ∨ _)` mp_tac] >>
  Cases_on `ODD lo` >> simp[] >>
  PURE_REWRITE_TAC[GSYM REAL_LT, GSYM REAL_OF_NUM_EQ,
                   GSYM REAL_OF_NUM_ADD, GSYM REAL_OF_NUM_MUL] >>
  REAL_ARITH_TAC
QED

Triviality grid_directed_bounds:
  0 < d ∧
  float_grid_magnitude f lo * d ≤ n ∧ n < float_grid_magnitude f (lo + 1) * d ∧
  k = lo + (if away ∧ float_grid_magnitude f lo * d < n then 1 else 0) ⇒
  if away then
    n ≤ float_grid_magnitude f k * d ∧
    (∀j. n ≤ float_grid_magnitude f j * d ⇒ float_grid_magnitude f k ≤ float_grid_magnitude f j)
  else
    float_grid_magnitude f k * d ≤ n ∧
    (∀j. float_grid_magnitude f j * d ≤ n ⇒ float_grid_magnitude f j ≤ float_grid_magnitude f k)
Proof
  strip_tac >>
  `∀a b. a ≤ b ⇒ float_grid_magnitude f a ≤ float_grid_magnitude f b` by
    metis_tac[float_grid_magnitude_strict_mono, LESS_OR_EQ] >>
  FULL_SIMP_TAC bool_ss [AC MULT_COMM MULT_ASSOC] >>
  Cases_on `away` >> ASM_SIMP_TAC bool_ss [COND_CLAUSES, ADD_0]
  >- (Cases_on `d * float_grid_magnitude f lo < n`
      >- (gvs[GSYM ADD1] >> rpt strip_tac >>
          `SUC lo ≤ j` suffices_by metis_tac[] >>
          CCONTR_TAC >> fs[NOT_LESS_EQUAL] >>
          `j ≤ lo` by decide_tac >>
          `d * float_grid_magnitude f j ≤ d * float_grid_magnitude f lo` by
            simp[LE_MULT_LCANCEL] >> decide_tac) >>
      `n = d * float_grid_magnitude f lo` by decide_tac >>
      gvs[] >> rpt strip_tac >>
      `lo ≤ j` suffices_by metis_tac[] >>
      CCONTR_TAC >> fs[NOT_LESS_EQUAL] >>
      `j < lo` by decide_tac >>
      `d * float_grid_magnitude f j < d * float_grid_magnitude f lo` by
        simp[LT_MULT_LCANCEL, float_grid_magnitude_strict_mono] >>
      decide_tac) >>
  gvs[] >> rpt strip_tac >>
  `j ≤ k` suffices_by metis_tac[] >>
  CCONTR_TAC >> fs[NOT_LESS_EQUAL] >>
  `k + 1 ≤ j` by decide_tac >>
  `d * float_grid_magnitude f (k + 1) ≤ d * float_grid_magnitude f j` by simp[LE_MULT_LCANCEL] >>
  decide_tac
QED

Triviality nearest_signed_grid:
  (∀j. j < cap ⇒ abs (v k - x) ≤ abs (v j - x)) ∧
  (∀j. j < cap ∧ abs (v j - x) ≤ abs (v k - x) ∧ (EVEN k ⇒ EVEN j) ⇒ j = k) ∧
  (∀j. 0 ≤ v j) ∧ 0 ≤ x ∧ v 0 = 0 ∧ 0 < cap ∧ k < cap ∧
  cap = float_grid_limit (dimindex (:'f)) (dimindex (:'e)) ∧
  (∀j s. j < cap ⇒ float_to_real (float_grid_value s j : ('f,'e) float) =
    if s then -v j else v j) ∧ x < threshold (:'f # 'e) ⇒
  float_round roundTiesToEven negative (if negative then -x else x) =
    (float_grid_value negative k : ('f,'e) float)
Proof
  strip_tac >>
  `abs (v k - x) ≤ x` by
    (qpat_x_assum `∀j. j < cap ⇒ abs _ ≤ _` (qspec_then `0` mp_tac) >>
     simp[ABS_NEG, iffRL ABS_REFL]) >>
  `∀j t. abs ((if t then -v j else v j) - (if negative then -x else x)) =
          if t = negative then abs (v j - x) else v j + x` by
    (rpt gen_tac >> `0 ≤ v j` by simp[] >>
     Cases_on `t` >> Cases_on `negative` >> simp[] >>
     map_every (fn q => qpat_x_assum q mp_tac) [`0 ≤ v j`, `0 ≤ x`] >>
     REAL_ARITH_TAC) >>
  irule float_round_nearest_even_certificate >>
  conj_tac >- suspend "unique" >>
  conj_tac >- (strip_tac >> metis_tac[float_grid_zero, float_grid_signed_zero]) >>
  conj_tac >- (Cases_on `negative` >> simp[ABS_NEG, iffRL ABS_REFL]) >>
  simp[is_closest_def, pred_setTheory.IN_APP, float_grid_value_finite] >>
  qx_gen_tac `a` >> strip_tac >> drule float_finite_grid_value >> strip_tac >>
  rename1 `j < _` >> gvs[] >>
  `abs (v k - x) ≤ abs (v j - x) ∧ 0 ≤ v j` by simp[] >>
  Cases_on `s = negative` >> simp[] >>
  map_every (fn q => qpat_x_assum q mp_tac) [`abs (v k - x) ≤ x`, `0 ≤ v j`] >>
  REAL_ARITH_TAC
QED

Resume nearest_signed_grid[unique]:
  qx_gen_tac `a` >> strip_tac >>
  qpat_x_assum `is_closest _ _ _` mp_tac >>
  PURE_REWRITE_TAC[is_closest_def, pred_setTheory.IN_APP] >>
  strip_tac >> drule float_finite_grid_value >> strip_tac >>
  rename1 `j < _` >> gvs[float_grid_even] >>
  qpat_x_assum `∀b. float_is_finite b ⇒ _`
    (qspec_then `float_grid_value negative k : ('f,'e) float` mp_tac) >>
  simp[float_grid_value_finite] >> strip_tac >>
  `0 ≤ v j` by simp[] >>
  `abs (v j - x) ≤ abs (v k - x)` by
    (Cases_on `s = negative` >> fs[] >>
     map_every (fn q => qpat_x_assum q mp_tac)
       [`v j + x ≤ _`, `0 ≤ x`, `0 ≤ v j`] >>
     REAL_ARITH_TAC) >>
  `j = k` by metis_tac[] >> pop_assum (SUBST_ALL_TAC o SYM) >>
  Cases_on `s = negative` >> ASM_SIMP_TAC bool_ss [] >>
  `v j = 0` by
    (map_every (fn q => qpat_x_assum q mp_tac)
       [`(if s = negative then _ else _) ≤ _`, `abs (v j - x) ≤ x`, `0 ≤ v j`] >>
     ASM_SIMP_TAC bool_ss [COND_CLAUSES] >> REAL_ARITH_TAC) >>
  ASM_SIMP_TAC bool_ss [REAL_NEG_0, COND_ID]
QED

Finalise nearest_signed_grid

Triviality grid_round_in_range:
  1 < dimindex (:'e) ∧ 0 < d ∧
  f = dimindex (:'f) ∧ e = dimindex (:'e) ∧ cap = float_grid_limit f e ∧
  n ≤ float_grid_magnitude f (cap - 1) * d ∧
  (k,up) = float_grid_round_code f e m s n d ∧
  p = 2r pow INT_MAX (:'e) * 2r pow f / 2 ∧ x = &n / (&d * p) ⇒
  k < cap ∧ float_round m s (if s then -x else x) =
    (float_grid_value s k : ('f,'e) float)
Proof
  strip_tac >>
  qabbrev_tac `lo = float_grid_bracket f (e + f) n d 0 cap` >>
  `0 < cap ∧ 0 < e` by
    (simp[float_grid_limit_def, GSYM SUB_LESS_0, ONE_LT_EXP] >>
     decide_tac) >>
  `lo < cap ∧ k < cap ∧ float_grid_magnitude f lo * d ≤ n ∧
    n < float_grid_magnitude f (lo + 1) * d ∧ k = (if up then lo + 1 else lo)` by
    (irule grid_bracket_round_bounds >> simp[] >> qexistsl_tac [`e`, `m`, `s`] >>
     simp[Abbr `lo`]) >>
  conj_tac >- simp[] >>
  `0 < p ∧ 0 < (&d:real) ∧ 0 < &d * p` by simp[REAL_LT_MUL, REAL_LT_DIV] >>
  qabbrev_tac `magnitude = λj. &(float_grid_magnitude f j) / p` >>
  `0 ≤ x ∧ (∀j. 0 ≤ magnitude j) ∧ magnitude 0 = 0` by
    (conj_tac
     >- (qpat_x_assum `x = _` (SUBST1_TAC) >>
         irule REAL_LE_DIV >> metis_tac[REAL_POS, REAL_LT_IMP_LE]) >>
     qpat_x_assum `Abbrev (magnitude = _)` (SUBST1_TAC o REWRITE_RULE[markerTheory.Abbrev_def]) >>
     BETA_TAC >> conj_tac
     >- (gen_tac >> irule REAL_LE_DIV >> metis_tac[REAL_POS, REAL_LT_IMP_LE]) >>
     `float_grid_magnitude f 0 = 0` by simp[float_grid_magnitude_def] >>
     ASM_REWRITE_TAC[REAL_DIV_LZERO, REAL_OF_NUM_EQ]) >>
  `∀j t. j < cap ⇒ float_to_real (float_grid_value t j : ('f,'e) float) =
             if t then -magnitude j else magnitude j` by
    (rpt strip_tac >>
     `j ≤ float_grid_limit (dimindex (:'f)) (dimindex (:'e))` by
       metis_tac[LESS_IMP_LESS_OR_EQ] >>
     drule float_grid_value_real >> disch_then (qspec_then `t` mp_tac) >>
     Cases_on `t` >> ASM_SIMP_TAC bool_ss [Abbr `magnitude`, neg_rat, REAL_MUL_LID,
                                             REAL_MUL_LNEG, COND_CLAUSES]) >>
  `magnitude (cap - 1) = largest (:'f # 'e)` by
    (`cap - 1 < cap` by decide_tac >>
     first_x_assum (qspecl_then [`cap - 1`, `F`] mp_tac) >>
     ASM_SIMP_TAC bool_ss [float_grid_code_top, GSYM largest_is_top]) >>
  qpat_x_assum `p = _` kall_tac >>
  `∀j. (magnitude j ≤ x ⇔ float_grid_magnitude f j * d ≤ n) ∧
       (x ≤ magnitude j ⇔ n ≤ float_grid_magnitude f j * d)` by
    (gen_tac >> ASM_SIMP_TAC bool_ss [Abbr `magnitude`, positive_scale_order] >>
     REWRITE_TAC[REAL_OF_NUM_MUL, REAL_LE]) >>
  `x ≤ largest (:'f # 'e)` by metis_tac[] >>
  qpat_x_assum `(k,up) = _` mp_tac >>
  PURE_REWRITE_TAC[float_grid_round_code_def, LET_THM] >> BETA_TAC >>
  PURE_REWRITE_TAC[pairTheory.PAIR_EQ] >>
  qpat_assum `cap = _` (fn th => PURE_REWRITE_TAC[GSYM th]) >>
  qpat_x_assum `Abbrev (lo = _)` (fn th =>
    PURE_REWRITE_TAC[GSYM (REWRITE_RULE[markerTheory.Abbrev_def] th)]) >>
  Cases_on `m = roundTiesToEven`
  >- (REWRITE_TAC[ASSUME ``m = roundTiesToEven``] >> strip_tac >> suspend "nearest") >>
  REWRITE_TAC[ASSUME ``m ≠ roundTiesToEven``] >> strip_tac >>
  MATCH_MP_TAC (Q.INST [`v` |-> `(magnitude : num -> real) k`] float_round_directed_certificate) >>
  `k < float_grid_limit (dimindex (:'f)) (dimindex (:'e))` by metis_tac[] >>
  `float_is_finite (float_grid_value s k : ('f,'e) float)` by
    simp_tac bool_ss [float_grid_value_finite,
      ASSUME ``k < float_grid_limit (dimindex (:'f)) (dimindex (:'e))``] >>
  qpat_x_assum `k = if up then _ else _` kall_tac >>
  qpat_x_assum `x = _` kall_tac >>
  qpat_x_assum `k = lo + _` (fn th => ASM_SIMP_TAC bool_ss [] >> ASSUME_TAC th) >>
  conj_tac >- (strip_tac >> metis_tac[float_grid_zero, float_grid_signed_zero]) >>
  `if round_away m s then
     n ≤ float_grid_magnitude f k * d ∧
     (∀j. n ≤ float_grid_magnitude f j * d ⇒ float_grid_magnitude f k ≤ float_grid_magnitude f j)
   else
     float_grid_magnitude f k * d ≤ n ∧
     (∀j. float_grid_magnitude f j * d ≤ n ⇒ float_grid_magnitude f j ≤ float_grid_magnitude f k)` by
    (irule grid_directed_bounds >> ASM_SIMP_TAC bool_ss [] >> qexists_tac `lo` >> qpat_x_assum `f = _` SUBST_ALL_TAC >> simp[]) >>
  Cases_on `round_away m s` >> simp[] >> rpt strip_tac >>
  drule float_finite_grid_value >> strip_tac >> gvs[] >>
  rename1 `j < _` >>
  `abs (if s' then -magnitude j else magnitude j) = magnitude j` by
    (Cases_on `s'` >> simp[ABS_NEG, iffRL ABS_REFL]) >>
  fs[] >>
  simp[Abbr `magnitude`, REAL_LE_RDIV_CANCEL, REAL_LE] >>
  metis_tac[]
QED

Resume grid_round_in_range[nearest]:
  `x < threshold (:'f # 'e)` by
    metis_tac[REAL_LET_TRANS, largest_lt_threshold] >>
  irule nearest_signed_grid >>
  reverse conj_tac >- ASM_REWRITE_TAC[] >>
  qexistsl_tac [`cap`, `magnitude`] >>
  qpat_x_assum `k = if up then _ else _` kall_tac >>
  qpat_x_assum `k = lo + _` (fn kth =>
    qpat_x_assum `x = _` (fn xth =>
      ASM_SIMP_TAC bool_ss [] >> ASSUME_TAC xth >> ASSUME_TAC kth)) >>
  `∀j. abs (magnitude j - x) = abs (&(float_grid_magnitude f j * d) - &n) / (&d * p)` by
    (gen_tac >> ASM_SIMP_TAC bool_ss [Abbr `magnitude`, REAL_OF_NUM_MUL, round_distance_scale]) >>
  qpat_x_assum `∀j. abs (magnitude j - x) = _` (fn th =>
    simp_tac bool_ss [th, REAL_LE_RDIV_CANCEL, ASSUME ``0r < &d * p``]) >>
  qpat_assum `cap = _` (fn th => PURE_REWRITE_TAC[GSYM th]) >>
  `k = (if (float_grid_magnitude f lo + float_grid_magnitude f (lo + 1)) * d < 2 * n ∨
            (float_grid_magnitude f lo + float_grid_magnitude f (lo + 1)) * d = 2 * n ∧ ODD lo
         then lo + 1 else lo)` by
    (PURE_REWRITE_TAC[RIGHT_ADD_DISTRIB] >> qpat_x_assum `k = _` SUBST1_TAC >>
     IF_CASES_TAC >> simp[]) >>
  qpat_assum `cap = _` (fn th =>
    qpat_assum `f = _` (fn fth => qpat_assum `e = _` (fn eth =>
      PURE_ONCE_REWRITE_TAC[GSYM (REWRITE_RULE[fth,eth] th)]))) >>
  mp_tac (Q.INST [`lo` |-> `lo:num`, `cap` |-> `cap:num`,
                  `f` |-> `f:num`, `n` |-> `n:num`,
                  `d` |-> `d:num`, `k` |-> `k:num`] nearest_grid_endpoints) >>
  impl_tac >- (rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
  strip_tac >> conj_tac >> FIRST_ASSUM ACCEPT_TAC
QED

Finalise grid_round_in_range

Triviality float_round_exponent:
  (float_round m s x : ('f,'e) float).Exponent = (round m x : ('f,'e) float).Exponent
Proof
  simp[float_round_def] >> rw[float_is_zero, float_minus_zero_def,
                              float_plus_zero_def, float_negate_def]
QED

Triviality round_normal_exponent:
  (low : ('f,'e) float).Significand = 0w ∧
  float_is_finite low ∧ float_is_finite (high : ('f,'e) float) ∧
  float_to_real low = (if s then -l else l) ∧
  float_to_real high = (if s then -h else h) ∧
  0 < l ∧ l ≤ x ∧ x ≤ h ∧ h ≤ largest (:'f # 'e) ⇒
  low.Exponent ≤₊
    (float_round m s (if s then -x else x) : ('f,'e) float).Exponent
Proof
  strip_tac >>
  qabbrev_tac `r = if s then -x else x` >>
  qabbrev_tac `c = round_candidates m r : ('f,'e) float set` >>
  `0 ≤ x ∧ 0 ≤ h` by REAL_ASM_ARITH_TAC >>
  `abs r = x` by (Cases_on `s` >> simp[Abbr `r`, ABS_NEG, iffRL ABS_REFL]) >>
  `(if round_away m s then high else low) IN c` by
    (Cases_on `m` >> Cases_on `s` >>
     simp[Abbr `c`, Abbr `r`, round_away_def, round_candidates_def,
          ABS_NEG, iffRL ABS_REFL, REAL_LT_IMP_LE]) >>
  `c ≠ {}` by metis_tac[pred_setTheory.NOT_IN_EMPTY] >>
  `is_closest c r (round m r : ('f,'e) float)` by
    (qpat_x_assum `c ≠ {}` mp_tac >> simp[Abbr `c`] >> strip_tac >>
     irule (DISCH_ALL (CONJUNCT1 (UNDISCH round_inside_choice))) >>
     simp[] >> Cases_on `m = roundTiesToEven` >> simp[] >>
     metis_tac[REAL_LE_TRANS, REAL_LET_TRANS, largest_lt_threshold]) >>
  `float_is_finite (round m r : ('f,'e) float)` by
    (qpat_x_assum `is_closest _ _ _` mp_tac >>
     simp[is_closest_def, Abbr `c`, round_candidates_def] >>
     Cases_on `m` >> simp[]) >>
  simp[float_round_exponent] >>
  CCONTR_TAC >>
  `abs (float_to_real (round m r : ('f,'e) float)) < abs (float_to_real low)` by
    (simp[fp_magnitude_lt_real, fp_magnitude_lt_def, WORD_NOT_LOWER_EQUAL] >>
     metis_tac[WORD_LOWER_NOT_EQ, WORD_NOT_LOWER_EQUAL]) >>
  `abs (float_to_real low) = l` by
    (Cases_on `s` >> simp[ABS_NEG, iffRL ABS_REFL, REAL_LT_IMP_LE]) >>
  qabbrev_tac `y = float_to_real (round m r : ('f,'e) float)` >>
  Cases_on `round_away m s`
  >- (qpat_x_assum `is_closest _ _ _` mp_tac >>
      simp[is_closest_def, Abbr `c`, round_candidates_def, pred_setTheory.IN_APP] >>
      Cases_on `m` >> Cases_on `s` >> fs[round_away_def, Abbr `r`] >>
      map_every (fn q => qpat_x_assum q mp_tac) [`abs y < _`, `l ≤ x`] >>
      REAL_ARITH_TAC) >>
  `low IN c` by fs[] >>
  `abs (y - r) ≤ abs (float_to_real low - r)` by
    (qpat_x_assum `is_closest _ _ _` (strip_assume_tac o REWRITE_RULE[is_closest_def]) >>
     qpat_x_assum `∀b. b IN c ⇒ _` (qspec_then `low` mp_tac) >> simp[]) >>
  Cases_on `s` >> fs[Abbr `r`] >>
  map_every (fn q => qpat_x_assum q mp_tac)
    [`abs y < _`, `abs (y - _) ≤ _`, `l ≤ x`, `float_to_real low = _`] >>
  REAL_ARITH_TAC
QED

Triviality two_pow_ratio:
  b ≤ a ⇒ 2r pow a / 2r pow b = 2r pow (a - b)
Proof
  strip_tac >>
  `a = a - b + b` by decide_tac >>
  pop_assum (fn th => CONV_TAC (LAND_CONV (LAND_CONV (RAND_CONV (REWR_CONV th))))) >>
  simp[REAL_POW_ADD, real_div, GSYM REAL_MUL_ASSOC]
QED

local
  val exp_bounds = (SIMP_CONV (srw_ss()) [INT_MAX_def, INT_MIN_def, UINT_MAX_def, dimword_def, fcpTheory.index_sum] THENC EVAL)
    ``(dimindex (:15) = 15) ∧ (dimindex (:(15 + 1)) = 16) ∧
      (INT_MAX (:15) = 16383n) ∧ (INT_MIN (:15) = 16384n) ∧
      (INT_MAX (:(15 + 1)) = 32767n) ∧ (UINT_MAX (:15) = 32767n) ∧
      (UINT_MAX (:(15 + 1)) = 65535n) ∧ (1n < 15n) ∧
      (dimindex (:23) = 23n) ∧ (dimindex (:52) = 52n) ∧ (dimindex (:63) = 63n)`` |> EQT_ELIM
in

Triviality grid_15_round_code:
  f = dimindex (:'f) ∧ 0 < d ∧
  n ≤ float_grid_magnitude f (float_grid_limit f 15 - 1) * d ∧
  (k,up) = float_grid_round_code f 15 m s n d ∧
  x = &n / (&d * (2r pow 16383 * 2r pow f / 2)) ⇒
  k < float_grid_limit f 15 ∧
  float_round m s (if s then -x else x) = (float_grid_value s k : ('f,15) float)
Proof
  strip_tac >>
  mp_tac (Q.INST [`e` |-> `15n`, `cap` |-> `float_grid_limit f 15`,
                  `p` |-> `2r pow 16383 * 2r pow f / 2`]
    (Q.INST_TYPE [`:'e` |-> `:15`] grid_round_in_range)) >>
  ASM_SIMP_TAC bool_ss [exp_bounds, EVAL ``1n < 15n``]
QED

Triviality grid_15_cap_range:
  0 < d ∧ n ≤ float_grid_magnitude f (float_grid_limit f 15 - 1) * d ⇒
  n < float_grid_magnitude f (float_grid_limit f 15) * d
Proof
  strip_tac >>
  irule LESS_EQ_LESS_TRANS >>
  qexists_tac `float_grid_magnitude f (float_grid_limit f 15 - 1) * d` >>
  simp[LT_MULT_RCANCEL, float_grid_magnitude_strict_mono, float_grid_limit_def]
QED

Triviality grid_15_in_range:
  f = dimindex (:'f) ∧ 0 < d ∧
  2 ** f * d ≤ n ∧ n ≤ float_grid_magnitude f (float_grid_limit f 15 - 1) * d ∧
  p = 2r pow 16383 * 2r pow f / 2 ∧ x = &n / (&d * p) ⇒
  2r / 2r pow 16383 ≤ x ∧ x ≤ largest (:'f # 15) ∧
  x < 2r pow 16384
Proof
  strip_tac >>
  `0 < p ∧ 0 < (&d:real)` by simp[REAL_LT_MUL, REAL_LT_DIV] >>
  `&(2 ** f : num) / p = 2r / 2r pow 16383` by
    (qpat_x_assum `p = _` SUBST1_TAC >> REWRITE_TAC[GSYM REAL_OF_NUM_POW] >>
     qabbrev_tac `(a:real) = 2r pow 16383` >>
     qabbrev_tac `(b:real) = 2r pow f` >>
     `0 < a ∧ 0 < b` by
       simp_tac bool_ss [Abbr `a`, Abbr `b`, REAL_POW_LT, REAL_ARITH ``0r < 2``] >>
     map_every mp_tac [ASSUME ``0r < a``, ASSUME ``0r < b``] >> RealField.REAL_FIELD_TAC) >>
  `&(float_grid_magnitude f (float_grid_limit f 15 - 1)) / p =
    largest (:'f # 15)` by
    (mp_tac (Q.INST [`k` |-> `float_grid_limit f 15 - 1`, `s` |-> `F`]
                 (Q.INST_TYPE [`:'e` |-> `:15`] float_grid_value_real)) >>
     `float_grid_limit f 15 - 1 ≤ float_grid_limit f 15` by simp[] >>
     ASM_SIMP_TAC bool_ss [REWRITE_RULE[exp_bounds]
        (Q.INST_TYPE [`:'e` |-> `:15`] float_grid_code_top), GSYM largest_is_top, REAL_MUL_LID,
                          COND_CLAUSES, exp_bounds, SUB_LESS_EQ]) >>
  qpat_x_assum `p = _` kall_tac >>
  `&(2 ** f : num) / p ≤ x ∧
    x ≤ &(float_grid_magnitude f (float_grid_limit f 15 - 1)) / p` by
    (qpat_x_assum `x = _` SUBST1_TAC >>
     ASM_SIMP_TAC bool_ss [positive_scale_order] >>
     REWRITE_TAC[REAL_OF_NUM_MUL, REAL_LE] >>
     qpat_x_assum `f = _` SUBST_ALL_TAC >> ASM_REWRITE_TAC[]) >>
  conj_tac >- metis_tac[] >>
  `x ≤ largest (:'f # 15)` by metis_tac[] >>
  conj_tac >- FIRST_ASSUM ACCEPT_TAC >>
  irule REAL_LET_TRANS >> qexists_tac `largest (:'f # 15)` >>
  reverse conj_tac >- FIRST_ASSUM ACCEPT_TAC >>
  `2r pow 16384 = 2r pow 16383 * 2` by
    (PURE_ONCE_REWRITE_TAC[GSYM (EVAL ``16383n + 1n``)] >>
     REWRITE_TAC[REAL_POW_ADD, POW_1]) >>
  ASM_SIMP_TAC bool_ss [largest_def, exp_bounds, EVAL ``32767n - 1``,
                        EVAL ``32766n - 16383``, EVAL ``16383n ≤ 32766n``,
                        two_pow_ratio, REAL_LT_LMUL, REAL_POW_LT,
                        REAL_ARITH ``0r < 2``,
                        REAL_ARITH ``a - b < a ⇔ 0r < b``, REAL_INV_POS]
QED

Triviality float_round_15_normal_no_tiny:
  2r / 2r pow 16383 ≤ x ∧ x ≤ largest (:'f # 15) ⇒
  ¬((float_round m s (if s then -x else x) : ('f,15 + 1) float).Exponent ≤₊ 16384w)
Proof
  strip_tac >>
  qabbrev_tac `l = 2r / 2r pow 16383` >>
  qabbrev_tac `h = largest (:'f # (15 + 1))` >>
  qabbrev_tac `lo = <|Sign := (if s then 1w else 0w); Exponent := 16385w;
                       Significand := 0w|> : ('f,15 + 1) float` >>
  qabbrev_tac `hi = if s then float_negate (float_top (:'f # (15 + 1)))
                        else float_top (:'f # (15 + 1))` >>
  `0 < l` by simp[Abbr `l`, REAL_LT_DIV] >>
  `x ≤ h` by
    (irule REAL_LE_TRANS >> qexists_tac `largest (:'f # 15)` >>
     `inv (2r pow dimindex (:'f)) ≤ 1` by
       (irule REAL_INV_LE_1 >> CONV_TAC (LAND_CONV (REWR_CONV (GSYM (SPEC ``2r`` (CONJUNCT1 realTheory.pow))))) >>
        irule REAL_POW_MONO >> simp[]) >>
     `0r < 2 - inv (2r pow dimindex (:'f))` by REAL_ASM_ARITH_TAC >>
     ASM_SIMP_TAC bool_ss [Abbr `h`, largest_def, exp_bounds, two_pow_ratio, REAL_LE_RMUL,
                            EVAL ``32767n - 1``, EVAL ``65535n - 1``,
                            EVAL ``32766n - 16383``, EVAL ``65534n - 32767``,
                            EVAL ``16383n ≤ 32766n``, EVAL ``32767n ≤ 65534n``] >>
     irule REAL_POW_MONO >> simp[]) >>
  `∀j. 0r < 2r pow j` by
    simp_tac bool_ss [REAL_POW_LT, REAL_ARITH ``0r < 2``] >>
  `2r pow 16385 / 2r pow 32767 = 2r / 2r pow 16383` by
    (SIMP_TAC bool_ss [eq_rat] >>
     `2r pow 16383 < 2r pow 32767` by (irule REAL_POW_MONO_LT >> simp[]) >>
     `2r pow 32767 ≠ 2r pow 16383` by metis_tac[REAL_LT_REFL] >>
     ASM_SIMP_TAC bool_ss [REAL_LT_IMP_NE] >>
     CONV_TAC (RAND_CONV (RAND_CONV (REWR_CONV (GSYM (SPEC ``2r`` realTheory.POW_1))))) >>
     REWRITE_TAC[GSYM REAL_POW_ADD, EVAL ``16385n + 16383n``, EVAL ``32767n + 1n``]) >>
  `(16385w:(15 + 1) word) ≠ 0w ∧ (16385w:(15 + 1) word) ≠ -1w ∧
    w2n (16385w:(15 + 1) word) = 16385` by
    simp[WORD_NEG_1, EVAL ``(n2w 65535:(15 + 1) word) = 65535w``,
         w2n_n2w, n2w_11, dimword_def, exp_bounds] >>
  `lo.Exponent = 16385w ∧ lo.Significand = 0w ∧ lo.Sign = (if s then 1w else 0w)` by
    simp[Abbr `lo`] >>
  `float_to_real lo = (if s then -l else l) ∧ float_is_finite lo` by
    (Cases_on `s` >>
     ASM_SIMP_TAC bool_ss [float_to_real_def, float_is_finite_Exponent, GSYM WORD_NEG_1,
       COND_CLAUSES, exp_bounds, word_1_n2w, word_0_n2w, REAL_DIV_LZERO,
       pow0, POW_1, REAL_ADD_RID, REAL_MUL_LNEG, REAL_MUL_LID, REAL_MUL_RID,
       Abbr `l`]) >>
  `float_to_real hi = (if s then -h else h) ∧ float_is_finite hi` by
    (Cases_on `s` >>
     simp[Abbr `hi`, Abbr `h`, GSYM largest_is_top, exp_bounds,
          float_to_real_negate, float_tests]) >>
  `lo.Exponent ≤₊
     (float_round m s (if s then -x else x) : ('f,15 + 1) float).Exponent` by
    (irule round_normal_exponent >> ASM_REWRITE_TAC[] >> conj_tac
     >- (qexists_tac `l` >> ASM_REWRITE_TAC[]) >>
     qexistsl_tac [`h`, `hi`] >> ASM_SIMP_TAC bool_ss [Abbr `h`, REAL_LE_REFL]) >>
  qpat_x_assum `lo.Exponent ≤₊ _` mp_tac >>
  simp[WORD_LS, EVAL ``w2n (16384w:(15 + 1) word)``,
               EVAL ``w2n (16385w:(15 + 1) word)``] >> decide_tac
QED

Triviality float_grid_normal_not_tiny:
  0 < d ∧ 2 ** f * d ≤ n ⇒ ¬float_grid_tiny f m s n d
Proof
  REWRITE_TAC[float_grid_tiny_def, EXP_ADD, EVAL ``2n ** 2``, EVAL ``2n ** 1``] >>
  qabbrev_tac `(a:num) = 2 ** f` >>
  strip_tac >>
  `(a * 4 - 1) * d = 4 * (a * d) - d ∧
    (a * 2 - 1) * d = 2 * (a * d) - d` by
    (PURE_REWRITE_TAC[RIGHT_SUB_DISTRIB, MULT_LEFT_1] >> conj_tac >>
     AP_THM_TAC >> AP_TERM_TAC >> CONV_TAC (AC_CONV (MULT_ASSOC, MULT_COMM))) >>
  Cases_on `m = roundTiesToEven` >> Cases_on `round_away m s` >>
  ASM_SIMP_TAC bool_ss [COND_CLAUSES] >>
  `0 < (a:num) * d` by simp[Abbr `a`] >>
  qabbrev_tac `(b:num) = a * d` >>
  qpat_x_assum `0 < b` mp_tac >>
  qpat_x_assum `b ≤ n` mp_tac >>
  qpat_x_assum `0 < d` mp_tac >> decide_tac
QED


Theorem float_grid_round_flags_15_normal:
  f = dimindex (:'f) ∧ 0 < d ∧
  2 ** f * d ≤ n ∧ n ≤ float_grid_magnitude f (float_grid_limit f 15 - 1) * d ∧
  (raised, k, up) = float_grid_round_flags f 15 m s n d ∧
  x = &n / (&d * (2r pow 16383 * 2r pow f / 2)) ⇒
  (raised, float_grid_value s k) : flags # ('f,15) float =
    float_round_with_flags m s (if s then -x else x)
Proof
  strip_tac >>
  qabbrev_tac `p = 2r pow 16383 * 2r pow f / 2` >>
  `0 < p ∧ 0 < (&d:real)` by simp[Abbr `p`, REAL_LT_MUL, REAL_LT_DIV] >>
  qabbrev_tac `cap = float_grid_limit f 15` >>
  Cases_on `float_grid_round_code f 15 m s n d` >>
  rename1 `float_grid_round_code f 15 m s n d = (code, rounded_up)` >>
  `code < cap ∧ float_round m s (if s then -x else x) =
     (float_grid_value s code : ('f,15) float)` by
    (mp_tac (Q.INST [`e` |-> `15n`, `k` |-> `code:num`, `up` |-> `rounded_up:bool`]
       (Q.INST_TYPE [`:'e` |-> `:15`] grid_round_in_range)) >>
     ASM_SIMP_TAC bool_ss [Abbr `p`, Abbr `cap`, exp_bounds]) >>
  `code < float_grid_limit (dimindex (:'f)) (dimindex (:15))` by
    (qpat_assum `f = _` (fn th => PURE_ONCE_REWRITE_TAC[GSYM th]) >>
     REWRITE_TAC[exp_bounds] >>
     qpat_assum `Abbrev (cap = _)` (fn th =>
       PURE_ONCE_REWRITE_TAC[GSYM (REWRITE_RULE[markerTheory.Abbrev_def] th)]) >>
     FIRST_ASSUM ACCEPT_TAC) >>
  `float_is_finite (float_grid_value s code : ('f,15) float)` by
    (irule float_grid_value_finite >> FIRST_ASSUM ACCEPT_TAC) >>
  `float_to_real (float_grid_value s code : ('f,15) float) =
    if s then -(&(float_grid_magnitude f code) / p) else &(float_grid_magnitude f code) / p` by
    (`code ≤ float_grid_limit (dimindex (:'f)) (dimindex (:15))` by
       (irule LESS_IMP_LESS_OR_EQ >> FIRST_ASSUM ACCEPT_TAC) >>
     drule (Q.INST_TYPE [`:'e` |-> `:15`] float_grid_value_real) >>
     disch_then (qspec_then `s` mp_tac) >> Cases_on `s` >>
     ASM_SIMP_TAC bool_ss [Abbr `p`, exp_bounds, neg_rat, REAL_MUL_LID, REAL_MUL_LNEG,
                           COND_CLAUSES]) >>
  `2r / 2r pow 16383 ≤ x ∧ x ≤ largest (:'f # 15) ∧ x < 2r pow 16384` by
    (mp_tac grid_15_in_range >> ASM_SIMP_TAC bool_ss [Abbr `p`, Abbr `cap`]) >>
  `0 ≤ x` by
    (irule REAL_LE_TRANS >> qexists_tac `2r / 2r pow 16383` >>
     ASM_SIMP_TAC bool_ss [REAL_LE_DIV, REAL_LT_IMP_LE, REAL_LT_DIV, REAL_POW_LT,
                           REAL_ARITH ``0r < 2``]) >>
  `abs (if s then -x else x) = x` by
    (qpat_x_assum `x = _` kall_tac >> Cases_on `s` >>
     ASM_SIMP_TAC bool_ss [COND_CLAUSES, ABS_NEG, iffRL ABS_REFL]) >>
  `¬((float_round m s (if s then -x else x) : ('f,15 + 1) float).Exponent ≤₊ 16384w)` by
    (MATCH_MP_TAC float_round_15_normal_no_tiny >> conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
  `n < float_grid_magnitude f cap * d` by
    ASM_SIMP_TAC bool_ss [Abbr `cap`, grid_15_cap_range] >>
  `¬float_grid_tiny f m s n d` by simp[float_grid_normal_not_tiny] >>
  `(float_value (float_grid_value s code : ('f,15) float) = Float (if s then -x else x)) ⇔
     float_grid_magnitude f code * d = n` by
    (Cases_on `s` >>
     ASM_SIMP_TAC bool_ss [float_value_eq_float_to_real, TypeBase.one_one_of ``:float_value``,
                           REAL_NEG_EQ, REAL_NEGNEG, scale_eq, REAL_OF_NUM_MUL, REAL_OF_NUM_EQ]) >>
  Q.UNABBREV_TAC `cap` >>
  `code ≠ float_grid_limit f 15` by
    (qpat_x_assum `code < float_grid_limit f 15` mp_tac >> decide_tac) >>
  `¬(float_grid_magnitude f (float_grid_limit f 15) * d ≤ n)` by
    (REWRITE_TAC[NOT_LESS_EQUAL] >> FIRST_ASSUM ACCEPT_TAC) >>
  `¬float_is_infinite (float_grid_value s code : ('f,15) float)` by
    ASM_SIMP_TAC bool_ss [float_is_infinite_def, float_value_eq_float_to_real,
                          TypeBase.case_def_of ``:float_value``] >>
  `¬(2r pow 16384 ≤ x) ∧ ¬(x < 2r / 2r pow 16383)` by
    (REWRITE_TAC[REAL_NOT_LE, REAL_NOT_LT] >> conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
  `¬(n < 2 ** f * d)` by
    (REWRITE_TAC[NOT_LESS] >> FIRST_ASSUM ACCEPT_TAC) >>
  qpat_x_assum `x = _` kall_tac >>
  qpat_x_assum `f = _` kall_tac >>
  qpat_x_assum `(raised,k,up) = _` mp_tac >>
  ASM_SIMP_TAC bool_ss [float_grid_round_flags_def, float_round_with_flags_def,
    LET_THM, pairTheory.PAIR_EQ, pairTheory.ELIM_UNCURRY, pairTheory.FST, pairTheory.SND,
    exp_bounds, EVAL ``(n2w 16384:(15 + 1) word) = 16384w``] >>
  simp_tac (srw_ss()) []
QED

Definition f80_from_ieee_def[nocompute]:
  f80_from_ieee (a:('f,15) float) =
    f80_pack (a.Sign = 1w) (w2n a.Exponent)
      ((if a.Exponent = 0w then 0 else 2 ** 63) +
       w2n a.Significand * 2 ** (63 - dimindex (:'f)))
End

Triviality grid_word_ieee:
  f = dimindex (:'f) ∧ k < float_grid_limit f 15 ⇒
  f80_grid_word f s k = f80_from_ieee (float_grid_value s k : ('f,15) float)
Proof
  strip_tac >>
  `k ≤ float_grid_limit (dimindex (:'f)) (dimindex (:15))` by
    (qpat_assum `f = _` (fn th => PURE_ONCE_REWRITE_TAC[GSYM th]) >>
     REWRITE_TAC[exp_bounds] >>
     MATCH_MP_TAC LESS_IMP_LESS_OR_EQ >> FIRST_ASSUM ACCEPT_TAC) >>
  drule float_grid_value_fields >> disch_then (qspec_then `s` strip_assume_tac) >>
  `((float_grid_value s k : ('f,15) float).Exponent = 0w) ⇔ k DIV 2 ** f = 0` by
    metis_tac[w2n_eq_0, dimword_def] >>
  Cases_on `s` >> Cases_on `k DIV 2 ** f = 0` >>
  qpat_x_assum `f = _` SUBST_ALL_TAC >>
  simp[f80_grid_word_def, f80_from_ieee_def, dimword_def]
QED

Theorem f80_round_value_correct:
  f = dimindex (:'f) ∧ 0 < d ∧ divisor = d * 2 ** (63 - f) ∧
  n ≤ float_grid_magnitude f (float_grid_limit f 15 - 1) * divisor ∧
  x = &n / (&divisor * (2r pow 16383 * 2r pow f / 2)) ⇒
  FST (f80_round f m s um n d) =
    f80_from_ieee (float_round m s (if s then -x else x) : ('f,15) float)
Proof
  strip_tac >>
  `0 < divisor` by simp[] >>
  Cases_on `float_grid_round_code f 15 m s n divisor` >>
  rename1 `float_grid_round_code f 15 m s n divisor = (k, up)` >>
  `k < float_grid_limit f 15 ∧
    float_round m s (if s then -x else x) = (float_grid_value s k : ('f,15) float)` by
    (mp_tac (Q.INST [`d` |-> `divisor:num`] grid_15_round_code) >>
     ASM_SIMP_TAC bool_ss []) >>
  `f80_grid_word f s k = f80_from_ieee (float_grid_value s k : ('f,15) float)` by
    (MATCH_MP_TAC grid_word_ieee >> conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
  qpat_x_assum `divisor = _` (fn th =>
    PURE_REWRITE_TAC[f80_round_def, LET_THM] >> PURE_ONCE_REWRITE_TAC[GSYM th]) >>
  qpat_x_assum `f = _` kall_tac >> qpat_x_assum `x = _` kall_tac >>
  ASM_SIMP_TAC bool_ss [float_grid_round_flags_def, LET_THM, pairTheory.ELIM_UNCURRY,
                         pairTheory.FST, pairTheory.SND]
QED

Theorem f80_round_normal:
  f = dimindex (:'f) ∧ 0 < d ∧
  divisor = d * 2 ** (63 - f) ∧
  2 ** f * divisor ≤ n ∧ n ≤ float_grid_magnitude f (float_grid_limit f 15 - 1) * divisor ∧
  x = &n / (&divisor * (2r pow 16383 * 2r pow f / 2)) ∧
  float_round_with_flags m s (if s then -x else x) = (raised, y) ⇒
  f80_round f m s um n d =
    (f80_from_ieee (y : ('f,15) float), (if raised.Precision then 32w else 0w),
     SND (float_grid_round_code f 15 m s n divisor))
Proof
  strip_tac >>
  `0 < divisor` by simp[] >>
  Cases_on `float_grid_round_code f 15 m s n divisor` >>
  rename1 `float_grid_round_code f 15 m s n divisor = (k, up)` >>
  `k < float_grid_limit f 15 ∧
    float_round m s (if s then -x else x) = (float_grid_value s k : ('f,15) float)` by
    (mp_tac (Q.INST [`d` |-> `divisor:num`] grid_15_round_code) >>
     ASM_SIMP_TAC bool_ss []) >>
  `¬float_grid_tiny f m s n divisor ∧
    n < float_grid_magnitude f (float_grid_limit f 15) * divisor` by
    ASM_SIMP_TAC bool_ss [float_grid_normal_not_tiny, grid_15_cap_range] >>
  qabbrev_tac `gflags = FST (float_grid_round_flags f 15 m s n divisor)` >>
  `float_grid_round_flags f 15 m s n divisor = (gflags,k,up)` by
    ASM_SIMP_TAC bool_ss [Abbr `gflags`, float_grid_round_flags_def, LET_THM,
                         pairTheory.FST, pairTheory.SND, pairTheory.ELIM_UNCURRY] >>
  `¬gflags.Overflow ∧ ¬gflags.Underflow_AfterRounding` by
    (qpat_x_assum `float_grid_round_flags _ _ _ _ _ _ = _` kall_tac >>
     qpat_x_assum `f = _` kall_tac >> qpat_x_assum `divisor = _` kall_tac >>
     simp[Abbr `gflags`, float_grid_round_flags_def, NOT_LESS_EQUAL,
          DECIDE ``(a:num) < b ⇒ a ≠ b``]) >>
  `gflags = raised ∧ (float_grid_value s k : ('f,15) float) = y` by
    (mp_tac (Q.INST [`d` |-> `divisor:num`, `raised` |-> `gflags:flags`] float_grid_round_flags_15_normal) >>
     ASM_SIMP_TAC bool_ss [pairTheory.PAIR_EQ]) >>
  `f80_grid_word f s k = f80_from_ieee (y : ('f,15) float)` by
    (qpat_assum `float_grid_value s k = _` (fn th => PURE_ONCE_REWRITE_TAC[GSYM th]) >>
     MATCH_MP_TAC grid_word_ieee >> conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
  qpat_x_assum `divisor = _` (fn th =>
    PURE_REWRITE_TAC[f80_round_def, LET_THM] >> PURE_ONCE_REWRITE_TAC[GSYM th]) >>
  qpat_x_assum `f = _` kall_tac >>
  qpat_x_assum `gflags = raised` SUBST_ALL_TAC >>
  ASM_SIMP_TAC bool_ss [LET_THM, pairTheory.ELIM_UNCURRY, pairTheory.FST, pairTheory.SND,
                         COND_CLAUSES, WORD_OR_CLAUSES]
QED

Theorem f80_round_pc24_correct:
  0 < d ∧ divisor = d * 2 ** (63 - 23) ∧
  2 ** 23 * divisor ≤ n ∧ n ≤ float_grid_magnitude 23 (float_grid_limit 23 15 - 1) * divisor ∧
  x = &n / (&divisor * (2r pow 16383 * 2r pow 23 / 2)) ∧
  float_round_with_flags m s (if s then -x else x) = (raised, y) ⇒
  f80_round 23 m s um n d =
    (f80_from_ieee (y : (23,15) float), (if raised.Precision then 32w else 0w),
     SND (float_grid_round_code 23 15 m s n divisor))
Proof
  strip_tac >>
  mp_tac (Q.INST [`f` |-> `23n`] (Q.INST_TYPE [`:'f` |-> `:23`] f80_round_normal)) >>
  ASM_SIMP_TAC bool_ss [exp_bounds]
QED

Theorem f80_round_pc53_correct:
  0 < d ∧ divisor = d * 2 ** (63 - 52) ∧
  2 ** 52 * divisor ≤ n ∧ n ≤ float_grid_magnitude 52 (float_grid_limit 52 15 - 1) * divisor ∧
  x = &n / (&divisor * (2r pow 16383 * 2r pow 52 / 2)) ∧
  float_round_with_flags m s (if s then -x else x) = (raised, y) ⇒
  f80_round 52 m s um n d =
    (f80_from_ieee (y : (52,15) float), (if raised.Precision then 32w else 0w),
     SND (float_grid_round_code 52 15 m s n divisor))
Proof
  strip_tac >>
  mp_tac (Q.INST [`f` |-> `52n`] (Q.INST_TYPE [`:'f` |-> `:52`] f80_round_normal)) >>
  ASM_SIMP_TAC bool_ss [exp_bounds]
QED

Theorem f80_round_pc64_correct:
  0 < d ∧ divisor = d * 2 ** (63 - 63) ∧
  2 ** 63 * divisor ≤ n ∧ n ≤ float_grid_magnitude 63 (float_grid_limit 63 15 - 1) * divisor ∧
  x = &n / (&divisor * (2r pow 16383 * 2r pow 63 / 2)) ∧
  float_round_with_flags m s (if s then -x else x) = (raised, y) ⇒
  f80_round 63 m s um n d =
    (f80_from_ieee (y : (63,15) float), (if raised.Precision then 32w else 0w),
     SND (float_grid_round_code 63 15 m s n divisor))
Proof
  strip_tac >>
  mp_tac (Q.INST [`f` |-> `63n`] (Q.INST_TYPE [`:'f` |-> `:63`] f80_round_normal)) >>
  ASM_SIMP_TAC bool_ss [exp_bounds]
QED

end
