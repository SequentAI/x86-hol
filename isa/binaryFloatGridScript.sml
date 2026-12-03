Theory binaryFloatGrid
Ancestors arithmetic words binary_ieee cv_std binary64RoundProof
Libs cv_transLib

Definition float_grid_magnitude_def:
  float_grid_magnitude fraction_bits code =
    let exponent = code DIV 2 ** fraction_bits in
    if exponent = 0 then code
    else (2 ** fraction_bits + code MOD 2 ** fraction_bits) * 2 ** (exponent - 1)
End

Definition float_grid_bracket_def:
  float_grid_bracket fraction_bits 0 numerator denominator lo hi = lo ∧
  float_grid_bracket fraction_bits (SUC steps) numerator denominator lo hi =
    if hi ≤ lo + 1 then lo else
    let middle = (lo + hi) DIV 2 in
    if float_grid_magnitude fraction_bits middle * denominator ≤ numerator then
      float_grid_bracket fraction_bits steps numerator denominator middle hi
    else float_grid_bracket fraction_bits steps numerator denominator lo middle
End

Definition float_grid_sqrt_bracket_def:
  float_grid_sqrt_bracket fraction_bits 0 target lo hi = lo ∧
  float_grid_sqrt_bracket fraction_bits (SUC steps) target lo hi =
    if hi ≤ lo + 1 then lo else
    let middle = (lo + hi) DIV 2 in
    let magnitude = float_grid_magnitude fraction_bits middle in
    if magnitude * magnitude ≤ target then
      float_grid_sqrt_bracket fraction_bits steps target middle hi
    else float_grid_sqrt_bracket fraction_bits steps target lo middle
End

Theorem float_grid_bracket_correct:
  !fraction_bits steps n d lo hi.
    lo < hi /\ hi - lo <= 2 ** steps /\
    float_grid_magnitude fraction_bits lo * d <= n /\ n < float_grid_magnitude fraction_bits hi * d ==>
    lo <= float_grid_bracket fraction_bits steps n d lo hi /\
    float_grid_bracket fraction_bits steps n d lo hi < hi /\
    float_grid_magnitude fraction_bits (float_grid_bracket fraction_bits steps n d lo hi) * d <= n /\
    n < float_grid_magnitude fraction_bits (float_grid_bracket fraction_bits steps n d lo hi + 1) * d
Proof
  gen_tac >> Induct_on `steps`
  >- (rpt strip_tac >>
      `hi = lo + 1` by (gvs[] >> decide_tac) >>
      gvs[float_grid_bracket_def]) >>
  rpt gen_tac >> strip_tac >>
  Cases_on `hi <= lo + 1`
  >- (`hi = lo + 1` by decide_tac >> gvs[float_grid_bracket_def]) >>
  `lo < (hi + lo) DIV 2 /\ (hi + lo) DIV 2 < hi /\
   (hi + lo) DIV 2 - lo <= 2 ** steps /\
   hi - (hi + lo) DIV 2 <= 2 ** steps` by
    (qpat_x_assum `!n d lo hi. _` kall_tac >>
     qpat_x_assum `float_grid_magnitude fraction_bits lo * d <= n` kall_tac >>
     qpat_x_assum `n < float_grid_magnitude fraction_bits hi * d` kall_tac >>
     gvs[arithmeticTheory.EXP] >> intLib.COOPER_TAC) >>
  simp[float_grid_bracket_def] >>
  IF_CASES_TAC
  >- (first_x_assum (qspecl_then [`n`, `d`, `(hi + lo) DIV 2`, `hi`] mp_tac) >>
      simp[] >> strip_tac >> gvs[] >> decide_tac) >>
  first_x_assum (qspecl_then [`n`, `d`, `lo`, `(hi + lo) DIV 2`] mp_tac) >>
  simp[] >> strip_tac >> gvs[] >> decide_tac
QED

Theorem float_grid_sqrt_bracket_correct:
  !fraction_bits steps target lo hi k.
    lo < hi /\ hi - lo <= 2 ** steps /\
    float_grid_magnitude fraction_bits lo * float_grid_magnitude fraction_bits lo <= target /\
    target < float_grid_magnitude fraction_bits hi * float_grid_magnitude fraction_bits hi /\
    k = float_grid_sqrt_bracket fraction_bits steps target lo hi ==>
    lo <= k /\ k < hi /\
    float_grid_magnitude fraction_bits k * float_grid_magnitude fraction_bits k <= target /\
    target < float_grid_magnitude fraction_bits (k + 1) * float_grid_magnitude fraction_bits (k + 1)
Proof
  gen_tac >> Induct_on `steps`
  >- (rpt strip_tac >>
      `hi = lo + 1` by (gvs[] >> decide_tac) >>
      gvs[float_grid_sqrt_bracket_def]) >>
  rpt gen_tac >> strip_tac >> gvs[] >>
  Cases_on `hi <= lo + 1`
  >- (`hi = lo + 1` by decide_tac >> gvs[float_grid_sqrt_bracket_def]) >>
  `lo < (hi + lo) DIV 2 /\ (hi + lo) DIV 2 < hi /\
   (hi + lo) DIV 2 - lo <= 2 ** steps /\
   hi - (hi + lo) DIV 2 <= 2 ** steps` by
    (qpat_x_assum `!target lo hi. _` kall_tac >>
     qpat_x_assum `(float_grid_magnitude fraction_bits lo) ** 2 <= target` kall_tac >>
     qpat_x_assum `target < (float_grid_magnitude fraction_bits hi) ** 2` kall_tac >>
     gvs[arithmeticTheory.EXP] >> intLib.COOPER_TAC) >>
  simp[float_grid_sqrt_bracket_def] >>
  IF_CASES_TAC
  >- (first_x_assum (qspecl_then
        [`target`, `(hi + lo) DIV 2`, `hi`] mp_tac) >>
      simp[] >> strip_tac >> gvs[] >> decide_tac) >>
  first_x_assum (qspecl_then
    [`target`, `lo`, `(hi + lo) DIV 2`] mp_tac) >>
  simp[] >> strip_tac >> gvs[] >> decide_tac
QED

Theorem float_grid_magnitude_adjacent[local]:
  !c. float_grid_magnitude fraction_bits c < float_grid_magnitude fraction_bits (SUC c)
Proof
  gen_tac >>
  qabbrev_tac `q = c DIV 2 ** fraction_bits` >>
  qabbrev_tac `r = c MOD 2 ** fraction_bits` >>
  `r < 2 ** fraction_bits /\ c = q * 2 ** fraction_bits + r` by
    (simp[Abbr `q`, Abbr `r`, DIVISION]) >>
  Cases_on `SUC r < 2 ** fraction_bits`
  >- (`SUC c DIV 2 ** fraction_bits = q /\ SUC c MOD 2 ** fraction_bits = SUC r` by
        (conj_tac
         >- (irule DIV_UNIQUE >> qexists_tac `SUC r` >> simp[])
         >> irule MOD_UNIQUE >> qexists_tac `q` >> simp[]) >>
      simp[float_grid_magnitude_def] >>
      Cases_on `q = 0` >> simp[]) >>
  `SUC r = 2 ** fraction_bits` by decide_tac >>
  `SUC c = SUC q * 2 ** fraction_bits` by
    gvs[ADD1, LEFT_ADD_DISTRIB] >>
  `SUC c DIV 2 ** fraction_bits = SUC q` by simp[MULT_DIV] >>
  `SUC c MOD 2 ** fraction_bits = 0` by simp[] >>
  simp[float_grid_magnitude_def] >>
  Cases_on `q`
  >- ASM_SIMP_TAC bool_ss [COND_CLAUSES, EXP, MULT_CLAUSES] >>
  ASM_SIMP_TAC bool_ss [SUC_NOT_ZERO, COND_CLAUSES, SUC_SUB1, EXP, MULT_ASSOC,
                        LT_MULT_RCANCEL, ZERO_LT_EXP] >>
  decide_tac
QED

Theorem float_grid_magnitude_strict_mono:
  a < b ==>
  float_grid_magnitude fraction_bits a < float_grid_magnitude fraction_bits b
Proof
  strip_tac >> irule STRICTLY_INCREASING_TC >>
  simp[float_grid_magnitude_adjacent]
QED

Definition float_grid_sqrt_code_def:
  float_grid_sqrt_code fraction_bits m target lo =
    let l = float_grid_magnitude fraction_bits lo;
        midpoint = l + float_grid_magnitude fraction_bits (lo + 1)
    in if m = roundTiesToEven then
         if 4 * target < midpoint * midpoint ∨
            (4 * target = midpoint * midpoint ∧ EVEN lo) then lo else lo + 1
       else if m = roundTowardPositive ∧ l * l < target then lo + 1 else lo
End

val _ = List.app cv_auto_trans
  [float_grid_magnitude_def, float_grid_bracket_def, float_grid_sqrt_bracket_def,
   round_away_def, float_grid_sqrt_code_def, clear_flags_def];
