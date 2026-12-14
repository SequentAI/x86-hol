Theory binaryFloatRound
Ancestors arithmetic binaryFloatGrid binary64RoundProof words real binary_ieee binary_ieeeProps cv_std
Libs cv_transLib realLib

Definition float_grid_limit_def:
  float_grid_limit f e = (2 ** e - 1) * 2 ** f
End

Definition float_grid_round_code_def:
  float_grid_round_code f e m negative n d =
    let cap = float_grid_limit f e;
        lo = float_grid_bracket f (e + f) n d 0 cap;
        lower = float_grid_magnitude f lo * d;
        upper = float_grid_magnitude f (lo + 1) * d;
        up = if m = roundTiesToEven then
               lower + upper < 2 * n ∨ (lower + upper = 2 * n ∧ ODD lo)
             else round_away m negative ∧ lower < n
    in (lo + if up then 1 else 0, up)
End

Definition float_grid_tiny_def:
  float_grid_tiny f m negative n d ⇔
    if m = roundTiesToEven then 4 * n < (2 ** (f + 2) - 1) * d
    else if round_away m negative then 2 * n ≤ (2 ** (f + 1) - 1) * d
    else n < 2 ** f * d
End

Definition float_grid_round_flags_def:
  float_grid_round_flags f e m negative n d =
    let (k, up) = float_grid_round_code f e m negative n d;
        cap = float_grid_limit f e;
        infinity = (k = cap);
        inexact = (infinity ∨ float_grid_magnitude f k * d ≠ n);
        flags = clear_flags with <|
          Overflow := (infinity ∨ float_grid_magnitude f cap * d ≤ n);
          Precision := inexact;
          Underflow_BeforeRounding := (inexact ∧ n < 2 ** f * d);
          Underflow_AfterRounding := (inexact ∧ float_grid_tiny f m negative n d)
        |>
    in (flags, k, up)
End

val _ = List.app cv_auto_trans
  [float_grid_limit_def, float_grid_round_code_def, float_grid_tiny_def,
   float_grid_round_flags_def];
