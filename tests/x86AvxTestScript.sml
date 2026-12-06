Theory x86AvxTest
Ancestors x86Isa x86IsaCv x86ExecTest x86AvxCases
Libs cv_transLib wordsLib

Definition avx_agrees_def:
  avx_agrees ((ymmh, fs, gs), expected, code, input, outcome, data, stack) ⇔
    let s = test_state code input with
              <| ymmh := put_many 0 ymmh LN; fs_base := fs; gs_base := gs |>;
        (fault, t) = observe_run CpuFault outcome s
    in
      outcome_agrees outcome (fault, t) ∧ t.mxcsr = 0x1F80w ∧ windows_agree data stack t ∧
      (if IS_SOME fault then expected = NONE
       else expected = SOME (read_xmms 16 0 t.ymmh, t.fs_base, t.gs_base))
End

val () = cv_auto_trans avx_agrees_def;

fun check n =
  let
    val name = "avx_case_" ^ Int.toString n
    val def = DB.fetch "x86AvxCases" (name ^ "_def")
    val result = cv_eval (mk_comb (``avx_agrees``, rhs (concl def)))
  in
    if aconv (rhs (concl result)) T then
      ignore (save_thm (name ^ "_agrees", EQT_ELIM (PURE_REWRITE_RULE [GSYM def] result)))
    else raise Fail ("the model disagrees with " ^ name)
  end;

val count = numSyntax.int_of_term (rhs (concl avx_case_count_def));
val () = app check (List.tabulate (count, I));

Theorem vex_trial_scope:
  execute_with ops cpu u (VPbinop V128 PADDW d v src) len s = Fault Unsupported ∧
  execute_with ops cpu u (VPbinopImm V256 SHUFPD d v src imm) len s = Fault Unsupported
Proof
  simp[execute_with_def]
QED
