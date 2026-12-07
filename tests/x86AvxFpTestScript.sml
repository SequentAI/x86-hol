Theory x86AvxFpTest
Ancestors x86AvxTest x86FpTest x86AvxFpCases
Libs cv_transLib wordsLib

Definition avx_fp_agrees_def:
  avx_fp_agrees ((mxcsr, expected, c) : avx_fp_case) ⇔
    avx_agrees_mxcsr fp_test_cpu mxcsr expected T c
End

val () = cv_auto_trans avx_fp_agrees_def;

fun check n =
  let
    val name = "avx_fp_case_" ^ Int.toString n
    val def = DB.fetch "x86AvxFpCases" (name ^ "_def")
    val result = cv_eval (mk_comb (``avx_fp_agrees``, rhs (concl def)))
  in
    if aconv (rhs (concl result)) T then
      ignore (save_thm (name ^ "_agrees", EQT_ELIM (PURE_REWRITE_RULE [GSYM def] result)))
    else raise Fail ("the model disagrees with " ^ name)
  end;

val count = numSyntax.int_of_term (rhs (concl avx_fp_case_count_def));
val () = app check (List.tabulate (count, I));
