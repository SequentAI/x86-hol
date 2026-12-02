Theory x86FpTest
Ancestors x86IsaCv x86ExecTest x86FpCases
Libs cv_transLib wordsLib

Definition fp_agrees_def:
  fp_agrees ((mxcsr, expected, c) : fp_case) ⇔ agrees_mxcsr CpuFault mxcsr expected c
End

val () = cv_auto_trans fp_agrees_def;

fun check n =
  let
    val name = "fp_case_" ^ Int.toString n
    val def = DB.fetch "x86FpCases" (name ^ "_def")
    val result = cv_eval (mk_comb (``fp_agrees``, rhs (concl def)))
  in
    if aconv (rhs (concl result)) T then
      (save_thm (name ^ "_agrees", EQT_ELIM (PURE_REWRITE_RULE [GSYM def] result)); NONE)
    else SOME name
  end;

val count = numSyntax.int_of_term (rhs (concl fp_case_count_def));
val () =
  case List.mapPartial check (List.tabulate (count, I)) of
    [] => ()
  | names => raise Fail ("the model disagrees with the observed FP outcome of " ^
                         String.concatWith ", " names)

fun check_unsupported name code mxcsr data =
  let
    val state = ``(test_state ^code (0x100100w, 0x200000w :: REPLICATE 15 0w,
                  REPLICATE 16 0w, 0w, ^data, 0w, perm T T F, perm T T F))
                  with mxcsr := ^mxcsr``
    val result = cv_eval ``step_cv CpuFault (word_flags 0w) ^state``
  in
    if aconv (rhs (concl result)) ``Fault Unsupported : finite_state x86_result``
    then ignore (save_thm (name, result))
    else raise Fail (name ^ ": expected Fault Unsupported")
  end;

val () = check_unsupported "ldmxcsr_rejects_reserved_bits"
  ``[0x0Fw; 0xAEw; 0x10w]:word8 list`` ``0x1F80w:word32``
  ``[0x80w; 0x1Fw; 1w; 0w]:word8 list``;
val () = check_unsupported "cmpps_rejects_reserved_predicate"
  ``[0x0Fw; 0xC2w; 0xC1w; 8w]:word8 list`` ``0x1F80w:word32`` ``[]:word8 list``;
val () = check_unsupported "cmpsd_rejects_unmasked_exception"
  ``[0xF2w; 0x0Fw; 0xC2w; 0xC1w; 0w]:word8 list`` ``0x1F00w:word32`` ``[]:word8 list``;
val () = check_unsupported "maxps_rejects_unmasked_exception"
  ``[0x0Fw; 0x5Fw; 0xC1w]:word8 list`` ``0x1F00w:word32`` ``[]:word8 list``;
val () = check_unsupported "ucomiss_rejects_unmasked_exception"
  ``[0x0Fw; 0x2Ew; 0xC1w]:word8 list`` ``0x1F00w:word32`` ``[]:word8 list``;
