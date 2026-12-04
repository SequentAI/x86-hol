Theory x86FpTest
Ancestors x86IsaCv x86ExecTest x86FpCases
Libs cv_transLib wordsLib

(* Ordinary entries are observed on AMD EPYC 9V74. For special values
   the model uses the presence of the entry and computes the result. *)
Definition fp_test_cpu_def:
  fp_test_cpu =
    let special = [(0w, 0w); (0x80000000w, 0w); (0x7FC01234w, 0w);
                   (0xFF805678w, 0w); (0x7F800000w, 0w); (0xFF800000w, 0w)]
    in
      CpuApprox
        ([(0x40400000w, 0x3EAAA800w); (0xC0400000w, 0xBEAAA800w);
          (0x7F7FFFFFw, 0w); (0xFF7FFFFFw, 0x80000000w)] ++ special)
        ([(0x40400000w, 0x3F13C800w); (0x40800000w, 0x3EFFF800w);
          (0x41100000w, 0x3EAAA800w); (0xC0400000w, 0w)] ++ special)
End

Definition fp_agrees_def:
  fp_agrees ((mxcsr, expected, c) : fp_case) ⇔ agrees_mxcsr fp_test_cpu mxcsr expected c
End

val () = cv_auto_trans fp_test_cpu_def;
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

fun check_unsupported_on cpu name code mxcsr data xmm =
  let
    val state = ``(test_state ^code (0x100100w, 0x200000w :: REPLICATE 15 0w,
                  ^xmm, 0w, ^data, 0w, perm T T F, perm T T F))
                  with mxcsr := ^mxcsr``
    val result = cv_eval ``step_cv ^cpu (word_flags 0w) ^state``
  in
    if aconv (rhs (concl result)) ``Fault Unsupported : finite_state x86_result``
    then ignore (save_thm (name, result))
    else raise Fail (name ^ ": expected Fault Unsupported")
  end;

val check_unsupported_xmm = check_unsupported_on ``CpuFault``;

fun check_unsupported name code mxcsr data =
  check_unsupported_xmm name code mxcsr data ``REPLICATE 16 (0w:word128)``;

val () = List.app (fn (instruction, code) =>
    check_unsupported_xmm (instruction ^ "_requires_cpu")
      code ``0x1F80w:word32`` ``[]:word8 list``
      ``0w :: 0x40400000404000004040000040400000w :: REPLICATE 14 (0w:word128)``)
  [("rcpss", ``[0xF3w; 0x0Fw; 0x53w; 0xC1w]:word8 list``),
   ("rcpps", ``[0x0Fw; 0x53w; 0xC1w]:word8 list``),
   ("rsqrtss", ``[0xF3w; 0x0Fw; 0x52w; 0xC1w]:word8 list``),
   ("rsqrtps", ``[0x0Fw; 0x52w; 0xC1w]:word8 list``)];

val partial_rcp_cpu = ``CpuApprox [(0x40400000w, 0x3EAAA800w)] []``;

Theorem rcpss_accepts_low_lane_profile:
  case fp_case_504 of (mxcsr, expected, c) =>
    agrees_mxcsr ^partial_rcp_cpu mxcsr expected c
Proof
  REWRITE_TAC[fp_case_504_def] >> CONV_TAC cv_eval
QED

val () = check_unsupported_on partial_rcp_cpu "rcpps_requires_an_answer_for_the_top_lane"
  ``[0x0Fw; 0x53w; 0xC1w]:word8 list`` ``0x1F80w:word32`` ``[]:word8 list``
  ``0w :: 0x40800000404000004040000040400000w :: REPLICATE 14 (0w:word128)``;

Theorem rcp_flushes_a_cpu_supplied_subnormal:
  fp_approx_lane (abstract_cpu (CpuApprox [(0xFF7FFFFFw, 0x00000001w)] []))
    Rcp 0xFF7FFFFFw = SOME 0x80000000w
Proof
  REWRITE_TAC[GSYM cv_fp_approx_lane_def] >> CONV_TAC cv_eval
QED

val () = check_unsupported "roundss_rejects_reserved_control"
  ``[0x66w; 0x0Fw; 0x3Aw; 0x0Aw; 0xC1w; 0x10w]:word8 list`` ``0x1F80w:word32`` ``[]:word8 list``;
val () = check_unsupported_xmm "dpps_rejects_selected_nan"
  ``[0x66w; 0x0Fw; 0x3Aw; 0x40w; 0xC1w; 0x11w]:word8 list`` ``0x1F80w:word32`` ``[]:word8 list``
  ``0x3F800000w :: 0x7FC00001w :: REPLICATE 14 (0w:word128)``;
val () = check_unsupported_xmm "dppd_rejects_nan_product"
  ``[0x66w; 0x0Fw; 0x3Aw; 0x41w; 0xC1w; 0x11w]:word8 list`` ``0x1F80w:word32`` ``[]:word8 list``
  ``0x7FF0000000000000w :: REPLICATE 15 (0w:word128)``;
val () = check_unsupported_xmm "dppd_rejects_nan_sum"
  ``[0x66w; 0x0Fw; 0x3Aw; 0x41w; 0xC1w; 0x33w]:word8 list`` ``0x1F80w:word32`` ``[]:word8 list``
  ``0xFFF00000000000007FF0000000000000w :: 0x3FF00000000000003FF0000000000000w ::
    REPLICATE 14 (0w:word128)``;

val () = check_unsupported "ldmxcsr_rejects_reserved_bits"
  ``[0x0Fw; 0xAEw; 0x10w]:word8 list`` ``0x1F80w:word32``
  ``[0x80w; 0x1Fw; 1w; 0w]:word8 list``;
val () = check_unsupported "cmpps_rejects_reserved_predicate"
  ``[0x0Fw; 0xC2w; 0xC1w; 8w]:word8 list`` ``0x1F80w:word32`` ``[]:word8 list``;
val () = List.app (fn (exception_name, mask) =>
    check_unsupported ("cmpsd_rejects_unmasked_" ^ exception_name)
      ``[0xF2w; 0x0Fw; 0xC2w; 0xC1w; 0w]:word8 list``
      (wordsSyntax.mk_wordii (0x1F80 - mask, 32)) ``[]:word8 list``)
  [("invalid", 0x80), ("denormal", 0x100), ("divide_by_zero", 0x200),
   ("overflow", 0x400), ("underflow", 0x800), ("precision", 0x1000)];
val () = check_unsupported "maxps_rejects_unmasked_exception"
  ``[0x0Fw; 0x5Fw; 0xC1w]:word8 list`` ``0x1F00w:word32`` ``[]:word8 list``;
val () = check_unsupported "ucomiss_rejects_unmasked_exception"
  ``[0x0Fw; 0x2Ew; 0xC1w]:word8 list`` ``0x1F00w:word32`` ``[]:word8 list``;
val () = List.app (fn (instruction, code) =>
    check_unsupported (instruction ^ "_rejects_unmasked_exception")
      code ``0x0F80w:word32`` ``[]:word8 list``)
  [("addsd", ``[0xF2w; 0x0Fw; 0x58w; 0xC1w]:word8 list``),
   ("cvtsi2sd", ``[0xF2w; 0x0Fw; 0x2Aw; 0xC1w]:word8 list``),
   ("cvtsd2si", ``[0xF2w; 0x0Fw; 0x2Dw; 0xC1w]:word8 list``),
   ("cvtsi2ss", ``[0xF3w; 0x0Fw; 0x2Aw; 0xC1w]:word8 list``),
   ("cvtss2si", ``[0xF3w; 0x0Fw; 0x2Dw; 0xC1w]:word8 list``),
   ("cvtpd2dq", ``[0xF2w; 0x0Fw; 0xE6w; 0xC1w]:word8 list``),
   ("cvtdq2pd", ``[0xF3w; 0x0Fw; 0xE6w; 0xC1w]:word8 list``),
   ("addps", ``[0x0Fw; 0x58w; 0xC1w]:word8 list``),
   ("cvtpd2ps", ``[0x66w; 0x0Fw; 0x5Aw; 0xC1w]:word8 list``),
   ("roundps", ``[0x66w; 0x0Fw; 0x3Aw; 8w; 0xC1w; 0w]:word8 list``)];

val result = cv_eval
  ``case step_cv CpuFault (word_flags 0w)
       ((test_state [0x0Fw; 0xAEw; 0x18w]
          (0x100100w, 0x200000w :: REPLICATE 15 0w, REPLICATE 16 0w, 0w,
           REPLICATE 4 0xFFw, 0w, perm T T F, perm T T F)) with mxcsr := 0xFFFF1F80w) of
       Next t => read_mem 0x200000 4 t.mem = [0x80w; 0x1Fw; 0w; 0w]
     | Fault _ => F``;
val () =
  if aconv (rhs (concl result)) T then
    ignore (save_thm ("stmxcsr_stores_reserved_bits_as_zero", EQT_ELIM result))
  else raise Fail "stmxcsr_stores_reserved_bits_as_zero";
