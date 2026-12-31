Theory x86TestHarness
Ancestors x86IsaCv x86CaseTypes
Libs cv_transLib wordsLib

Definition put_many_def:
  put_many (address:num) [] tree = tree ∧
  put_many address (value::values) tree =
    put_many (address + 1) values (insert address value tree)
End

Definition fill_def:
  fill (address:num) 0 value tree = tree ∧
  fill address (SUC n) value tree = fill (address + 1) n value (insert address value tree)
End

Definition read_regs_def:
  read_regs 0 (r:num) tree = [] ∧
  read_regs (SUC n) r tree =
    (case lookup r tree of NONE => 0w:word64 | SOME v => v) :: read_regs n (r + 1) tree
End

Definition read_xmms_def:
  read_xmms 0 (r:num) tree = [] ∧
  read_xmms (SUC n) r tree =
    (case lookup r tree of NONE => 0w:word128 | SOME v => v) :: read_xmms n (r + 1) tree
End

Definition read_mem_def:
  read_mem (address:num) 0 tree = [] ∧
  read_mem address (SUC n) tree =
    (case lookup address tree of NONE => 0w:word8 | SOME v => v) ::
      read_mem (address + 1) n tree
End

(* The pages generate_exec.py maps: code at 0x100000 (R-X, int3s with the
   case's bytes at 0x100100), data at 0x200000 and stack at 0x300000 with
   the case's permissions, and the return address at the stack top 0x300FF8. *)
Definition test_mem_def:
  test_mem code data ret =
    put_many 0x300FF8 (le_bytes 8 ret)
      (put_many 0x200000 data (put_many 0x100100 code (fill 0x100000 4096 0xCCw LN)))
End

Definition test_perms_def:
  test_perms data_perm stack_perm =
    fill 0x300000 4096 stack_perm
      (fill 0x200000 4096 data_perm (fill 0x100000 4096 (perm T F T) LN))
End

Definition test_state_def:
  test_state code ((entry, regs, xmm, flag_bits, data, ret, data_perm, stack_perm) : exec_input) =
    x86_machine (put_many 0 regs LN) (put_many 0 xmm LN) LN 0w 0w entry
      (word_flags flag_bits) F 0x1F80w (x87_init LN)
      (test_mem code data ret) (test_perms data_perm stack_perm) LN LN LN : finite_state
End

(* The architectural fault, if any, and the last state at stop,
   before the faulting step, or when fuel runs out. *)
Definition run_to_def:
  run_to cpu stop fuel u (s:finite_state) =
    if s.rip = stop then (NONE, s)
    else case fuel of
           0 => (NONE, s)
         | SUC n => case step_cv cpu u s of
                      Next t => run_to cpu stop n u t
                    | Fault k => (SOME k, s)
End

(* Enough steps for the longest case, chacha20_block with its 80 calls of
   qr (2,580 instructions). *)
Definition fuel_def:
  fuel = 3000n
End

(* The data window at 0x200000 and the bytes below the stack page's end
   0x301000. *)
Definition windows_agree_def:
  windows_agree data stack (t:finite_state) ⇔
    read_mem 0x200000 (LENGTH data) t.mem = data ∧
    read_mem (0x301000 - LENGTH stack) (LENGTH stack) t.mem = stack
End

Definition observe_run_def:
  observe_run cpu (Reached rip regs xmm flag_bits mask) s =
    run_to cpu rip fuel (word_flags flag_bits) s ∧
  observe_run cpu (Faulted k) s = run_to cpu 0w fuel (word_flags 0w) s
End

Definition outcome_agrees_def:
  (outcome_agrees (Reached rip regs xmm flag_bits mask) (fault, t:finite_state) ⇔
    fault = NONE ∧ t.rip = rip ∧ read_regs 16 0 t.regs = regs ∧ read_xmms 16 0 t.xmm = xmm ∧
    flags_word t.flags t.df && mask = flag_bits) ∧
  (outcome_agrees (Faulted k) (fault, t) ⇔ fault = SOME k)
End

Definition agrees_mxcsr_def:
  agrees_mxcsr cpu mxcsr expected ((code, input, outcome, data, stack) : exec_case) ⇔
    let s = test_state code input with mxcsr := mxcsr;
        (fault, t) = observe_run cpu outcome s
    in
      outcome_agrees outcome (fault, t) ∧ t.mxcsr = expected ∧ windows_agree data stack t
End

Definition agrees_def:
  agrees cpu c ⇔ agrees_mxcsr cpu 0x1F80w 0x1F80w c
End

val () = cv_auto_trans agrees_mxcsr_def;
val () = cv_auto_trans agrees_def;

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

Definition avx_agrees_mxcsr_def:
  avx_agrees_mxcsr cpu mxcsr expected_mxcsr single
    (((ymmh, fs, gs), expected, code, input, outcome, data, stack) : avx_case) ⇔
    let s = test_state code input with
              <| ymmh := put_many 0 ymmh LN; fs_base := fs; gs_base := gs; mxcsr := mxcsr |>;
        (fault, t) =
          if single then
            case step_cv cpu (word_flags 0w) s of
              Fault k => (SOME k,s)
            | Next t => (NONE,t)
          else observe_run cpu outcome s
    in
      outcome_agrees outcome (fault, t) ∧ t.mxcsr = expected_mxcsr ∧ windows_agree data stack t ∧
      (if IS_SOME fault then expected = NONE
       else expected = SOME (read_xmms 16 0 t.ymmh, t.fs_base, t.gs_base))
End

Definition avx_agrees_def:
  avx_agrees c ⇔ avx_agrees_mxcsr CpuFault 0x1F80w 0x1F80w F c
End

val () = cv_auto_trans avx_agrees_mxcsr_def;
val () = cv_auto_trans avx_agrees_def;

Definition avx_fp_agrees_def:
  avx_fp_agrees ((mxcsr, expected, c) : avx_fp_case) ⇔
    avx_agrees_mxcsr fp_test_cpu mxcsr expected T c
End

val () = cv_auto_trans avx_fp_agrees_def;

Definition stateless_legacy_agrees_def:
  stateless_legacy_agrees ((mxcsr, expected, c) : fp_case) ⇔
    agrees_mxcsr CpuFault mxcsr expected c
End

Definition stateless_vex_agrees_def:
  stateless_vex_agrees ((mxcsr, expected, c) : avx_fp_case) ⇔
    avx_agrees_mxcsr CpuFault mxcsr expected T c
End

Definition stateless_sha_agrees_def:
  stateless_sha_agrees
      (((op, unaligned), (mxcsr, expected, (code, input, outcome, data, stack))) :
        (sha_op # bool) # fp_case) ⇔
    agrees_mxcsr (CpuSha [(op, unaligned)]) mxcsr expected (code, input, outcome, data, stack) ∧
    step_cv CpuFault (word_flags 0w) (test_state code input with mxcsr := mxcsr) = Fault Unsupported
End

val () = app cv_auto_trans
  [stateless_legacy_agrees_def, stateless_vex_agrees_def, stateless_sha_agrees_def];

Definition st_snapshot_def:
  st_snapshot 0 r st = [] : word80 list ∧
  st_snapshot (SUC n) r st =
    lookup_word 0w st (n2w r : word3) :: st_snapshot n (r + 1) st
End

Definition x87_agrees_on_def:
  x87_agrees_on cpu compare_fault_state expected (((st, fcw, fsw, tags), (observed, cw, sw, tw), mask, rip, mxcsr,
                code, input, outcome, data, stack) : x87_case) ⇔
    let x = x87_init (put_many 0 st LN) with
          <| fcw := fcw; fsw := fsw && 0xC7FFw; top := w2w (fsw >>> 11); tags := tags |>;
        s = test_state code input with <| x87 := x; mxcsr := mxcsr |>;
        (fault, t) = observe_run cpu outcome s
    in
      outcome_agrees outcome (fault,t) ∧ t.rip = rip ∧
      (compare_fault_state ∨ fault = NONE ⇒
       t.mxcsr = expected ∧ t.x87.fcw = cw ∧
       x87_status_word t.x87 && mask = sw ∧ t.x87.tags = tw ∧
       st_snapshot 8 0 t.x87.st = observed ∧ windows_agree data stack t)
End

Definition x87_agrees_mxcsr_def:
  x87_agrees_mxcsr compare_fault_state expected c ⇔
    x87_agrees_on CpuFault compare_fault_state expected c
End

Definition x87_slice5_agrees_def:
  x87_slice5_agrees ((cpu, expected, c) : x87_slice5_case) ⇔
    x87_agrees_on cpu F expected c
End

Definition x87_agrees_def:
  x87_agrees (initial, observed, mask, rip, mxcsr, c) ⇔
    x87_agrees_mxcsr T mxcsr (initial, observed, mask, rip, mxcsr, c)
End

Definition mmx_agrees_def:
  mmx_agrees ((expected, c) : mmx_case) ⇔ x87_agrees_mxcsr F expected c
End

val () = app cv_auto_trans
  [x87_agrees_on_def, x87_agrees_mxcsr_def, x87_slice5_agrees_def, x87_agrees_def, mmx_agrees_def];
