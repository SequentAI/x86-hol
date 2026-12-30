Theory x86AvxRegression
Ancestors x86Isa x86IsaCv x86TestHarness
Libs cv_transLib wordsLib

Theorem masked_moves_require_full_operand_access:
  step_cv CpuFault (word_flags 0w)
    (test_state [0xC4w; 0xE2w; 0x71w; 0x2Cw; 0x07w]
       (0x100100w, REPLICATE 7 0w ++ [0x200FF8w], [0w; 0x80000000w],
        0w, [], 0w, perm T T F, perm T T F)) = Fault Load ∧
  step_cv CpuFault (word_flags 0w)
    (test_state [0xC4w; 0xE2w; 0xF5w; 0x8Ew; 0x07w]
       (0x100100w, REPLICATE 7 0w ++ [0x200FF8w], [0w; 0x8000000000000000w],
        0w, [], 0w, perm T T F, perm T T F)) = Fault Store
Proof
  CONV_TAC cv_eval
QED

Theorem vmaskmovdqu_requires_full_operand_access:
  step_cv CpuFault (word_flags 0w)
    (test_state [0xC5w; 0xF9w; 0xF7w; 0xC1w]
       (0x100100w, REPLICATE 7 0w ++ [0x200FF8w], [0xAAw; 0x80w],
        0w, [], 0w, perm T T F, perm T T F)) = Fault Store
Proof
  CONV_TAC cv_eval
QED

Theorem gather_requires_readable_masked_lanes:
  step_cv CpuFault (word_flags 0w)
    (test_state [0xC4w; 0xE2w; 0x71w; 0x92w; 0x04w; 0x65w; 0x10w; 0w; 0x20w; 0w]
       (0x100100w, [], [0w; 0x80000000w; 0w; 0w; 0x100000000003w],
        0w, [], 0w, perm T T F, perm T T F)) = Fault Load
Proof
  CONV_TAC cv_eval
QED

Theorem vex_aesimc_xmm_only:
  execute_with ops cpu u (AvxInstr (VPbinop V256 AESIMC d v src)) len s = Fault Unsupported
Proof
  simp[execute_with_def, vex_pbinop_xmm_def]
QED

Theorem vex_pclmul_ymm_lanes:
  execute_with ops cpu u (AvxInstr (VPbinopImm V256 PCLMULQDQ d v src imm)) len s =
    case read_vex_vec ops s len 32 src of
      Fault f => Fault f
    | Next (lo, hi) =>
        Next (write_vex_vec ops V256 d
                (pimm_result 128 PCLMULQDQ (read_xmm ops s v) lo imm)
                (pimm_result 128 PCLMULQDQ (read_ymmh ops s v) hi imm) s
              with rip := s.rip + n2w len)
Proof
  Cases_on `src` >>
  simp[execute_with_def, vex_pimm_xmm_def, vex_imm_src_def, vex_high_imm_def]
QED

Theorem lea_ignores_segment:
  execute_with ops cpu u (Lea sz r (Segment seg a)) len s =
  execute_with ops cpu u (Lea sz r a) len s ∧
  execute_with ops cpu u (Lea sz r (Addr32 (Segment seg a))) len s =
  execute_with ops cpu u (Lea sz r (Addr32 a)) len s
Proof
  simp[execute_with_def]
QED

Theorem segment_addresses:
  ∀s:finite_state.
    s.fs_base = 0x200000w ∧ s.gs_base = 0x300000w ⇒
    address_of finite_storage s 0 (Segment FS (Addr32 (Mem NONE NONE 0w 0x100000010w))) = 0x200010w ∧
    address_of finite_storage s 0 (Segment GS (Addr32 (Mem NONE NONE 0w 0x100000010w))) = 0x300010w ∧
    cv_address_of s 0 (Segment FS (Addr32 (Mem NONE NONE 0w 0x100000010w))) = 0x200010w ∧
    cv_address_of s 0 (Segment GS (Addr32 (Mem NONE NONE 0w 0x100000010w))) = 0x300010w
Proof
  simp[address_of_def, cv_address_of_def]
QED
