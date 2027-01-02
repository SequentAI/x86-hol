Theory x86EvexRegression
Ancestors x86Isa x86IsaCv x86TestHarness
Libs cv_transLib wordsLib

Theorem evex_displacement_and_high_registers:
  decode [0x62w;0x01w;0x64w;0xC9w;0x58w;0xC3w] =
    Decoded (Avx512Instr (EvexAddF Evex512 F (EvexZero 1w) 24w 3w (EvexReg 27w))) 6 ∧
  decode [0x62w;0xF1w;0xF5w;0x39w;0xD4w;0x40w;0xFFw] =
    Decoded (Avx512Instr (EvexAddI Evex256 T (EvexMerge 1w) 0w 1w
                         (EvexBroadcast (Mem (SOME 0w) NONE 0w (-8w))))) 7 ∧
  decode [0x64w;0x67w;0x62w;0xF1w;0x74w;0x49w;0x58w;0x44w;0x53w;0xFFw] =
    Decoded (Avx512Instr (EvexAddF Evex512 F (EvexMerge 1w) 0w 1w
                         (EvexMem (Segment FS (Addr32 (Mem (SOME 3w) (SOME 2w) 1w (-64w))))))) 10
Proof
  rpt conj_tac >> CONV_TAC (LAND_CONV cv_eval) >> EVAL_TAC
QED

Theorem evex_rejects_prefixes_and_decorators:
  EVERY (λbs. decode bs = Rejected)
    [[0x62w;0xF1w;0x74w;0xC8w;0x58w;0xC2w];
     [0x62w;0xF1w;0x74w;0x68w;0x58w;0xC2w];
     [0x62w;0xF1w;0x75w;0x59w;0xFEw;0xC2w];
     [0x62w;0xF1w;0x7Ew;0xC9w;0x7Fw;0x07w];
     [0x62w;0xF1w;0x76w;0x49w;0x6Fw;0xC2w];
     [0x62w;0xF9w;0x74w;0x49w;0x58w;0x40w;0xFFw];
     [0x62w;0xF1w;0x70w;0x49w;0x58w;0xC2w];
     [0x40w;0x67w;0x62w;0xF1w;0x74w;0x48w;0x58w;0xC2w];
     [0xF0w;0x62w;0xF1w;0x74w;0x48w;0x58w;0xC2w];
     [0x66w;0x62w;0xF1w;0x74w;0x48w;0x58w;0xC2w];
     REPLICATE 10 0x2Ew ++ [0x62w;0xF1w;0x74w;0x48w;0x58w;0xC2w]]
Proof
  simp[] >> EVAL_TAC
QED

Theorem opmask_register_extensions_and_shift_immediate:
  decode [0xC4w;0xC1w;0x74w;0x41w;0xC1w] =
    Decoded (Avx512Instr (KBinary KAnd S16 0w 1w 1w)) 5 ∧
  decode [0xC5w;0x74w;0x41w;0xC1w] = Rejected ∧
  decode [0xC5w;0xB4w;0x41w;0xC1w] = Rejected ∧
  decode [0xC4w;0xE3w;0x79w;0x32w;0xC1w] = Truncated
Proof
  rpt conj_tac >> CONV_TAC (LAND_CONV cv_eval) >> EVAL_TAC
QED

Definition evex_test_state_def:
  evex_test_state code base (lo:word128 list) (hi:512 word list) mask mxcsr : finite_state =
    x86_machine (insert 7 base LN) (put_many 0 lo LN) LN
      0w 0w 0w (word_flags 0w) F mxcsr (x87_init LN)
      (put_many 0 code LN)
      (fill (w2n base) 4 (perm T T F) (fill 0 (LENGTH code) (perm T F T) LN))
      LN (put_many 0 hi LN) (insert 1 mask LN)
End

Definition evex_observe_reg_def:
  evex_observe_reg r s =
    case step_cv CpuFault (word_flags 0w) s of
      Fault f => Fault f
    | Next t => Next (cv_read_zmm t r, t.mxcsr, t.rip)
End

Definition evex_observe_store_def:
  evex_observe_store s =
    case step_cv CpuFault (word_flags 0w) s of
      Fault f => Fault f
    | Next t => Next (cv_read_bytes 8 t 4092w, t.rip)
End

val () = app cv_auto_trans [evex_test_state_def, evex_observe_reg_def, evex_observe_store_def];

Definition evex_step_at_page_end_def:
  evex_step_at_page_end code =
    let start = 4096 - LENGTH code;
        s = evex_test_state [] 4096w [] [] 0w 0w
    in step_cv CpuFault (word_flags 0w)
         (s with <|rip := n2w start;
                   mem := put_many start code LN;
                   perms := fill start (LENGTH code) (perm T F T) LN|>)
End

val () = cv_auto_trans evex_step_at_page_end_def;

Theorem evex_recognizes_invalid_prefix_before_fetch:
  evex_step_at_page_end [0x62w;0xF0w] = Fault Unsupported ∧
  evex_step_at_page_end [0x62w;0xF9w] = Fault Unsupported ∧
  evex_step_at_page_end [0x62w;0xF1w;0x70w] = Fault Unsupported ∧
  evex_step_at_page_end [0x62w;0xF1w;0x76w] = Fault Unsupported ∧
  evex_step_at_page_end [0x62w;0xF1w;0x7Fw] = Fault Unsupported ∧
  evex_step_at_page_end [0x62w;0xF1w;0xF4w] = Fault Unsupported ∧
  evex_step_at_page_end [0x62w;0xF1w;0x75w] = Fault Fetch ∧
  evex_step_at_page_end [0x62w;0xF1w;0x74w;0xC8w] = Fault Unsupported ∧
  evex_step_at_page_end [0x62w;0xF1w;0x74w;0x68w] = Fault Unsupported ∧
  evex_step_at_page_end [0x62w;0xF1w;0x7Ew;0x40w] = Fault Unsupported ∧
  evex_step_at_page_end [0x62w;0xF1w;0x7Ew;0x58w] = Fault Unsupported ∧
  evex_step_at_page_end [0x62w;0xF1w;0xF5w;0x78w] = Fault Fetch ∧
  evex_step_at_page_end [0x62w;0xF1w;0x74w;0xC8w;0x58w] = Fault Unsupported ∧
  evex_step_at_page_end [0x62w;0xF1w;0x76w;0x48w;0x6Fw] = Fault Unsupported ∧
  evex_step_at_page_end [0x62w;0xF1w;0x7Ew;0x40w;0x6Fw] = Fault Unsupported ∧
  evex_step_at_page_end [0x62w;0xF1w;0x7Ew;0x58w;0x6Fw] = Fault Unsupported ∧
  evex_step_at_page_end [0x62w;0xF1w;0x7Ew;0x68w;0x6Fw] = Fault Unsupported ∧
  evex_step_at_page_end [0x62w;0xF1w;0x75w;0x68w;0xFEw] = Fault Unsupported ∧
  evex_step_at_page_end [0x62w;0xF1w;0x74w;0x68w;0x58w] = Fault Unsupported ∧
  evex_step_at_page_end [0x62w;0xF1w;0x74w;0x78w;0x58w] = Fault Fetch ∧
  evex_step_at_page_end [0x62w;0xF1w;0x74w;0x48w;0x58w] = Fault Fetch
Proof
  rpt conj_tac >>~-
  ([`evex_step_at_page_end _ = _`], CONV_TAC cv_eval)
QED

Theorem evex_add_alias_and_predication:
  evex_observe_reg 16w
    (evex_test_state [0x62w;0xA1w;0x7Dw;0x41w;0xFEw;0xC2w] 4092w []
      [0x700000006w;0w;0x100000002w] 1w 0w) = Next (0x700000008w,0w,6w) ∧
  evex_observe_reg 16w
    (evex_test_state [0x62w;0xA1w;0x75w;0x89w;0xFEw;0xC2w] 4092w []
      [0x100000000000000000000000700000006w;0w;0x100000002w] 1w 0w) = Next (2w,0w,6w) ∧
  evex_observe_reg 16w
    (evex_test_state [0x62w;0xA1w;0x75w;0x28w;0xFEw;0xC2w] 4092w []
      [0w;0w;0x100000002w] 0w 0w) = Next (0x100000002w,0w,6w)
Proof
  rpt conj_tac >> CONV_TAC cv_eval
QED

Theorem evex_fp_only_raises_active_unsuppressed_exceptions:
  evex_observe_reg 0w
    (evex_test_state [0x62w;0xF1w;0x74w;0x79w;0x58w;0xC2w] 4092w
      [0w;0x7F800001w;0w] [] 1w 0w) = Next (0x7FC00001w,0w,6w) ∧
  evex_observe_reg 0w
    (evex_test_state [0x62w;0xF1w;0x74w;0x49w;0x58w;0xC2w] 4092w
      [0w;0x7F800001w;0w] [] 1w 0w) = Fault Unsupported ∧
  evex_observe_reg 0w
    (evex_test_state [0x62w;0xF1w;0x74w;0x49w;0x58w;0xC2w] 4092w
      [0w;0x7F800001w;0w] [] 2w 0w) = Next (0w,0w,6w) ∧
  evex_observe_reg 0w
    (evex_test_state [0x62w;0xF1w;0xF5w;0x59w;0x58w;0xC2w] 4092w
      [0w;0x3FF0000000000000w;0x3CA0000000000000w] [] 1w 0w) =
    Next (0x3FF0000000000001w,0w,6w)
Proof
  rpt conj_tac >> CONV_TAC cv_eval
QED

Theorem evex_fp_exact_underflow:
  evex_observe_reg 0w
    (evex_test_state [0x62w;0xF1w;0x74w;0x49w;0x58w;0xC2w] 4092w
      [0w;0x00C00000w;0x80800000w] [] 1w 0x1780w) = Fault Unsupported ∧
  evex_observe_reg 0w
    (evex_test_state [0x62w;0xF1w;0xF5w;0x49w;0x58w;0xC2w] 4092w
      [0w;0x0018000000000000w;0x8010000000000000w] [] 1w 0x1780w) = Fault Unsupported ∧
  evex_observe_reg 0w
    (evex_test_state [0x62w;0xF1w;0x74w;0x49w;0x58w;0xC2w] 4092w
      [0w;0x00C00000w;0x80800000w] [] 1w 0x1F80w) = Next (0x00400000w,0x1F80w,6w) ∧
  evex_observe_reg 0w
    (evex_test_state [0x62w;0xF1w;0x74w;0x49w;0x58w;0xC2w] 4092w
      [0w;0x00C00000w;0x80800000w] [] 2w 0x1780w) = Next (0w,0x1780w,6w) ∧
  evex_observe_reg 0w
    (evex_test_state [0x62w;0xF1w;0x74w;0x59w;0x58w;0xC2w] 4092w
      [0w;0x00C00000w;0x80800000w] [] 1w 0x1780w) = Next (0x00400000w,0x1780w,6w) ∧
  evex_observe_reg 0w
    (evex_test_state [0x62w;0xF1w;0x74w;0x59w;0x58w;0xC2w] 4092w
      [0w;0x00C00000w;0x80800000w] [] 1w 0x9780w) = Next (0w,0x9780w,6w)
Proof
  rpt conj_tac >> CONV_TAC cv_eval
QED

Theorem evex_move_checks_active_lanes_and_alignment:
  evex_observe_store
    (evex_test_state [0x62w;0xF1w;0x7Ew;0x49w;0x7Fw;0x07w] 4092w
      [0x8877665544332211w] [] 1w 0w) = Next ([0x11w;0x22w;0x33w;0x44w;0w;0w;0w;0w],6w) ∧
  evex_observe_store
    (evex_test_state [0x62w;0xF1w;0x7Ew;0x49w;0x7Fw;0x07w] 4092w
      [0x8877665544332211w] [] 2w 0w) = Fault Store ∧
  evex_observe_reg 0w
    (evex_test_state [0x62w;0xF1w;0x7Ew;0xC9w;0x6Fw;0x07w] 4092w
      [0x8877665544332211w] [] 0w 0w) = Next (0w,0w,6w) ∧
  evex_observe_store
    (evex_test_state [0x62w;0xF1w;0x7Dw;0x49w;0x7Fw;0x07w] 4092w
      [0x8877665544332211w] [] 1w 0w) = Fault Alignment ∧
  evex_observe_reg 0w
    (evex_test_state [0x62w;0xF1w;0x7Dw;0x49w;0x6Fw;0x07w] 4032w
      [0x8877665544332211w] [] 1w 0w) = Next (0x8877665500000000w,0w,6w)
Proof
  rpt conj_tac >> CONV_TAC cv_eval
QED

Theorem evex_aligned_move_with_no_active_lanes:
  evex_observe_reg 0w
    (evex_test_state [0x62w;0xF1w;0x7Dw;0xC9w;0x6Fw;0x07w] 4092w
      [0x8877665544332211w] [] 0w 0w) = Next (0w,0w,6w) ∧
  evex_observe_store
    (cv_write_bytes [0xAAw] 4092w
      (evex_test_state [0x62w;0xF1w;0x7Dw;0x49w;0x7Fw;0x07w] 4092w
        [0x8877665544332211w] [] 0w 0w)) =
    Next ([0xAAw;0w;0w;0w;0w;0w;0w;0w],6w) ∧
  evex_observe_reg 0w
    (evex_test_state [0x62w;0xF1w;0x7Dw;0x09w;0x6Fw;0x07w] 4092w
      [0x8877665544332211w] [] 0x10w 0w) = Next (0x8877665544332211w,0w,6w) ∧
  evex_observe_store
    (cv_write_bytes [0xAAw] 4092w
      (evex_test_state [0x62w;0xF1w;0x7Dw;0x29w;0x7Fw;0x07w] 4092w
        [0x8877665544332211w] [] 0x100w 0w)) =
    Next ([0xAAw;0w;0w;0w;0w;0w;0w;0w],6w) ∧
  evex_observe_reg 0w
    (evex_test_state [0x62w;0xF1w;0x7Dw;0x09w;0x6Fw;0x07w] 4092w
      [0x8877665544332211w] [] 0x11w 0w) = Fault Alignment
Proof
  rpt conj_tac >>~- ([`_ = _`], CONV_TAC cv_eval)
QED

Theorem evex_broadcast_reads_for_active_lanes:
  evex_observe_reg 0w
    (cv_write_bytes [7w] 4092w
      (evex_test_state [0x62w;0xF1w;0x75w;0x99w;0xFEw;0x07w] 4092w
        [0w;0x1000000000000000000000000w] [] 8w 0w)) =
    Next (0x8000000000000000000000000w,0w,6w) ∧
  evex_observe_reg 0w
    (evex_test_state [0x62w;0xF1w;0x75w;0x99w;0xFEw;0x47w;0x01w] 4092w
      [0x1234w;0w] [] 0x10w 0w) = Next (0w,0w,7w)
Proof
  rpt conj_tac >>~- ([`_ = _`], CONV_TAC cv_eval)
QED
