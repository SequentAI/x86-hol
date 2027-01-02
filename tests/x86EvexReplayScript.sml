Theory x86EvexReplay
Ancestors x86TestHarness x86EvexCaseTypes
Libs cv_transLib wordsLib

Definition evex_seed_def:
  evex_seed ((zmm, masks, fs, gs, mxcsr, (st, cw, sw, tags)) : evex_snapshot) (s:finite_state) =
    s with
      <| xmm := put_many 0 (MAP (λv. (w2w v : word128)) (TAKE 16 zmm)) LN;
         ymmh := put_many 0 (MAP (λv. ((255 >< 128) v : word128)) (TAKE 16 zmm)) LN;
         zmmh := put_many 0 (MAP (λv. ((511 >< 256) v : 256 word)) (TAKE 16 zmm)) LN;
         zmm16 := put_many 0 (DROP 16 zmm) LN;
         opmask := put_many 0 masks LN;
         fs_base := fs; gs_base := gs; mxcsr := mxcsr;
         x87 := x87_init (put_many 0 st LN) with
           <|fcw := cw; fsw := sw && 0xC7FFw; top := w2w (sw >>> 11); tags := tags|> |>
End

Definition evex_snapshot_agrees_def:
  evex_snapshot_agrees ((zmm, masks, fs, gs, mxcsr, (st, cw, sw, tags)) : evex_snapshot)
                        (t:finite_state) ⇔
    GENLIST (λr. cv_read_zmm t (n2w r)) 32 = zmm ∧
    GENLIST (λk. cv_read_opmask t (n2w k)) 8 = masks ∧
    t.fs_base = fs ∧ t.gs_base = gs ∧ t.mxcsr = mxcsr ∧
    st_snapshot 8 0 t.x87.st = st ∧ t.x87.fcw = cw ∧
    x87_status_word t.x87 = sw ∧ t.x87.tags = tags ∧
    t.x87.fop = 0w ∧ t.x87.fip = 0w ∧ t.x87.fdp = 0w
End

Definition evex_agrees_def:
  (evex_agrees ((initial, observed, expected_fault, compare_fault_state,
                 code, input, Reached rip regs xmm bits mask, data, stack) : evex_case) ⇔
    let s = evex_seed initial (test_state code input);
        stop = if IS_SOME expected_fault then 0w else rip;
        (fault, t) = run_to CpuFault stop fuel (word_flags bits) s
    in
      fault = expected_fault ∧ t.rip = rip ∧
      (compare_fault_state ∨ fault = NONE ⇒
       outcome_agrees (Reached rip regs xmm bits mask) (NONE, t) ∧
       evex_snapshot_agrees observed t ∧ windows_agree data stack t)) ∧
  (evex_agrees (initial, observed, expected_fault, compare_fault_state,
               code, input, Faulted k, data, stack) ⇔ F)
End

val () = app cv_auto_trans [evex_seed_def, evex_snapshot_agrees_def, evex_agrees_def];
