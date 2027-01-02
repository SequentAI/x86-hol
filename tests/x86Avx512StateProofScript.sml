Theory x86Avx512StateProof
Ancestors x86Isa words

(* Change only the AVX-512 portion of the state. The map on ZMM0–15
   can be different for each register. *)
Definition map_vector_upper_def:
  map_vector_upper f g h (s:x86_state) : x86_state =
    s with <| zmmh := (λr. f r (s.zmmh r));
             zmm16 := g s.zmm16; opmask := h s.opmask |>
End

Triviality map_upper_reads:
  read_reg functional_storage (map_vector_upper f g h s) r = read_reg functional_storage s r ∧
  read_xmm functional_storage (map_vector_upper f g h s) r = read_xmm functional_storage s r ∧
  read_ymmh functional_storage (map_vector_upper f g h s) r = read_ymmh functional_storage s r ∧
  (map_vector_upper f g h s).rip = s.rip ∧
  (map_vector_upper f g h s).flags = s.flags ∧
  (map_vector_upper f g h s).df = s.df ∧
  (map_vector_upper f g h s).fs_base = s.fs_base ∧
  (map_vector_upper f g h s).gs_base = s.gs_base ∧
  (map_vector_upper f g h s).mxcsr = s.mxcsr ∧
  (map_vector_upper f g h s).x87 = s.x87 ∧
  (map_vector_upper f g h s).mem = s.mem ∧
  (map_vector_upper f g h s).perms = s.perms ∧
  (map_vector_upper f g h s).xmm = s.xmm ∧
  (map_vector_upper f g h s).ymmh = s.ymmh
Proof
  simp[read_reg_def, read_xmm_def, read_ymmh_def, map_vector_upper_def]
QED

Triviality map_upper_updates:
  write_reg functional_storage r v (map_vector_upper f g h s) =
    map_vector_upper f g h (write_reg functional_storage r v s) ∧
  write_xmm functional_storage r w (map_vector_upper f g h s) =
    map_vector_upper f g h (write_xmm functional_storage r w s) ∧
  write_ymmh functional_storage r w (map_vector_upper f g h s) =
    map_vector_upper f g h (write_ymmh functional_storage r w s) ∧
  (map_vector_upper f g h s with rip := p) = map_vector_upper f g h (s with rip := p) ∧
  (map_vector_upper f g h s with flags := fl) = map_vector_upper f g h (s with flags := fl) ∧
  (map_vector_upper f g h s with df := d) = map_vector_upper f g h (s with df := d) ∧
  (map_vector_upper f g h s with fs_base := p) = map_vector_upper f g h (s with fs_base := p) ∧
  (map_vector_upper f g h s with gs_base := p) = map_vector_upper f g h (s with gs_base := p) ∧
  (map_vector_upper f g h s with mxcsr := m) = map_vector_upper f g h (s with mxcsr := m) ∧
  (map_vector_upper f g h s with x87 := x) = map_vector_upper f g h (s with x87 := x) ∧
  (map_vector_upper f g h s with xmm := xmm) = map_vector_upper f g h (s with xmm := xmm) ∧
  (map_vector_upper f g h s with ymmh := ymmh) = map_vector_upper f g h (s with ymmh := ymmh) ∧
  (map_vector_upper f g h s with mem := m') = map_vector_upper f g h (s with mem := m')
Proof
  simp[map_vector_upper_def, write_reg_def, write_xmm_def, write_ymmh_def]
QED

Triviality map_upper_read_bytes:
  ∀n s a. read_bytes functional_storage n (map_vector_upper f g h s) a = read_bytes functional_storage n s a
Proof
  Induct >> simp[read_bytes_def, map_upper_reads]
QED

Triviality map_upper_access_ok:
  ∀n s a. access_ok functional_storage k n (map_vector_upper f g h s) a = access_ok functional_storage k n s a
Proof
  Induct >> simp[access_ok_def, map_upper_reads]
QED

Triviality map_upper_fetchable:
  ∀n s a. fetchable functional_storage n (map_vector_upper f g h s) a = fetchable functional_storage n s a
Proof
  Induct >> simp[fetchable_def, map_upper_reads]
QED

Triviality map_upper_write_bytes:
  ∀bs a s. write_bytes functional_storage bs a (map_vector_upper f g h s) =
           map_vector_upper f g h (write_bytes functional_storage bs a s)
Proof
  Induct >> simp[write_bytes_def, map_upper_reads, map_upper_updates]
QED

Triviality map_upper_write_masked_bytes:
  ∀n a v m s. write_masked_bytes functional_storage n a v m (map_vector_upper f g h s) =
              map_vector_upper f g h (write_masked_bytes functional_storage n a v m s)
Proof
  Induct >> simp[write_masked_bytes_def] >> rpt gen_tac >>
  IF_CASES_TAC >> simp[map_upper_write_bytes]
QED

Triviality map_upper_address:
  address_of functional_storage (map_vector_upper f g h s) len a = address_of functional_storage s len a
Proof
  Induct_on `a` >> simp[address_of_def, map_upper_reads] >>
  rpt gen_tac >> rpt CASE_TAC >> simp[map_upper_reads]
QED

val result_map = DB.fetch "x86Isa" "x86_resultMAP_thm";

Triviality case_map_upper_result:
  (case x86_resultMAP (map_vector_upper f g h) r of Next t => k t | Fault e => j e) =
    (case r of Next t => k (map_vector_upper f g h t) | Fault e => j e)
Proof
  Cases_on `r` >> simp[result_map]
QED

(* Distribute a result map over the executor's branches without evaluating operands. *)
val map_result_simps =
  [result_map, case_map_upper_result, LET_THM, pairTheory.UNCURRY,
   Q.ISPEC `x86_resultMAP (map_vector_upper f g h)` COND_RAND,
   Q.ISPEC `x86_resultMAP (map_vector_upper f g h)` (TypeBase.case_rand_of ``:'a x86_result``),
   Q.ISPEC `x86_resultMAP (map_vector_upper f g h)` (TypeBase.case_rand_of ``:'a option``),
   Q.ISPEC `x86_resultMAP (map_vector_upper f g h)` (TypeBase.case_rand_of ``:'a # 'b``),
   Q.ISPEC `map_vector_upper f g h` COND_RAND];

Triviality map_upper_read_operands:
  read_operand functional_storage sz (map_vector_upper f g h s) len d =
    read_operand functional_storage sz s len d ∧
  mmx_read_q functional_storage (map_vector_upper f g h s) len d = mmx_read_q functional_storage s len d ∧
  read_aligned_xmm functional_storage (map_vector_upper f g h s) len d =
    read_aligned_xmm functional_storage s len d ∧
  read_sha_xmm functional_storage cpu op (map_vector_upper f g h s) len d =
    read_sha_xmm functional_storage cpu op s len d ∧
  read_vex_vec functional_storage (map_vector_upper f g h s) len n d =
    read_vex_vec functional_storage s len n d ∧
  read_vec functional_storage (map_vector_upper f g h s) len n d = read_vec functional_storage s len n d
Proof
  Cases_on `d` >>
  simp[read_operand_def, mmx_read_q_def, read_aligned_xmm_def, read_sha_xmm_def,
       read_vex_vec_def, read_vec_def, load_def, load128_def, map_upper_reads,
       map_upper_address, map_upper_read_bytes, map_upper_access_ok]
QED

Triviality map_upper_read_gather:
  read_gather functional_storage (map_vector_upper f g h s) shape a d m =
    read_gather functional_storage s shape a d m
Proof
  Cases_on `shape` >> simp[read_gather_def, gather_layout_def, gather_load_def, load_def,
      map_upper_reads, map_upper_address, map_upper_read_bytes, map_upper_access_ok]
QED

Triviality map_upper_segment_base:
  segment_base seg (map_vector_upper f g h s) = segment_base seg s
Proof
  Cases_on `seg` >> simp[segment_base_def] >>
  Cases_on `x` >> simp[segment_base_def, map_upper_reads]
QED

Triviality map_upper_write_operands:
  write_operand functional_storage sz (map_vector_upper f g h s) len d v =
    x86_resultMAP (map_vector_upper f g h) (write_operand functional_storage sz s len d v) ∧
  mmx_write_q functional_storage len d v (map_vector_upper f g h s) =
    x86_resultMAP (map_vector_upper f g h) (mmx_write_q functional_storage len d v s)
Proof
  Cases_on `d` >>
  simp([write_operand_def, write_sized_def, mmx_write_q_def, store_def, map_upper_reads,
        map_upper_updates, map_upper_access_ok, map_upper_address, map_upper_write_bytes] @
       map_result_simps)
QED

Triviality map_upper_next_rip:
  next_rip len (x86_resultMAP (map_vector_upper f g h) r) =
    x86_resultMAP (map_vector_upper f g h) (next_rip len r)
Proof
  Cases_on `r` >> simp[result_map, next_rip_def, map_upper_reads, map_upper_updates]
QED

Triviality map_upper_store:
  store functional_storage n a v (map_vector_upper f g h s) =
    x86_resultMAP (map_vector_upper f g h) (store functional_storage n a v s) ∧
  store80 functional_storage a w (map_vector_upper f g h s) =
    x86_resultMAP (map_vector_upper f g h) (store80 functional_storage a w s) ∧
  store128 functional_storage a x (map_vector_upper f g h s) =
    x86_resultMAP (map_vector_upper f g h) (store128 functional_storage a x s)
Proof
  simp([store_def, store80_def, store128_def, map_upper_access_ok, map_upper_write_bytes] @
       map_result_simps)
QED

Triviality map_upper_push:
  push functional_storage sz v (map_vector_upper f g h s) =
    x86_resultMAP (map_vector_upper f g h) (push functional_storage sz v s)
Proof
  simp[push_def, map_upper_reads, map_upper_store] >>
  Cases_on `store functional_storage (size_bytes sz) (read_reg functional_storage s 4w - n2w (size_bytes sz)) v s` >>
  simp[result_map, map_upper_updates]
QED

Triviality map_upper_enter_frames:
  ∀k fp s. enter_frames functional_storage sz k fp (map_vector_upper f g h s) =
           x86_resultMAP (map_vector_upper f g h) (enter_frames functional_storage sz k fp s)
Proof
  Induct >> simp[enter_frames_def, result_map] >> rpt gen_tac >>
  `load functional_storage (size_bytes sz) (fp - n2w (size_bytes sz)) (map_vector_upper f g h s) =
   load functional_storage (size_bytes sz) (fp - n2w (size_bytes sz)) s`
    by simp[load_def, map_upper_access_ok, map_upper_read_bytes] >>
  simp[map_upper_push] >>
  Cases_on `load functional_storage (size_bytes sz) (fp - n2w (size_bytes sz)) s` >>
  simp[result_map, map_upper_push] >>
  rename1 `load functional_storage _ _ s = SOME v` >>
  Cases_on `push functional_storage sz v s` >> simp[result_map]
QED

Triviality map_upper_store_vex:
  store_vex_vec functional_storage vl a lo hi (map_vector_upper f g h s) =
    x86_resultMAP (map_vector_upper f g h) (store_vex_vec functional_storage vl a lo hi s)
Proof
  simp[store_vex_vec_def, map_upper_store] >>
  Cases_on `store128 functional_storage a lo s` >> simp(map_upper_store :: map_result_simps)
QED

Triviality map_upper_x87_record:
  x87_record_result functional_storage len (map_vector_upper f g h s) operand
    (x86_resultMAP (map_vector_upper f g h) r) =
  x86_resultMAP (map_vector_upper f g h) (x87_record_result functional_storage len s operand r)
Proof
  Cases_on `r` >> simp[result_map, x87_record_last_def, map_upper_reads, map_upper_read_bytes] >>
  rpt (BasicProvers.PURE_CASE_TAC >> simp[map_upper_reads, map_upper_address, map_upper_updates])
QED

Triviality map_upper_write_vex:
  (∀r. f r 0w = 0w) ⇒
  write_vex_vec functional_storage vl d lo hi (map_vector_upper f g h s) =
    map_vector_upper f g h (write_vex_vec functional_storage vl d lo hi s)
Proof
  rw[write_vex_vec_def, write_xmm_def, write_ymmh_def, functional_storage_def,
     map_vector_upper_def, x86_machine_component_equality, FUN_EQ_THM,
     combinTheory.APPLY_UPDATE_THM] >> IF_CASES_TAC >> simp[]
QED

(* These instruction families can write the legacy bank through VEX. *)
Definition may_clear_zmmh_def:
  may_clear_zmmh i ⇔
    case i of
      AvxInstr _ => T
    | SimdExt ext =>
        (case ext of Sha _ _ _ _ => F | Gfni _ _ _ _ => F | _ => T)
    | _ => F
End

val map_upper_simps =
  [map_upper_reads, map_upper_updates, map_upper_read_bytes, map_upper_access_ok,
   map_upper_write_bytes, map_upper_write_masked_bytes, map_upper_address,
   map_upper_read_operands, map_upper_write_operands, map_upper_read_gather,
   map_upper_segment_base, map_upper_store, map_upper_push, map_upper_enter_frames,
   map_upper_store_vex, map_upper_write_vex,
   GSYM map_upper_x87_record, GSYM map_upper_next_rip] @ map_result_simps;

Triviality map_upper_string:
  string_step functional_storage u op sz a32 seg (map_vector_upper f g h s) =
    x86_resultMAP (map_vector_upper f g h) (string_step functional_storage u op sz a32 seg s)
Proof
  Cases_on `op` >>
  simp([string_step_def, load_def, write_sized_def] @ map_upper_simps)
QED

Triviality map_upper_x87_bcd_write:
  x87_bcd_write functional_storage u a calc len (map_vector_upper f g h s) =
    x86_resultMAP (map_vector_upper f g h) (x87_bcd_write functional_storage u a calc len s)
Proof
  PairCases_on `calc` >> simp(x87_bcd_write_def :: map_upper_simps)
QED

Triviality map_upper_vfp:
  (∀r. f r 0w = 0w) ⇒
  execute_vfp functional_storage layout op d v src len (map_vector_upper f g h s) =
    x86_resultMAP (map_vector_upper f g h)
      (execute_vfp functional_storage layout op d v src len s)
Proof
  Cases_on `layout` >> strip_tac >>
  simp([execute_vfp_def, write_vfp_def, pairTheory.UNCURRY_DEF] @ map_upper_simps)
QED

Triviality map_upper_write_vcvtps2ph:
  (∀r. f r 0w = 0w) ⇒
  write_vcvtps2ph functional_storage vl dst v raised len (map_vector_upper f g h s) =
    x86_resultMAP (map_vector_upper f g h)
      (write_vcvtps2ph functional_storage vl dst v raised len s)
Proof
  Cases_on `dst` >> Cases_on `vl` >> strip_tac >>
  simp([write_vcvtps2ph_def, write_vfp_def] @ map_upper_simps)
QED

(* Tier-5 instructions, including its VEX-encoded mask instructions,
   use the AVX-512 payload. *)
Definition pre_avx512_def:
  pre_avx512 i ⇔ case i of Avx512Instr _ => F | _ => T
End

Definition pre_avx512_step_def:
  pre_avx512_step s ⇔
    ∀i len.
      decode (read_bytes functional_storage (fetchable functional_storage 15 s s.rip) s s.rip) =
        Decoded i len ⇒ pre_avx512 i
End

Triviality pre_avx512_step_map:
  pre_avx512_step (map_vector_upper f g h s) ⇔ pre_avx512_step s
Proof
  simp[pre_avx512_step_def, map_upper_reads, map_upper_fetchable, map_upper_read_bytes]
QED

Theorem execute_map_vector_upper:
  pre_avx512 i ∧ (may_clear_zmmh i ⇒ ∀r. f r 0w = 0w) ⇒
  execute_with functional_storage cpu u i len (map_vector_upper f g h s) =
    x86_resultMAP (map_vector_upper f g h) (execute_with functional_storage cpu u i len s)
Proof
  Cases_on `i` >>
  TRY (rename1 `X87Instr x` >> Cases_on `x`) >>
  TRY (rename1 `SseInstr x` >> Cases_on `x`) >>
  TRY (rename1 `AvxInstr x` >> Cases_on `x`) >>
  TRY (rename1 `SimdExt x` >> Cases_on `x`) >>
  TRY (rename1 `execute_with _ _ _ (Xchg _ dst src) _ _ = _` >>
       Cases_on `dst` >> Cases_on `src`) >>
  simp[pre_avx512_def, may_clear_zmmh_def] >> REWRITE_TAC[execute_with_def] >>
  (ALL_TAC >-
   (rpt strip_tac >>
    simp([pairTheory.UNCURRY_DEF, execute_simd_ext_def,
          load_def, load80_def, load128_def, write_sized_def,
          map_upper_string, maskmov_def, pcmpstr_result_def,
          execute_fp_arithmetic_def, map_upper_vfp, execute_vfma_def,
          execute_vfp_convert_def, execute_vcvtph2ps_def, execute_vcvtps2ph_def,
          map_upper_write_vcvtps2ph, write_vfp_def,
          x87_push_def, x87_arith_load_def, x87_arith_write_def, x87_compare_result_def,
          x87_push_float_def, x87_store_result_def, x87_extract_result_def,
          x87_remainder_write_def, x87_trans_execute_def, x87_trans_write_def,
          map_upper_x87_bcd_write, x87_save_env_mem_def, x87_restore_env_mem_def,
          fxsave_mem_def, fxrstor_mem_def] @ map_upper_simps) >>
    rpt (BasicProvers.PURE_CASE_TAC >> gvs(map_upper_simps)) >>
    rpt (pairarg_tac >> gvs(map_upper_simps)) >>
    gvs([map_upper_write_vcvtps2ph, write_vfp_def, x87_trans_write_def, x87_bcd_write_def] @
        map_upper_simps) >>
    simp[map_vector_upper_def, functional_storage_def, FUN_EQ_THM]))
QED

Theorem step_map_vector_upper:
  pre_avx512_step s ∧ (∀r. f r 0w = 0w) ⇒
  step cpu u (map_vector_upper f g h s) =
    x86_resultMAP (map_vector_upper f g h) (step cpu u s)
Proof
  strip_tac >>
  simp[step_def, step_with_def, map_upper_reads, map_upper_fetchable, map_upper_read_bytes] >>
  qabbrev_tac `n = fetchable functional_storage 15 s s.rip` >>
  Cases_on `decode (read_bytes functional_storage n s s.rip)` >>
  simp(map_result_simps @ [execute_map_vector_upper]) >>
  gvs[pre_avx512_step_def, Abbr `n`] >>
  IF_CASES_TAC >> simp[execute_map_vector_upper]
QED

Definition erase_avx512_def:
  erase_avx512 = map_vector_upper (λ_ _. 0w) (λ_ _. 0w) (λ_ _. 0w)
End

(* Equality after erasure is agreement on every original field. The result
   map leaves faults intact and erases only the new fields of successors. *)
Theorem step_agree_without_avx512:
  pre_avx512_step s ∧ erase_avx512 s = erase_avx512 t ⇒
  x86_resultMAP erase_avx512 (step cpu u s) =
    x86_resultMAP erase_avx512 (step cpu u t)
Proof
  rw[erase_avx512_def] >>
  `pre_avx512_step t` by metis_tac[pre_avx512_step_map] >>
  simp[GSYM step_map_vector_upper]
QED

Theorem execute_preserves_zmm16_opmask:
  pre_avx512 i ∧ execute_with functional_storage cpu u i len s = Next t ⇒
  t.zmm16 = s.zmm16 ∧ t.opmask = s.opmask
Proof
  strip_tac >>
  qspecl_then [`λr w. w`, `λ_. s.zmm16`, `λ_. s.opmask`]
    mp_tac (Q.GENL [`f`,`g`,`h`] (SPEC_ALL execute_map_vector_upper)) >>
  `map_vector_upper (λr w. w) (λ_. s.zmm16) (λ_. s.opmask) s = s`
    by simp[map_vector_upper_def, x86_machine_component_equality, FUN_EQ_THM] >>
  ASM_REWRITE_TAC [] >> simp[result_map, map_vector_upper_def, x86_machine_component_equality]
QED

Triviality legacy_preserves_zmmh:
  pre_avx512 i ∧ ¬may_clear_zmmh i ∧ execute_with functional_storage cpu u i len s = Next t ⇒
  t.zmmh = s.zmmh
Proof
  strip_tac >>
  qspecl_then [`λr w. s.zmmh r`, `I`, `I`]
    mp_tac (Q.GENL [`f`,`g`,`h`] (SPEC_ALL execute_map_vector_upper)) >>
  `map_vector_upper (λr w. s.zmmh r) I I s = s`
    by simp[map_vector_upper_def, x86_machine_component_equality, FUN_EQ_THM] >>
  ASM_REWRITE_TAC [] >>
  simp[result_map, map_vector_upper_def, x86_machine_component_equality, FUN_EQ_THM]
QED

(* Register destinations in bits 511:256 of the original sixteen registers,
   on successful execution. VGather also writes its vector mask operand. *)
Definition avx_zeroed_zmmh_def:
  avx_zeroed_zmmh i =
    case i of
      VPbinop _ _ d _ _ => {d}
    | VPbinopImm _ _ d _ _ _ => {d}
    | VPshiftImm _ _ d _ _ => {d}
    | VBlendv _ _ d _ _ _ => {d}
    | VVecLoad _ _ d _ => {d}
    | VVecMov _ d _ => {d}
    | VMovdXmm _ d _ => {d}
    | VPinsr _ d _ _ _ => {d}
    | VPcmpstr _ index _ _ _ => if index then ∅ else {0w}
    | VPerm2 d _ _ _ => {d}
    | VPerm32 d _ _ => {d}
    | VPerm64 d _ _ => {d}
    | VPermil _ _ d _ _ => {d}
    | VPermilImm _ _ d _ _ => {d}
    | VBroadcast _ _ d _ => {d}
    | VBroadcast128 d _ => {d}
    | VInsert128 d _ _ _ => {d}
    | VExtract128 dst _ _ => (case dst of RmReg d => {d} | _ => ∅)
    | VShiftVar _ _ d _ _ => {d}
    | VPblendd _ d _ _ _ => {d}
    | VMaskLoad _ _ d _ _ => {d}
    | VFpArith _ _ d _ _ => {d}
    | VFpMinMax _ _ d _ _ => {d}
    | VFpCmp _ d _ _ _ => {d}
    | VFpRound _ d _ _ _ => {d}
    | VFpHorizontal _ _ _ d _ _ => {d}
    | VFpDot _ d _ _ _ => {d}
    | VFpApprox _ _ d _ _ => {d}
    | VCvtPH2PS _ d _ => {d}
    | VCvtPS2PH _ _ dst _ => (case dst of RmReg d => {d} | _ => ∅)
    | VFpConvert _ _ d _ => {d}
    | VFpConvertScalar _ d _ _ => {d}
    | VFmaPacked _ _ _ _ d _ _ => {d}
    | VFmaScalar _ _ _ d _ _ => {d}
    | VCvtSI2Fp _ _ d _ _ => {d}
    | VGather _ d _ m => {d; m}
    | Vzeroupper => UNIV
    | Vzeroall => UNIV
    | _ => ∅
End

Definition zeroed_zmmh_def:
  zeroed_zmmh i =
    case i of
      AvxInstr avx => avx_zeroed_zmmh avx
    | SimdExt ext =>
        (case ext of VGfni _ _ d _ _ _ => {d}
                   | Vnni _ _ d _ _ => {d}
                   | VAesRound _ _ d _ _ => {d}
                   | _ => ∅)
    | _ => ∅
End

Theorem write_vex_vec_zmmh:
  (write_vex_vec functional_storage vl d lo hi s).zmmh r =
    if r = d then 0w else s.zmmh r
Proof
  Cases_on `r = d` >>
  simp[write_vex_vec_def, functional_storage_def, combinTheory.APPLY_UPDATE_THM]
QED

Triviality write_masked_bytes_zmmh:
  ∀n a v m s. (write_masked_bytes ops n a v m s).zmmh = s.zmmh
Proof
  Induct >> simp[write_masked_bytes_def] >> rpt gen_tac >>
  IF_CASES_TAC >> simp[write_bytes_vector_upper]
QED

Triviality vector_store_zmmh:
  (store functional_storage n a v s = Next t ⇒ t.zmmh = s.zmmh) ∧
  (store128 functional_storage a w s = Next t ⇒ t.zmmh = s.zmmh) ∧
  (store_vex_vec functional_storage vl a w hi s = Next t ⇒ t.zmmh = s.zmmh)
Proof
  simp[store_vex_vec_def, store128_def, store_def, AllCaseEqs()] >>
  rw[] >> gvs[store128_def, write_bytes_vector_upper, AllCaseEqs()]
QED

Triviality execute_vfp_zmmh:
  execute_vfp functional_storage layout op d v src len s = Next t ⇒
  t.zmmh r = if r = d then 0w else s.zmmh r
Proof
  Cases_on `layout` >>
  simp[execute_vfp_def, write_vfp_def, LET_THM] >>
  pairarg_tac >> gvs[AllCaseEqs()] >>
  rw[] >> Cases_on `r = d` >> gvs[write_vex_vec_zmmh]
QED

Triviality next_rip_next:
  next_rip len res = Next t ⇔ ∃s. res = Next s ∧ t = s with rip := s.rip + n2w len
Proof
  Cases_on `res` >> simp[next_rip_def, EQ_SYM_EQ]
QED

Triviality write_vcvtps2ph_zmmh:
  write_vcvtps2ph functional_storage vl dst v raised len s = Next t ⇒
  t.zmmh r = if r ∈ (case dst of RmReg d => {d} | _ => ∅) then 0w else s.zmmh r
Proof
  Cases_on `dst` >> Cases_on `vl` >>
  rw[write_vcvtps2ph_def, write_vfp_def, next_rip_next] >>
  gvs[write_vex_vec_zmmh] >> imp_res_tac vector_store_zmmh >> gvs[]
QED

Triviality zero_zmmh_functional:
  functional_storage.zero_zmmh = (λ_. 0w)
Proof
  simp[functional_storage_def]
QED

Triviality execute_avx_zmmh:
  execute_avx functional_storage cpu u i len s = Next t ⇒
  t.zmmh r = if r ∈ avx_zeroed_zmmh i then 0w else s.zmmh r
Proof
  Cases_on `i` >>
  (ALL_TAC >-
   (simp[avx_zeroed_zmmh_def, execute_avx_def, LET_THM, pairTheory.UNCURRY_DEF,
         execute_vfp_convert_def, execute_vfma_def, execute_vcvtph2ps_def,
         execute_vcvtps2ph_def, write_vfp_def, pcmpstr_result_def,
         AllCaseEqs(), next_rip_next, write_vex_vec_zmmh, write_masked_bytes_zmmh] >>
    rpt strip_tac >>
    gvs[write_vex_vec_zmmh, write_masked_bytes_zmmh] >>
    rpt (pairarg_tac >> gvs[AllCaseEqs()]) >>
    rpt (BasicProvers.PURE_CASE_TAC >> gvs[next_rip_def, write_vex_vec_zmmh]) >>
    imp_res_tac vector_store_zmmh >> gvs[] >>
    imp_res_tac execute_vfp_zmmh >> gvs[] >>
    imp_res_tac write_vcvtps2ph_zmmh >> gvs[] >>
    simp[write_vex_vec_zmmh, write_sized_def, write_reg_def, zero_zmmh_functional] >>
    rpt (IF_CASES_TAC >> gvs[write_vex_vec_zmmh])))
QED

Theorem execute_zeroed_zmmh:
  pre_avx512 i ∧ execute_with functional_storage cpu u i len s = Next t ⇒
  t.zmmh r = if r ∈ zeroed_zmmh i then 0w else s.zmmh r
Proof
  Cases_on `may_clear_zmmh i`
  >- (Cases_on `i` >> gvs[pre_avx512_def, may_clear_zmmh_def, zeroed_zmmh_def, execute_with_dispatch_def]
      >- (rename1 `execute_simd_ext _ _ ext _ _ = _` >> Cases_on `ext` >> gvs[] >>
          rw[execute_simd_ext_def, AllCaseEqs()] >>
          simp[write_vex_vec_zmmh] >> rpt (IF_CASES_TAC >> gvs[]))
      >- (strip_tac >> metis_tac[execute_avx_zmmh])) >>
  strip_tac >>
  `t.zmmh = s.zmmh` by metis_tac[legacy_preserves_zmmh] >>
  `zeroed_zmmh i = ∅` suffices_by simp[] >>
  Cases_on `i` >> gvs[may_clear_zmmh_def, zeroed_zmmh_def] >>
  rename1 `execute_with _ _ _ (SimdExt ext) _ _ = _` >> Cases_on `ext` >> gvs[]
QED

Theorem step_avx512_upper:
  pre_avx512_step s ∧ step cpu u s = Next t ⇒
  ∃i len.
    decode (read_bytes functional_storage (fetchable functional_storage 15 s s.rip) s s.rip) =
      Decoded i len ∧
    (∀r. t.zmmh r = if r ∈ zeroed_zmmh i then 0w else s.zmmh r) ∧
    t.zmm16 = s.zmm16 ∧ t.opmask = s.opmask
Proof
  rw[step_def, step_with_def, LET_THM, AllCaseEqs(), pre_avx512_step_def] >>
  first_x_assum drule >> strip_tac >>
  imp_res_tac execute_preserves_zmm16_opmask >>
  imp_res_tac execute_zeroed_zmmh >> gvs[] >>
  metis_tac[]
QED
