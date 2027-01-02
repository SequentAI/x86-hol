(* An executable instance of x86Isa over sparse maps, translated for cv_eval,
   with a kernel-checked refinement of the function-valued step. *)
Theory x86IsaCv
Ancestors x86Isa x86X87Arith x86X87Image x86Sha binary80 binaryFloatRound x86Aes x86Fp
          binary_ieee machine_ieee RoundOp Mult tables words cv_std sptree
Libs cv_transLib wordsLib

Type finite_state = ``:(word80 spt, word64 spt, word8 spt, perm spt, word128 spt,
                        256 word spt, 512 word spt, word64 spt) x86_machine``

Datatype:
  finite_x87 = <|
    trans : ((x87_trans # word16 # word80 # word80) # (word80 # word80 # word16 # bool)) list;
    partial : ((bool # word80 # word80) # word80) list;
    invalid_bcd : (word80 # word80) list;
    save_pointers : ((x87_image_format # bool # x87_pointers # x87_save_context) # x87_pointers) list;
    save_selectors : ((x87_image_format # bool # x87_pointers # x87_save_context) # (word16 # word16)) list;
    save_mxcsr_mask : word32 option
  |>
End

Datatype:
  finite_cpu = CpuFault | CpuDeFacto
             | CpuApprox ((word32 # word32) list) ((word32 # word32) list)
             | CpuPauseRexB bool
             | CpuX87 finite_x87
             | CpuSha ((sha_op # bool) list)
End

Definition x87_profile_value_def:
  x87_profile_value profile op cw a b =
    OPTION_MAP (λ(v, extra, flags, up). (v, flags, up)) (ALOOKUP profile.trans (op, cw, a, b))
End

Definition abstract_cpu_def:
  abstract_cpu CpuFault = default_cpu ∧
  abstract_cpu CpuDeFacto =
    default_cpu with <| bit_scan_zero := (λrev sz d. SOME d);
                        bswap16 := (λv. SOME 0w) |> ∧
  abstract_cpu (CpuApprox rcp rsqrt) =
    default_cpu with <| rcp32 := ALOOKUP rcp; rsqrt32 := ALOOKUP rsqrt |> ∧
  abstract_cpu (CpuPauseRexB pause) =
    default_cpu with <| pause_rexb := SOME pause |> ∧
  abstract_cpu (CpuX87 profile) =
    default_cpu with
      <| fsin := (λcw a. x87_profile_value profile X87Sin cw a 0w);
         fcos := (λcw a. x87_profile_value profile X87Cos cw a 0w);
         fsincos := (λcw a. ALOOKUP profile.trans (X87SinCos, cw, a, 0w));
         fptan := (λcw a. ALOOKUP profile.trans (X87Tan,cw,a,0w));
         fpatan := x87_profile_value profile X87Atan;
         f2xm1 := (λcw a. x87_profile_value profile X87Exp2m1 cw a 0w);
         fyl2x := x87_profile_value profile X87Log2;
         fyl2xp1 := x87_profile_value profile X87Log2p1;
         fprem_partial := (λnearest a b. ALOOKUP profile.partial (nearest,a,b));
         fbld_invalid := ALOOKUP profile.invalid_bcd;
         x87_save_pointers := (λformat pending prior context.
           ALOOKUP profile.save_pointers (format,pending,prior,context));
         x87_save_selectors := (λformat pending prior context.
           ALOOKUP profile.save_selectors (format,pending,prior,context));
         mxcsr_mask := profile.save_mxcsr_mask |> ∧
  abstract_cpu (CpuSha rules) =
    default_cpu with sha_unaligned := ALOOKUP rules
End

Triviality abstract_cpu_x87:
  (abstract_cpu c).fprem_partial nearest a b =
    (case c of CpuX87 p => ALOOKUP p.partial (nearest,a,b) | _ => NONE) ∧
  (abstract_cpu c).fbld_invalid w =
    (case c of CpuX87 p => ALOOKUP p.invalid_bcd w | _ => NONE) ∧
  (abstract_cpu c).x87_save_pointers format pending prior context =
    (case c of CpuX87 p => ALOOKUP p.save_pointers (format,pending,prior,context) | _ => NONE) ∧
  (abstract_cpu c).x87_save_selectors format pending prior context =
    (case c of CpuX87 p => ALOOKUP p.save_selectors (format,pending,prior,context) | _ => NONE) ∧
  (abstract_cpu c).mxcsr_mask =
    (case c of CpuX87 p => p.save_mxcsr_mask | _ => NONE)
Proof
  Cases_on `c` >> simp[abstract_cpu_def, default_cpu_def]
QED

Triviality abstract_cpu_bit_scan_zero:
  (abstract_cpu c).bit_scan_zero rev sz d =
    case c of CpuDeFacto => SOME d | _ => NONE
Proof
  Cases_on `c` >> simp[abstract_cpu_def, default_cpu_def]
QED

Triviality abstract_cpu_shld16_over:
  (abstract_cpu c).shld16_over left (d:word16) (src:word16) (k:word8) = NONE
Proof
  Cases_on `c` >> simp[abstract_cpu_def, default_cpu_def]
QED

Triviality abstract_cpu_bswap16:
  (abstract_cpu c).bswap16 v =
    case c of CpuDeFacto => SOME 0w | _ => NONE
Proof
  Cases_on `c` >> simp[abstract_cpu_def, default_cpu_def]
QED

Triviality abstract_cpu_pause_rexb:
  (abstract_cpu c).pause_rexb =
    case c of CpuPauseRexB pause => SOME pause | _ => NONE
Proof
  Cases_on `c` >> simp[abstract_cpu_def, default_cpu_def]
QED

Triviality abstract_cpu_approx:
  (abstract_cpu c).rcp32 x =
    (case c of CpuApprox rcp rsqrt => ALOOKUP rcp x | _ => NONE) ∧
  (abstract_cpu c).rsqrt32 x =
    (case c of CpuApprox rcp rsqrt => ALOOKUP rsqrt x | _ => NONE)
Proof
  Cases_on `c` >> simp[abstract_cpu_def, default_cpu_def]
QED

Triviality abstract_cpu_sha:
  (abstract_cpu c).sha_unaligned op =
    case c of CpuSha rules => ALOOKUP rules op | _ => NONE
Proof
  Cases_on `c` >> simp[abstract_cpu_def, default_cpu_def]
QED

Definition no_access_def:
  no_access = <| read := F; write := F; execute := F |>
End

Definition lookup_word_def:
  lookup_word default tree (address : 'a word) =
    case lookup (w2n address) tree of NONE => default | SOME value => value
End

Definition insert_word_def:
  insert_word (address : 'a word) value tree = insert (w2n address) value tree
End

Definition finite_storage_def:
  finite_storage = <|
    get_reg := (λf (r:word4). lookup_word (0w:word64) f r);
    put_reg := (λ(r:word4) (v:word64) f. insert_word r v f);
    get_xmm := (λf (r:word4). lookup_word (0w:word128) f r);
    put_xmm := (λ(r:word4) (v:word128) f. insert_word r v f);
    get_st := (λf (r:word3). lookup_word (0w:word80) f r);
    put_st := (λ(r:word3) (v:word80) f. insert_word r v f);
    get_byte := (λf (a:word64). lookup_word (0w:word8) f a);
    put_byte := (λ(a:word64) (v:word8) f. insert_word a v f);
    get_perm := (λf (a:word64). lookup_word no_access f a);
    get_zmmh := (λf (r:word4). lookup_word (0w:256 word) f r);
    put_zmmh := (λ(r:word4) (v:256 word) f. insert_word r v f);
    zero_zmmh := LN;
    get_zmm16 := (λf (r:word4). lookup_word (0w:512 word) f r);
    put_zmm16 := (λ(r:word4) (v:512 word) f. insert_word r v f);
    get_opmask := (λf (r:word3). lookup_word (0w:word64) f r);
    put_opmask := (λ(r:word3) (v:word64) f. insert_word r v f)
  |>
End

Definition abstract_x87_def:
  abstract_x87 (x:word80 spt x87_state) : (word3 -> word80) x87_state =
    <| st := lookup_word 0w x.st; top := x.top; fcw := x.fcw; fsw := x.fsw;
       tags := x.tags; fip := x.fip; fdp := x.fdp; fop := x.fop; save_context := x.save_context |>
End

Definition abstract_state_def:
  abstract_state (s:finite_state) : x86_state =
    <| regs := lookup_word 0w s.regs;
       xmm := lookup_word 0w s.xmm;
       ymmh := lookup_word 0w s.ymmh;
       fs_base := s.fs_base;
       gs_base := s.gs_base;
       rip := s.rip;
       flags := s.flags;
       df := s.df;
       mxcsr := s.mxcsr;
       x87 := abstract_x87 s.x87;
       mem := lookup_word 0w s.mem;
       perms := lookup_word no_access s.perms;
       zmmh := lookup_word 0w s.zmmh;
       zmm16 := lookup_word 0w s.zmm16;
       opmask := lookup_word 0w s.opmask |>
End

Definition abstract_result_def:
  abstract_result (Next s) = Next (abstract_state s) ∧
  abstract_result (Fault reason) = Fault reason
End

Theorem lookup_word_insert[simp]:
  lookup_word default (insert_word a v tree) =
    (a =+ v) (lookup_word default tree)
Proof
  rw[FUN_EQ_THM, lookup_word_def, insert_word_def, lookup_insert,
     combinTheory.APPLY_UPDATE_THM] >> Cases_on `x = a` >> gvs[]
QED

Triviality abstract_reads:
  read_reg functional_storage (abstract_state s) r = read_reg finite_storage s r ∧
  read_xmm functional_storage (abstract_state s) x = read_xmm finite_storage s x ∧
  read_ymmh functional_storage (abstract_state s) x = read_ymmh finite_storage s x ∧
  (abstract_state s).fs_base = s.fs_base ∧
  (abstract_state s).gs_base = s.gs_base ∧
  functional_storage.get_byte (abstract_state s).mem a = finite_storage.get_byte s.mem a ∧
  functional_storage.get_perm (abstract_state s).perms a = finite_storage.get_perm s.perms a ∧
  (abstract_state s).rip = s.rip ∧
  (abstract_state s).flags = s.flags ∧
  (abstract_state s).df = s.df
Proof
  simp[read_reg_def, read_xmm_def, read_ymmh_def, functional_storage_def, finite_storage_def,
       abstract_state_def]
QED

Triviality abstract_updates:
  (abstract_state s with rip := p) = abstract_state (s with rip := p) ∧
  (abstract_state s with flags := f) = abstract_state (s with flags := f) ∧
  (abstract_state s with df := d) = abstract_state (s with df := d) ∧
  (abstract_state s with fs_base := v) = abstract_state (s with fs_base := v) ∧
  (abstract_state s with gs_base := v) = abstract_state (s with gs_base := v) ∧
  write_reg functional_storage r v (abstract_state s) =
    abstract_state (write_reg finite_storage r v s) ∧
  write_xmm functional_storage x w (abstract_state s) =
    abstract_state (write_xmm finite_storage x w s) ∧
  write_ymmh functional_storage x w (abstract_state s) =
    abstract_state (write_ymmh finite_storage x w s)
Proof
  simp[write_reg_def, write_xmm_def, write_ymmh_def, functional_storage_def, finite_storage_def,
       abstract_state_def]
QED

Triviality abstract_zero_vec_regs:
  ∀n xs. zero_vec_regs functional_storage n (lookup_word 0w xs) =
         lookup_word 0w (zero_vec_regs finite_storage n xs)
Proof
  Induct >> simp[zero_vec_regs_def, functional_storage_def, finite_storage_def]
QED

Theorem abstract_avx512_regs:
  read_zmm functional_storage (abstract_state s) r = read_zmm finite_storage s r ∧
  write_zmm functional_storage r v (abstract_state s) =
    abstract_state (write_zmm finite_storage r v s) ∧
  read_opmask functional_storage (abstract_state s) k = read_opmask finite_storage s k ∧
  write_opmask functional_storage k mask (abstract_state s) =
    abstract_state (write_opmask finite_storage k mask s)
Proof
  Cases_on `word_bit 4 r` >>
  simp[read_zmm_def, write_zmm_def, read_opmask_def, write_opmask_def,
       read_xmm_def, write_xmm_def, read_ymmh_def, write_ymmh_def,
       abstract_state_def, functional_storage_def, finite_storage_def]
QED

Triviality abstract_write_vex_vec:
  write_vex_vec functional_storage vl d lo hi (abstract_state s) =
    abstract_state (write_vex_vec finite_storage vl d lo hi s)
Proof
  simp[write_vex_vec_def, write_xmm_def, write_ymmh_def,
       abstract_state_def, functional_storage_def, finite_storage_def]
QED

Triviality abstract_zero_zmmh:
  lookup_word (0w:256 word) finite_storage.zero_zmmh = functional_storage.zero_zmmh
Proof
  simp[FUN_EQ_THM, lookup_word_def, functional_storage_def, finite_storage_def]
QED

Triviality abstract_write_bytes:
  ∀bs a s. write_bytes functional_storage bs a (abstract_state s) =
           abstract_state (write_bytes finite_storage bs a s)
Proof
  Induct >> simp[write_bytes_def] >> rpt gen_tac >>
  first_x_assum (fn th => REWRITE_TAC [GSYM th]) >>
  AP_TERM_TAC >>
  simp[abstract_state_def, functional_storage_def, finite_storage_def]
QED

Triviality abstract_write_masked_bytes:
  ∀n a v m s. write_masked_bytes functional_storage n a v m (abstract_state s) =
              abstract_state (write_masked_bytes finite_storage n a v m s)
Proof
  Induct >> simp[write_masked_bytes_def] >>
  rpt gen_tac >> IF_CASES_TAC >> simp[abstract_write_bytes]
QED

Triviality abstract_read_bytes:
  ∀n s a. read_bytes functional_storage n (abstract_state s) a =
          read_bytes finite_storage n s a
Proof
  Induct >> simp[read_bytes_def, abstract_reads]
QED

Triviality abstract_access_ok:
  ∀n s k a. access_ok functional_storage k n (abstract_state s) a =
            access_ok finite_storage k n s a
Proof
  Induct >> simp[access_ok_def, abstract_reads]
QED

Triviality abstract_fetchable:
  ∀n s a. fetchable functional_storage n (abstract_state s) a =
          fetchable finite_storage n s a
Proof
  Induct >> simp[fetchable_def, abstract_reads]
QED

Triviality abstract_address_of:
  address_of functional_storage (abstract_state s) len a = address_of finite_storage s len a
Proof
  Induct_on `a` >> simp[address_of_def, abstract_reads] >>
  rpt CASE_TAC >> simp[abstract_reads]
QED

Triviality abstract_load:
  load functional_storage n a (abstract_state s) = load finite_storage n a s
Proof
  simp[load_def, abstract_access_ok, abstract_read_bytes]
QED

Triviality abstract_gather_load:
  gather_load functional_storage (abstract_state s) a iw dw idx i =
    gather_load finite_storage s a iw dw idx i
Proof
  simp[gather_load_def, abstract_address_of, abstract_load]
QED

Triviality abstract_read_gather:
  read_gather functional_storage (abstract_state s) shape a dst mask =
    read_gather finite_storage s shape a dst mask
Proof
  Cases_on `shape` >>
  simp[read_gather_def, gather_layout_def, abstract_reads, abstract_gather_load]
QED

Triviality abstract_store:
  store functional_storage n a v (abstract_state s) =
    abstract_result (store finite_storage n a v s)
Proof
  rw[store_def, abstract_access_ok, abstract_write_bytes, abstract_result_def]
QED

Triviality abstract_load128:
  load128 functional_storage a (abstract_state s) = load128 finite_storage a s
Proof
  simp[load128_def, abstract_access_ok, abstract_read_bytes]
QED

Triviality abstract_store128:
  store128 functional_storage a v (abstract_state s) =
    abstract_result (store128 finite_storage a v s)
Proof
  rw[store128_def, abstract_access_ok, abstract_write_bytes, abstract_result_def]
QED

Triviality abstract_write_sized:
  write_sized functional_storage sz r v (abstract_state s) =
    abstract_state (write_sized finite_storage sz r v s)
Proof
  simp[write_sized_def, abstract_reads, abstract_updates]
QED

Triviality abstract_push:
  push functional_storage sz v (abstract_state s) =
    abstract_result (push finite_storage sz v s)
Proof
  PURE_REWRITE_TAC [push_def, LET_THM] >> BETA_TAC >>
  REWRITE_TAC [abstract_reads, abstract_store] >>
  Cases_on `store finite_storage (size_bytes sz) (read_reg finite_storage s 4w - n2w (size_bytes sz)) v s` >>
  simp[abstract_result_def, abstract_updates]
QED

Triviality abstract_enter_frames:
  ∀k fp s. enter_frames functional_storage sz k fp (abstract_state s) =
           abstract_result (enter_frames finite_storage sz k fp s)
Proof
  Induct
  >- simp[enter_frames_def, abstract_result_def] >>
  rpt gen_tac >>
  PURE_REWRITE_TAC[enter_frames_def, LET_THM, abstract_load, abstract_push] >>
  Cases_on `load finite_storage (size_bytes sz) (fp - n2w (size_bytes sz)) s` >>
  simp[abstract_result_def] >>
  rename1 `load finite_storage _ _ s = SOME v` >>
  Cases_on `push finite_storage sz v s` >> simp[abstract_result_def]
QED

Triviality abstract_read_operand:
  read_operand functional_storage sz (abstract_state s) len d =
    read_operand finite_storage sz s len d
Proof
  Cases_on `d` >> simp[read_operand_def, abstract_reads, abstract_load, abstract_address_of]
QED

Triviality abstract_write_operand:
  write_operand functional_storage sz (abstract_state s) len d v =
    abstract_result (write_operand finite_storage sz s len d v)
Proof
  Cases_on `d` >>
  simp[write_operand_def, abstract_reads, abstract_updates, abstract_store,
       abstract_address_of, abstract_result_def, abstract_write_sized]
QED

Triviality abstract_next_rip:
  next_rip len (abstract_result r) = abstract_result (next_rip len r)
Proof
  Cases_on `r` >> simp[next_rip_def, abstract_result_def, abstract_reads, abstract_updates]
QED

Triviality abstract_read_aligned_xmm:
  read_aligned_xmm functional_storage (abstract_state s) len src =
    read_aligned_xmm finite_storage s len src
Proof
  Cases_on `src` >>
  simp[read_aligned_xmm_def, abstract_reads, abstract_address_of, abstract_load128]
QED

Triviality abstract_read_sha_xmm:
  read_sha_xmm functional_storage cpu op (abstract_state s) len src =
    read_sha_xmm finite_storage cpu op s len src
Proof
  Cases_on `src` >>
  simp[read_sha_xmm_def, abstract_reads, abstract_address_of, abstract_load128]
QED

Triviality abstract_read_vex_vec:
  read_vex_vec functional_storage (abstract_state s) len vl src =
    read_vex_vec finite_storage s len vl src
Proof
  Cases_on `src` >> simp[read_vex_vec_def, abstract_reads, abstract_address_of, abstract_load, abstract_load128]
QED

Triviality abstract_store_vex_vec:
  store_vex_vec functional_storage vl a lo hi (abstract_state s) =
    abstract_result (store_vex_vec finite_storage vl a lo hi s)
Proof
  rw[store_vex_vec_def, abstract_store128] >>
  Cases_on `store128 finite_storage a lo s` >>
  Cases_on `vl` >> simp[abstract_result_def, abstract_store128]
QED

Triviality abstract_read_vec:
  read_vec functional_storage (abstract_state s) len n src = read_vec finite_storage s len n src
Proof
  simp[read_vec_def, abstract_reads, abstract_address_of, abstract_load,
       abstract_read_aligned_xmm]
QED

Triviality abstract_maskmov:
  maskmov functional_storage a v m (abstract_state s) =
    abstract_result (maskmov finite_storage a v m s)
Proof
  simp[maskmov_def, abstract_load128, abstract_store128] >>
  Cases_on `load128 finite_storage a s` >> simp[abstract_result_def]
QED

Triviality abstract_segment_base:
  segment_base seg (abstract_state s) = segment_base seg s
Proof
  Cases_on `seg` >> simp[segment_base_def] >>
  Cases_on `x` >> simp[segment_base_def, abstract_reads]
QED

Triviality abstract_string_step:
  string_step functional_storage u op sz a32 seg (abstract_state s) =
    abstract_result (string_step finite_storage u op sz a32 seg s)
Proof
  Cases_on `op` >>
  simp[string_step_def, abstract_reads, abstract_segment_base, abstract_load, abstract_store] >>
  rpt (BasicProvers.PURE_CASE_TAC >>
       gvs[abstract_result_def, abstract_updates, abstract_write_sized, abstract_reads])
QED

Triviality case_abstract_result:
  (case abstract_result r of Next t => g t | Fault e => Fault e) =
    (case r of Next t => g (abstract_state t) | Fault e => Fault e)
Proof
  Cases_on `r` >> simp[abstract_result_def]
QED

Triviality abstract_mxcsr:
  (abstract_state s).mxcsr = s.mxcsr ∧
  (abstract_state s with mxcsr := m) = abstract_state (s with mxcsr := m)
Proof
  simp[abstract_state_def]
QED

Triviality abstract_write_vfp:
  write_vfp functional_storage vl d lo hi raised len (abstract_state s) =
    abstract_state (write_vfp finite_storage vl d lo hi raised len s)
Proof
  Cases_on `vl` >>
  simp[write_vfp_def, abstract_write_vex_vec, abstract_reads, abstract_updates, abstract_mxcsr]
QED

Triviality abstract_execute_vfp:
  execute_vfp functional_storage layout op d v src len (abstract_state s) =
    abstract_result (execute_vfp finite_storage layout op d v src len s)
Proof
  Cases_on `layout` >>
  simp[execute_vfp_def, abstract_read_vex_vec, abstract_reads, abstract_mxcsr] >>
  rpt ((pairarg_tac ORELSE BasicProvers.PURE_CASE_TAC) >>
       gvs[abstract_result_def, abstract_write_vfp])
QED

Triviality abstract_execute_vfp_convert:
  execute_vfp_convert functional_storage vl op d src len (abstract_state s) =
    abstract_result (execute_vfp_convert finite_storage vl op d src len s)
Proof
  simp[execute_vfp_convert_def, abstract_read_vex_vec, abstract_mxcsr] >>
  rpt ((pairarg_tac ORELSE BasicProvers.PURE_CASE_TAC) >>
       gvs[abstract_result_def, abstract_write_vfp])
QED

Triviality abstract_execute_vfma:
  execute_vfma functional_storage vl wide scalar signs order d v src len (abstract_state s) =
    abstract_result (execute_vfma finite_storage vl wide scalar signs order d v src len s)
Proof
  Cases_on `vl` >>
  simp[execute_vfma_def, abstract_read_vex_vec, abstract_reads, abstract_mxcsr] >>
  rpt ((pairarg_tac ORELSE BasicProvers.PURE_CASE_TAC) >>
       gvs[abstract_result_def, abstract_write_vfp])
QED

Triviality abstract_execute_vcvtph2ps:
  execute_vcvtph2ps functional_storage vl d src len (abstract_state s) =
    abstract_result (execute_vcvtph2ps finite_storage vl d src len s)
Proof
  simp[execute_vcvtph2ps_def, abstract_read_vex_vec, abstract_mxcsr] >>
  rpt ((pairarg_tac ORELSE BasicProvers.PURE_CASE_TAC) >>
       gvs[abstract_result_def, abstract_write_vfp])
QED

Triviality abstract_write_vcvtps2ph:
  write_vcvtps2ph functional_storage vl dst r raised len (abstract_state s) =
    abstract_result (write_vcvtps2ph finite_storage vl dst r raised len s)
Proof
  Cases_on `dst` >> Cases_on `vl` >>
  simp[write_vcvtps2ph_def, abstract_write_vfp, abstract_address_of, abstract_mxcsr,
       abstract_next_rip, abstract_store, abstract_store128, abstract_result_def]
QED

Triviality abstract_execute_vcvtps2ph:
  execute_vcvtps2ph functional_storage vl src dst imm len (abstract_state s) =
    abstract_result (execute_vcvtps2ph finite_storage vl src dst imm len s)
Proof
  Cases_on `vl` >>
  simp[execute_vcvtps2ph_def, abstract_reads, abstract_mxcsr] >>
  rpt ((pairarg_tac ORELSE BasicProvers.PURE_CASE_TAC) >>
       gvs[abstract_result_def, abstract_write_vcvtps2ph])
QED

Triviality abstract_execute_fp_arithmetic:
  execute_fp_arithmetic functional_storage fmt op d src len (abstract_state s) =
  abstract_result (execute_fp_arithmetic finite_storage fmt op d src len s)
Proof
  simp[execute_fp_arithmetic_def, abstract_reads, abstract_read_vec, abstract_mxcsr,
       abstract_result_def] >>
  pairarg_tac >> gvs[] >>
  rpt (BasicProvers.PURE_CASE_TAC >> simp[abstract_result_def]) >>
  rpt pairarg_tac >> gvs[abstract_updates, abstract_reads, abstract_mxcsr]
QED

Triviality abstract_execute_fp:
  (∀a. execute_with functional_storage cpu u (SseInstr (Ldmxcsr a)) len (abstract_state s) =
       abstract_result (execute_with finite_storage cpu u (SseInstr (Ldmxcsr a)) len s)) ∧
  (∀a. execute_with functional_storage cpu u (SseInstr (Stmxcsr a)) len (abstract_state s) =
       abstract_result (execute_with finite_storage cpu u (SseInstr (Stmxcsr a)) len s)) ∧
  (∀fmt op d src. execute_with functional_storage cpu u (SseInstr (FpBinary fmt op d src)) len (abstract_state s) =
       abstract_result (execute_with finite_storage cpu u (SseInstr (FpBinary fmt op d src)) len s)) ∧
  (∀wide signalling d src.
       execute_with functional_storage cpu u (SseInstr (Comis wide signalling d src)) len (abstract_state s) =
       abstract_result (execute_with finite_storage cpu u (SseInstr (Comis wide signalling d src)) len s)) ∧
  (∀op d src. execute_with functional_storage cpu u (SseInstr (ScalarSD op d src)) len (abstract_state s) =
       abstract_result (execute_with finite_storage cpu u (SseInstr (ScalarSD op d src)) len s)) ∧
  (∀sz d src. execute_with functional_storage cpu u (SseInstr (CvtSI2SD sz d src)) len (abstract_state s) =
       abstract_result (execute_with finite_storage cpu u (SseInstr (CvtSI2SD sz d src)) len s)) ∧
  (∀truncate sz d src. execute_with functional_storage cpu u (SseInstr (CvtSD2SI truncate sz d src)) len (abstract_state s) =
       abstract_result (execute_with finite_storage cpu u (SseInstr (CvtSD2SI truncate sz d src)) len s)) ∧
  (∀truncate d src. execute_with functional_storage cpu u (SseInstr (CvtPD2DQ truncate d src)) len (abstract_state s) =
       abstract_result (execute_with finite_storage cpu u (SseInstr (CvtPD2DQ truncate d src)) len s)) ∧
  (∀d src. execute_with functional_storage cpu u (SseInstr (CvtDQ2PD d src)) len (abstract_state s) =
       abstract_result (execute_with finite_storage cpu u (SseInstr (CvtDQ2PD d src)) len s)) ∧
  (∀fmt op d src. execute_with functional_storage cpu u (SseInstr (FpArithmetic fmt op d src)) len (abstract_state s) =
       abstract_result (execute_with finite_storage cpu u (SseInstr (FpArithmetic fmt op d src)) len s)) ∧
  (∀op d src. execute_with functional_storage cpu u (SseInstr (FpConvert op d src)) len (abstract_state s) =
       abstract_result (execute_with finite_storage cpu u (SseInstr (FpConvert op d src)) len s)) ∧
  (∀sz d src. execute_with functional_storage cpu u (SseInstr (CvtSI2SS sz d src)) len (abstract_state s) =
       abstract_result (execute_with finite_storage cpu u (SseInstr (CvtSI2SS sz d src)) len s)) ∧
  (∀truncate sz d src. execute_with functional_storage cpu u (SseInstr (CvtSS2SI truncate sz d src)) len (abstract_state s) =
       abstract_result (execute_with finite_storage cpu u (SseInstr (CvtSS2SI truncate sz d src)) len s))
Proof
  simp[execute_with_def, abstract_execute_fp_arithmetic, abstract_load, abstract_store, abstract_address_of,
       abstract_reads, abstract_read_vec, abstract_read_operand, abstract_read_aligned_xmm,
       abstract_mxcsr, abstract_next_rip] >>
  rpt conj_tac >> rpt gen_tac >>
  rpt (BasicProvers.PURE_CASE_TAC >> simp[abstract_result_def]) >>
  rpt (pairarg_tac >> gvs[]) >>
  rpt (BasicProvers.PURE_CASE_TAC >> simp[abstract_result_def]) >>
  rpt (pairarg_tac >> gvs[]) >>
  gvs[abstract_result_def, abstract_updates, abstract_reads, abstract_mxcsr, abstract_write_sized]
QED

Triviality abstract_state_x87:
  (abstract_state s).x87 = abstract_x87 s.x87 ∧
  (abstract_state s with x87 := abstract_x87 x) = abstract_state (s with x87 := x)
Proof
  simp[abstract_state_def]
QED

Triviality abstract_x87_ops:
  x87_pending (abstract_x87 x) = x87_pending x ∧
  x87_status_word (abstract_x87 x) = x87_status_word x ∧
  x87_empty (abstract_x87 x) r = x87_empty x r ∧
  (abstract_x87 x).top = x.top ∧
  (abstract_x87 x).fcw = x.fcw ∧
  (abstract_x87 x).fsw = x.fsw ∧
  x87_read_phys functional_storage (abstract_x87 x) r = x87_read_phys finite_storage x r ∧
  x87_write_phys functional_storage r v (abstract_x87 x) =
    abstract_x87 (x87_write_phys finite_storage r v x) ∧
  x87_stack_status u x87_fault x87_overflow (abstract_x87 x) =
    abstract_x87 (x87_stack_status u x87_fault x87_overflow x) ∧
  x87_cc u c1 (abstract_x87 x) = abstract_x87 (x87_cc u c1 x) ∧
  x87_free r (abstract_x87 x) = abstract_x87 (x87_free r x) ∧
  x87_pop (abstract_x87 x) = abstract_x87 (x87_pop x) ∧
  x87_mmx (abstract_x87 x) = abstract_x87 (x87_mmx x) ∧
  (abstract_x87 x with top := t) = abstract_x87 (x with top := t) ∧
  (abstract_x87 x with fcw := c) = abstract_x87 (x with fcw := c) ∧
  (abstract_x87 x with fsw := w) = abstract_x87 (x with fsw := w) ∧
  (abstract_x87 x with tags := tags) = abstract_x87 (x with tags := tags) ∧
  (abstract_x87 x with save_context := context) = abstract_x87 (x with save_context := context)
Proof
  simp[abstract_x87_def, x87_pending_def, x87_status_word_def, x87_empty_def,
       x87_read_phys_def, x87_write_phys_def, x87_cc_def, x87_stack_status_def,
       x87_free_def, x87_pop_def, x87_mmx_def, functional_storage_def, finite_storage_def] >>
  rw[]
QED

Triviality abstract_x87_control:
  x87_control u op (abstract_x87 x) = OPTION_MAP abstract_x87 (x87_control u op x)
Proof
  Cases_on `op` >>
  rw[x87_control_def, abstract_x87_def, x87_init_def, x87_pending_def, x87_cc_def] >>
  simp[x87_state_component_equality]
QED

Triviality abstract_x87_push:
  x87_push functional_storage u uf v len (abstract_state s) =
    abstract_result (x87_push finite_storage u uf v len s)
Proof
  rw[x87_push_def, abstract_state_x87, abstract_x87_ops,
     abstract_result_def, abstract_updates, abstract_reads]
QED

Triviality abstract_x87_arith:
  x87_arith_load functional_storage dbl addr (abstract_state s) =
    x87_arith_load finite_storage dbl addr s ∧
  x87_arith_write functional_storage u dst pop empty calc len (abstract_state s) =
    abstract_result (x87_arith_write finite_storage u dst pop empty calc len s)
Proof
  conj_tac
  >- simp[x87_arith_load_def, abstract_load] >>
  PairCases_on `calc` >> Cases_on `empty` >> Cases_on `pop` >>
  simp[x87_arith_write_def, abstract_state_x87, abstract_x87_ops, abstract_reads] >>
  IF_CASES_TAC >> simp[abstract_result_def, abstract_updates]
QED

Triviality abstract_x87_compare:
  x87_compare_result integer_flags pops empty calc len (abstract_state s) =
    abstract_result (x87_compare_result integer_flags pops empty calc len s)
Proof
  PairCases_on `calc` >> Cases_on `empty` >> Cases_on `integer_flags` >>
  Cases_on `pops = 0` >> Cases_on `pops = 1` >>
  rw[x87_compare_result_def, abstract_state_x87, abstract_x87_ops,
     abstract_result_def, abstract_updates, abstract_reads] >>
  rpt IF_CASES_TAC >> gvs[abstract_x87_ops, abstract_result_def, abstract_updates, abstract_state_x87]
QED

Triviality abstract_x87_push_float:
  x87_push_float functional_storage u denormal v len (abstract_state s) =
    abstract_result (x87_push_float finite_storage u denormal v len s)
Proof
  simp[x87_push_float_def, abstract_state_x87, abstract_x87_ops, abstract_x87_push] >>
  rpt (pairarg_tac >> gvs[]) >>
  rw[abstract_x87_push, abstract_x87_ops, abstract_state_x87, abstract_result_def]
QED

Triviality abstract_x87_store:
  x87_store_result functional_storage u sz pop a calc len (abstract_state s) =
    abstract_result (x87_store_result finite_storage u sz pop a calc len s)
Proof
  PairCases_on `calc` >> Cases_on `pop` >>
  rw[x87_store_result_def, abstract_state_x87, abstract_x87_ops, abstract_address_of,
     abstract_store, abstract_next_rip, abstract_result_def]
QED

Triviality abstract_x87_extract:
  x87_extract_result functional_storage u v len (abstract_state s) =
    abstract_result (x87_extract_result finite_storage u v len s)
Proof
  simp[x87_extract_result_def, abstract_state_x87, abstract_x87_ops] >>
  rpt (pairarg_tac >> gvs[]) >>
  rw[abstract_result_def, abstract_updates, abstract_reads, abstract_x87_ops]
QED

Triviality abstract_x87_remainder:
  x87_remainder_write functional_storage u calc len (abstract_state s) =
    abstract_result (x87_remainder_write finite_storage u calc len s)
Proof
  PairCases_on `calc` >>
  rw[x87_remainder_write_def, abstract_state_x87, abstract_x87_ops,
     abstract_result_def, abstract_updates, abstract_reads]
QED

Triviality abstract_load80:
  load80 functional_storage a (abstract_state s) = load80 finite_storage a s
Proof
  simp[load80_def, abstract_access_ok, abstract_read_bytes]
QED

Triviality abstract_store80:
  store80 functional_storage a v (abstract_state s) =
    abstract_result (store80 finite_storage a v s)
Proof
  rw[store80_def, abstract_access_ok, abstract_write_bytes, abstract_result_def]
QED

Triviality abstract_mmx:
  mmx_write functional_storage r v (abstract_x87 x) =
    abstract_x87 (mmx_write finite_storage r v x) ∧
  mmx_read_q functional_storage (abstract_state s) len d = mmx_read_q finite_storage s len d ∧
  mmx_write_q functional_storage len d v (abstract_state s) =
    abstract_result (mmx_write_q finite_storage len d v s)
Proof
  Cases_on `d` >>
  simp[mmx_write_def, mmx_read_q_def, mmx_write_q_def, abstract_state_x87,
       abstract_x87_ops, abstract_address_of, abstract_load, abstract_store,
       abstract_result_def]
QED

Triviality abstract_x87_trans_write:
  x87_trans_write functional_storage u op overflow calc len (abstract_state s) =
    abstract_result (x87_trans_write finite_storage u op overflow calc len s)
Proof
  PairCases_on `calc` >>
  rw[x87_trans_write_def, abstract_state_x87, abstract_x87_ops,
     abstract_result_def, abstract_updates, abstract_reads] >>
  gvs[abstract_x87_ops, abstract_state_x87, abstract_result_def, abstract_updates]
QED

Triviality abstract_x87_trans:
  x87_trans_execute functional_storage cpu u op len (abstract_state s) =
    abstract_result (x87_trans_execute finite_storage cpu u op len s)
Proof
  simp[x87_trans_execute_def, abstract_state_x87, abstract_x87_ops] >>
  rpt (BasicProvers.PURE_CASE_TAC >>
       simp[abstract_x87_trans_write, abstract_result_def, abstract_updates,
            abstract_reads, abstract_x87_ops, abstract_state_x87]) >>
  rpt (pairarg_tac >> gvs[abstract_x87_trans_write])
QED

Triviality abstract_x87_bcd_write:
  x87_bcd_write functional_storage u a calc len (abstract_state s) =
    abstract_result (x87_bcd_write finite_storage u a calc len s)
Proof
  PairCases_on `calc` >>
  rw[x87_bcd_write_def, abstract_state_x87, abstract_x87_ops, abstract_store80,
     abstract_result_def, abstract_next_rip]
QED

Triviality abstract_x87_images:
  (abstract_x87 x).tags = x.tags ∧
  (abstract_x87 x).fip = x.fip ∧
  (abstract_x87 x).fdp = x.fdp ∧
  (abstract_x87 x).fop = x.fop ∧
  (abstract_x87 x).save_context = x.save_context ∧
  (abstract_x87 x).st = lookup_word 0w x.st ∧
  x87_init (lookup_word 0w x.st) = abstract_x87 (x87_init x.st) ∧
  (abstract_x87 x with st := lookup_word 0w st) = abstract_x87 (x with st := st) ∧
  x87_restore_env fx env (abstract_x87 x) = abstract_x87 (x87_restore_env fx env x) ∧
  (abstract_state s).xmm = lookup_word 0w s.xmm ∧
  (abstract_state s with xmm := lookup_word 0w xmm) = abstract_state (s with xmm := xmm)
Proof
  simp[abstract_x87_def, abstract_state_def, x87_init_def, x87_restore_env_def,
       x87_pending_def, x87_state_component_equality]
QED

Triviality abstract_x87_stack_tags:
  ∀n x. x87_stack_tags functional_storage n (abstract_x87 x) =
        x87_stack_tags finite_storage n x
Proof
  Induct >> simp[x87_stack_tags_def, abstract_x87_ops]
QED

Triviality abstract_x87_save_regs:
  ∀n r x. x87_save_regs functional_storage pad n r (abstract_x87 x) =
          x87_save_regs finite_storage pad n r x
Proof
  Induct >> simp[x87_save_regs_def, abstract_x87_ops]
QED

Triviality abstract_x87_load_regs:
  ∀n r bytes st. x87_load_regs functional_storage stride n r bytes (lookup_word 0w st) =
                 lookup_word 0w (x87_load_regs finite_storage stride n r bytes st)
Proof
  Induct >> simp[x87_load_regs_def] >> rpt gen_tac >>
  first_x_assum (fn th => REWRITE_TAC [GSYM th]) >>
  AP_TERM_TAC >> simp[functional_storage_def, finite_storage_def]
QED

Triviality abstract_fxsave_xmms:
  ∀n r xmm. fxsave_xmms functional_storage n r (lookup_word 0w xmm) =
            fxsave_xmms finite_storage n r xmm
Proof
  Induct >> simp[fxsave_xmms_def, functional_storage_def, finite_storage_def]
QED

Triviality abstract_fxrstor_xmms:
  ∀n r bytes xmm. fxrstor_xmms functional_storage n r bytes (lookup_word 0w xmm) =
                  lookup_word 0w (fxrstor_xmms finite_storage n r bytes xmm)
Proof
  Induct >> simp[fxrstor_xmms_def] >> rpt gen_tac >>
  first_x_assum (fn th => REWRITE_TAC [GSYM th]) >>
  AP_TERM_TAC >> simp[functional_storage_def, finite_storage_def]
QED

Triviality abstract_x87_save_env_mem:
  x87_save_env_mem functional_storage cpu short full a len (abstract_state s) =
    abstract_result (x87_save_env_mem finite_storage cpu short full a len s)
Proof
  simp[x87_save_env_mem_def, abstract_state_x87, abstract_x87_ops, abstract_x87_images,
       abstract_x87_stack_tags, abstract_x87_save_regs, abstract_access_ok, abstract_reads] >>
  rpt (BasicProvers.PURE_CASE_TAC >>
       simp[abstract_result_def, abstract_updates, abstract_x87_ops, abstract_state_x87,
            abstract_x87_images, abstract_write_bytes])
QED

Triviality abstract_x87_restore_env_mem:
  x87_restore_env_mem functional_storage short full a len (abstract_state s) =
    abstract_result (x87_restore_env_mem finite_storage short full a len s)
Proof
  Cases_on `full` >>
  simp[x87_restore_env_mem_def, abstract_state_x87, abstract_x87_ops, abstract_x87_images,
       abstract_x87_load_regs, abstract_access_ok, abstract_read_bytes, abstract_reads,
       abstract_result_def, abstract_updates] >>
  rpt (BasicProvers.PURE_CASE_TAC >> simp[abstract_result_def, abstract_state_x87, abstract_updates])
QED

Triviality abstract_fxsave_mem:
  fxsave_mem functional_storage cpu wide a len (abstract_state s) =
    abstract_result (fxsave_mem finite_storage cpu wide a len s)
Proof
  simp[fxsave_mem_def, abstract_state_x87, abstract_x87_ops, abstract_x87_images,
       abstract_x87_save_regs, abstract_fxsave_xmms, abstract_access_ok, abstract_reads, abstract_mxcsr] >>
  rpt (BasicProvers.PURE_CASE_TAC >>
       simp[abstract_result_def, abstract_updates, abstract_write_bytes])
QED

Triviality abstract_fxrstor_mem:
  fxrstor_mem functional_storage wide a len (abstract_state s) =
    abstract_result (fxrstor_mem finite_storage wide a len s)
Proof
  simp[fxrstor_mem_def, abstract_state_x87, abstract_x87_ops, abstract_x87_images,
       abstract_x87_load_regs, abstract_fxrstor_xmms, abstract_access_ok, abstract_read_bytes,
       abstract_reads, abstract_result_def, abstract_updates, abstract_mxcsr] >>
  rpt (BasicProvers.PURE_CASE_TAC >>
       simp[abstract_result_def, abstract_state_x87, abstract_x87_images, abstract_updates, abstract_mxcsr])
QED

Triviality abstract_x87_record_last:
  x87_record_last functional_storage len (abstract_state s) operand (abstract_state t) =
    abstract_state (x87_record_last finite_storage len s operand t)
Proof
  simp[x87_record_last_def, abstract_read_bytes, abstract_reads,
       abstract_state_x87, abstract_x87_ops, abstract_x87_images, abstract_address_of] >>
  rpt (BasicProvers.PURE_CASE_TAC >>
       simp[abstract_state_x87, abstract_x87_ops, abstract_x87_images])
QED

Triviality abstract_x87_record_result:
  x87_record_result functional_storage len (abstract_state s) operand (abstract_result result) =
    abstract_result (x87_record_result finite_storage len s operand result)
Proof
  Cases_on `result` >> simp[abstract_result_def, abstract_x87_record_last]
QED

Triviality abstract_execute_simd_ext:
  execute_simd_ext functional_storage cpu ext len (abstract_state s) =
    abstract_result (execute_simd_ext finite_storage cpu ext len s)
Proof
  Cases_on `ext` >>
  simp[execute_simd_ext_def, abstract_read_sha_xmm, abstract_read_aligned_xmm,
       abstract_read_vex_vec, abstract_reads] >>
  rpt (BasicProvers.PURE_CASE_TAC >>
       simp[abstract_result_def, abstract_updates, abstract_write_vex_vec])
QED

Triviality abstract_evex_mask:
  evex_mask_bits functional_storage (abstract_state s) pred =
    evex_mask_bits finite_storage s pred ∧
  evex_merge_base functional_storage (abstract_state s) d pred =
    evex_merge_base finite_storage s d pred
Proof
  Cases_on `pred` >> simp[evex_mask_bits_def, evex_merge_base_def, abstract_avx512_regs]
QED

Triviality abstract_evex_mem_ok:
  ∀n. evex_mem_ok functional_storage k bytes n mask a (abstract_state s) =
      evex_mem_ok finite_storage k bytes n mask a s
Proof
  Induct >> simp[evex_mem_ok_def, abstract_access_ok]
QED

Triviality abstract_evex_load_lanes:
  ∀n. evex_load_lanes functional_storage bytes n mask a (abstract_state s) =
      evex_load_lanes finite_storage bytes n mask a s
Proof
  Induct >> simp[evex_load_lanes_def, abstract_read_bytes]
QED

Triviality abstract_evex_store_lanes:
  ∀n s. evex_store_lanes functional_storage n mask a v (abstract_state s) =
        abstract_state (evex_store_lanes finite_storage n mask a v s)
Proof
  Induct >> simp[evex_store_lanes_def, abstract_write_bytes] >>
  rw[] >> simp[abstract_write_bytes]
QED

Triviality abstract_evex_read:
  evex_read functional_storage (abstract_state s) len w bytes aligned mask src =
    evex_read finite_storage s len w bytes aligned mask src
Proof
  Cases_on `src` >>
  simp[evex_read_def, abstract_avx512_regs, abstract_address_of, abstract_load,
       abstract_evex_mem_ok, abstract_evex_load_lanes]
QED

Triviality abstract_evex_finish:
  evex_finish functional_storage d sae len result (abstract_state s) =
    abstract_result (evex_finish finite_storage d sae len result s)
Proof
  PairCases_on `result` >>
  rw[evex_finish_def, abstract_avx512_regs, abstract_result_def, abstract_reads, abstract_updates,
     abstract_mxcsr]
QED

Triviality abstract_evex_vec:
  evex_execute_vec functional_storage op w wide aligned rc pred d v src len (abstract_state s) =
    abstract_result (evex_execute_vec finite_storage op w wide aligned rc pred d v src len s)
Proof
  simp[evex_execute_vec_def, abstract_evex_read, abstract_evex_mask, abstract_reads, abstract_mxcsr,
       abstract_avx512_regs] >>
  Cases_on `evex_read finite_storage s len w (evex_element_bytes wide) aligned
              (evex_mask_bits finite_storage s pred) src` >>
  simp[abstract_evex_finish, abstract_result_def]
QED

Triviality abstract_avx512:
  execute_avx512 functional_storage i len (abstract_state s) =
    abstract_result (execute_avx512 finite_storage i len s)
Proof
  Cases_on `i` >>
  rw[execute_avx512_def, abstract_evex_vec, abstract_evex_mask, abstract_address_of,
     abstract_avx512_regs, abstract_evex_mem_ok, abstract_evex_store_lanes,
     abstract_read_operand, abstract_write_operand, abstract_next_rip, next_rip_def,
     abstract_result_def, abstract_reads, abstract_updates] >>
  rename1 `read_operand finite_storage sz s len src` >>
  Cases_on `read_operand finite_storage sz s len src` >>
  simp[abstract_result_def, next_rip_def, abstract_updates, abstract_reads, abstract_avx512_regs]
QED

Triviality abstract_execute:
  execute_with functional_storage cpu u i len (abstract_state s) =
    abstract_result (execute_with finite_storage cpu u i len s)
Proof
  Cases_on `i` >>
  TRY (rename1 `X87Instr x` >> Cases_on `x`) >>
  TRY (rename1 `SseInstr x` >> Cases_on `x`) >>
  TRY (rename1 `AvxInstr x` >> Cases_on `x`) >>
  TRY (rename1 `execute_with _ _ _ (Xchg _ dst src) _ _ = _` >>
       Cases_on `dst` >> Cases_on `src`)
  >~ [`Avx512Instr x`]
  >- simp[execute_with_dispatch_def, abstract_avx512] >>
  (* Focus each constructor so holbuild times its tactics separately. *)
  (ALL_TAC >-
   (REWRITE_TAC[abstract_execute_fp] >>
    REWRITE_TAC[execute_with_def] >>
    SIMP_TAC bool_ss [LET_THM, Q.ISPEC `abstract_result` COND_RAND,
                      GSYM abstract_x87_record_result] >>
    simp[abstract_reads, abstract_access_ok, abstract_read_bytes, abstract_address_of,
         abstract_state_x87, abstract_x87_ops, abstract_x87_control, abstract_x87_push, abstract_x87_arith,
         abstract_load80, abstract_store80, abstract_mmx,
         abstract_x87_compare, abstract_x87_push_float, abstract_x87_store,
         abstract_x87_extract, abstract_x87_remainder, abstract_x87_trans, abstract_x87_bcd_write,
         abstract_x87_save_env_mem, abstract_x87_restore_env_mem, abstract_fxsave_mem, abstract_fxrstor_mem,
         abstract_execute_vfp, abstract_execute_vfp_convert, abstract_write_vfp, abstract_mxcsr,
         abstract_execute_vcvtph2ps, abstract_execute_vcvtps2ph,
         abstract_execute_vfma,
         abstract_read_operand, abstract_load, abstract_load128, abstract_read_aligned_xmm,
         abstract_execute_simd_ext,
         abstract_read_vec, abstract_read_vex_vec, abstract_store_vex_vec, abstract_write_vex_vec,
         abstract_maskmov, abstract_write_masked_bytes, abstract_segment_base, abstract_read_gather,
         abstract_write_sized, abstract_push, abstract_enter_frames, abstract_string_step,
         abstract_updates, abstract_write_operand, abstract_store, abstract_store128,
         abstract_next_rip, abstract_result_def, case_abstract_result,
         pairTheory.UNCURRY,
         Q.ISPEC `abstract_result` (TypeBase.case_rand_of ``:'a option``),
         Q.ISPEC `abstract_result` COND_RAND,
         Q.ISPEC `next_rip len` COND_RAND] >>
    rpt (BasicProvers.PURE_CASE_TAC >>
         simp[abstract_result_def, abstract_updates, abstract_reads, case_abstract_result,
              abstract_write_vfp, abstract_mxcsr, abstract_x87_ops, abstract_state_x87]) >>
    rpt (pairarg_tac >> gvs[]) >>
    rw[pcmpstr_result_def, abstract_write_vex_vec, abstract_updates, abstract_write_operand, abstract_next_rip, abstract_result_def,
       next_rip_def, abstract_reads, abstract_write_sized, abstract_push,
       abstract_write_vfp, abstract_mxcsr] >>
    gvs[case_abstract_result, abstract_access_ok] >>
    rpt (BasicProvers.PURE_CASE_TAC >> simp[abstract_result_def]) >>
    gvs[abstract_result_def, abstract_write_operand, abstract_next_rip, abstract_access_ok] >>
    simp[abstract_state_def, abstract_zero_vec_regs, abstract_zero_zmmh]))
QED

Definition step_cv_def:
  step_cv c u s = step_with finite_storage (abstract_cpu c) u s
End

Theorem step_cv_refines:
  step (abstract_cpu c) u (abstract_state s) = abstract_result (step_cv c u s)
Proof
  simp[step_def, step_cv_def, step_with_def, abstract_reads, abstract_fetchable,
       abstract_read_bytes] >>
  qabbrev_tac `n = fetchable finite_storage 15 s s.rip` >>
  Cases_on `decode (read_bytes finite_storage n s s.rip)` >>
  rw[abstract_result_def, abstract_execute]
QED

(* Specialise to finite_storage and an abstracted finite_cpu before
   translation, eliminating the function-valued fields. *)
Definition cv_read_reg_def:
  cv_read_reg s r = read_reg finite_storage s r
End

Definition cv_write_reg_def:
  cv_write_reg r v s = write_reg finite_storage r v s
End

Definition cv_read_xmm_def:
  cv_read_xmm s x = read_xmm finite_storage s x
End

Definition cv_write_xmm_def:
  cv_write_xmm x v s = write_xmm finite_storage x v s
End

Definition cv_read_bytes_def:
  cv_read_bytes 0 (s:finite_state) (a:word64) = [] ∧
  cv_read_bytes (SUC n) s a = lookup_word 0w s.mem a :: cv_read_bytes n s (a + 1w)
End

Triviality cv_read_bytes_eq:
  ∀n s a. cv_read_bytes n s a = read_bytes finite_storage n s a
Proof
  Induct >> simp[cv_read_bytes_def, read_bytes_def, finite_storage_def]
QED

Definition cv_access_ok_def:
  (cv_access_ok k 0 (s:finite_state) (a:word64) ⇔ T) ∧
  (cv_access_ok k (SUC n) s a ⇔
    allowed k (lookup_word no_access s.perms a) ∧ cv_access_ok k n s (a + 1w))
End

Triviality cv_access_ok_eq:
  ∀n k s a. cv_access_ok k n s a ⇔ access_ok finite_storage k n s a
Proof
  Induct >> simp[cv_access_ok_def, access_ok_def, finite_storage_def]
QED

Definition cv_fetchable_def:
  cv_fetchable 0 (s:finite_state) (a:word64) = 0n ∧
  cv_fetchable (SUC n) s a =
    if allowed Execute (lookup_word no_access s.perms a) then SUC (cv_fetchable n s (a + 1w))
    else 0
End

Triviality cv_fetchable_eq:
  ∀n s a. cv_fetchable n s a = fetchable finite_storage n s a
Proof
  Induct >> simp[cv_fetchable_def, fetchable_def, finite_storage_def]
QED

Definition cv_write_bytes_def:
  cv_write_bytes [] (a:word64) (s:finite_state) = s ∧
  cv_write_bytes (b::bs) a s = cv_write_bytes bs (a + 1w) (s with mem := insert_word a b s.mem)
End

Triviality cv_write_bytes_eq:
  ∀bs a s. cv_write_bytes bs a s = write_bytes finite_storage bs a s
Proof
  Induct >> simp[cv_write_bytes_def, write_bytes_def, finite_storage_def]
QED

Definition cv_write_masked_bytes_def:
  cv_write_masked_bytes 0 (a:word64) (v:word128) (m:word128) (s:finite_state) = s ∧
  cv_write_masked_bytes (SUC n) a v m s =
    cv_write_masked_bytes n (a + 1w) (v >>> 8) (m >>> 8)
      (if word_bit 7 m then cv_write_bytes [w2w v] a s else s)
End

Triviality cv_write_masked_bytes_eq:
  ∀n a v m s. cv_write_masked_bytes n a v m s = write_masked_bytes finite_storage n a v m s
Proof
  Induct >> simp[cv_write_masked_bytes_def, write_masked_bytes_def, cv_write_bytes_eq]
QED

Definition cv_address_of_def:
  cv_address_of s len (Mem base index scale disp) =
    (case base of NONE => 0w | SOME b => cv_read_reg s b) +
    (case index of NONE => 0w | SOME i => cv_read_reg s i << w2n scale) + disp ∧
  cv_address_of (s:finite_state) len (RipRel disp) = s.rip + n2w len + disp ∧
  cv_address_of s len (Addr32 a) = cv_address_of s len a && 0xFFFFFFFFw ∧
  cv_address_of s len (Segment seg a) =
    (if seg = FS then s.fs_base else s.gs_base) + cv_address_of s len a
End

Triviality cv_address_of_eq:
  ∀a. cv_address_of s len a = address_of finite_storage s len a
Proof
  Induct >> simp[cv_address_of_def, address_of_def, cv_read_reg_def]
QED

Definition cv_load_def:
  cv_load n a s = load finite_storage n a s
End

Definition cv_store_def:
  cv_store n a v s = store finite_storage n a v s
End

Definition cv_load80_def:
  cv_load80 a s = load80 finite_storage a s
End

Definition cv_store80_def:
  cv_store80 a v s = store80 finite_storage a v s
End

Definition cv_x87_read_phys_def:
  cv_x87_read_phys x r = x87_read_phys finite_storage x r
End

Definition cv_x87_write_phys_def:
  cv_x87_write_phys r v x = x87_write_phys finite_storage r v x
End

Definition cv_x87_push_def:
  cv_x87_push u uf v len s = x87_push finite_storage u uf v len s
End

Definition cv_x87_arith_load_def:
  cv_x87_arith_load dbl addr s = x87_arith_load finite_storage dbl addr s
End

Definition cv_x87_arith_write_def:
  cv_x87_arith_write u dst pop empty calc len s =
    x87_arith_write finite_storage u dst pop empty calc len s
End

Definition cv_mmx_write_def:
  cv_mmx_write r v x = mmx_write finite_storage r v x
End

Definition cv_mmx_read_q_def:
  cv_mmx_read_q s len d = mmx_read_q finite_storage s len d
End

Definition cv_mmx_write_q_def:
  cv_mmx_write_q len d v s = mmx_write_q finite_storage len d v s
End

Definition cv_load128_def:
  cv_load128 a s = load128 finite_storage a s
End

Definition cv_store128_def:
  cv_store128 a v s = store128 finite_storage a v s
End

Definition cv_read_aligned_xmm_def:
  cv_read_aligned_xmm s len src = read_aligned_xmm finite_storage s len src
End

Definition cv_read_sha_xmm_def:
  cv_read_sha_xmm cpu op s len src = read_sha_xmm finite_storage (abstract_cpu cpu) op s len src
End

Definition cv_read_vec_def:
  cv_read_vec s len n src = read_vec finite_storage s len n src
End

Definition cv_maskmov_def:
  cv_maskmov a v m s = maskmov finite_storage a v m s
End

Definition cv_read_operand_def:
  cv_read_operand sz s len d = read_operand finite_storage sz s len d
End

Definition cv_write_operand_def:
  cv_write_operand sz s len d v = write_operand finite_storage sz s len d v
End

Definition cv_write_sized_def:
  cv_write_sized sz r v s = write_sized finite_storage sz r v s
End

Definition cv_push_def:
  cv_push sz v s = push finite_storage sz v s
End

Definition cv_enter_frames_def:
  cv_enter_frames sz 0 (fp:word64) (s:finite_state) = Next s ∧
  cv_enter_frames sz (SUC k) fp s =
    let fp' = fp - n2w (size_bytes sz) in
      case cv_load (size_bytes sz) fp' s of
        NONE => Fault Load
      | SOME v =>
          case cv_push sz v s of
            Next t => cv_enter_frames sz k fp' t
          | Fault f => Fault f
End

Triviality cv_enter_frames_eq:
  ∀k sz fp s. cv_enter_frames sz k fp s = enter_frames finite_storage sz k fp s
Proof
  Induct >> simp[cv_enter_frames_def, enter_frames_def, cv_load_def, cv_push_def]
QED

Definition cv_string_step_def:
  cv_string_step u op sz a32 seg s = string_step finite_storage u op sz a32 seg s
End

Definition cv_execute_fp_arithmetic_def:
  cv_execute_fp_arithmetic fmt op d src len s =
    execute_fp_arithmetic finite_storage fmt op d src len s
End

Definition cv_write_vfp_def:
  cv_write_vfp vl d lo hi raised len s = write_vfp finite_storage vl d lo hi raised len s
End

Definition cv_execute_vfp_def:
  cv_execute_vfp layout op d v src len s =
    execute_vfp finite_storage layout op d v src len s
End

Definition cv_execute_vfp_convert_def:
  cv_execute_vfp_convert vl op d src len s = execute_vfp_convert finite_storage vl op d src len s
End

Definition cv_execute_vfma_def:
  cv_execute_vfma vl wide scalar signs order d v src len s =
    execute_vfma finite_storage vl wide scalar signs order d v src len s
End

Definition cv_execute_vcvtph2ps_def:
  cv_execute_vcvtph2ps vl d src len s = execute_vcvtph2ps finite_storage vl d src len s
End

Definition cv_write_vcvtps2ph_def:
  cv_write_vcvtps2ph vl dst r raised len s = write_vcvtps2ph finite_storage vl dst r raised len s
End

Definition cv_execute_vcvtps2ph_def:
  cv_execute_vcvtps2ph vl src dst imm len s = execute_vcvtps2ph finite_storage vl src dst imm len s
End

Definition cv_fp_approx_lane_def:
  cv_fp_approx_lane c op a = fp_approx_lane (abstract_cpu c) op a
End

Definition cv_fp_approx_result_def:
  cv_fp_approx_result c op scalar dst src =
    fp_approx_result (abstract_cpu c) op scalar dst src
End

Definition cv_x87_push_float_def:
  cv_x87_push_float u denormal v len s = x87_push_float finite_storage u denormal v len s
End

Definition cv_x87_store_result_def:
  cv_x87_store_result u sz pop a calc len s =
    x87_store_result finite_storage u sz pop a calc len s
End

Definition cv_x87_extract_result_def:
  cv_x87_extract_result u v len s = x87_extract_result finite_storage u v len s
End

Definition cv_x87_remainder_write_def:
  cv_x87_remainder_write u calc len s = x87_remainder_write finite_storage u calc len s
End

Definition cv_x87_trans_calc_def:
  cv_x87_trans_calc c op cw a b =
    x87_trans_calc (abstract_cpu c) op cw a b
End

Definition cv_x87_bcd_load_def:
  cv_x87_bcd_load c w =
    x87_bcd_load (abstract_cpu c) w
End

Definition cv_x87_saved_env_def:
  cv_x87_saved_env c format pending prior context cw sw tags =
    x87_saved_env (abstract_cpu c) format pending prior context cw sw tags
End

Definition cv_x87_trans_write_def:
  cv_x87_trans_write u op overflow calc len (s:finite_state) =
    x87_trans_write finite_storage u op overflow calc len s
End

Definition cv_x87_trans_execute_def:
  cv_x87_trans_execute c u op len (s:finite_state) =
    x87_trans_execute finite_storage (abstract_cpu c) u op len s
End

Definition cv_x87_bcd_write_def:
  cv_x87_bcd_write u a calc len (s:finite_state) =
    x87_bcd_write finite_storage u a calc len s
End

Definition cv_x87_stack_tags_def:
  cv_x87_stack_tags 0 (x:word80 spt x87_state) = 0w : word16 ∧
  cv_x87_stack_tags (SUC n) x =
    let r = n2w n : word3 in
      cv_x87_stack_tags n x ||
      (x87_full_tag (x87_empty x r) (lookup_word 0w x.st r) << (2 * n))
End

Triviality cv_x87_stack_tags_eq:
  ∀n x. cv_x87_stack_tags n x = x87_stack_tags finite_storage n x
Proof
  Induct >> simp[cv_x87_stack_tags_def, x87_stack_tags_def, x87_read_phys_def, finite_storage_def]
QED

Definition cv_x87_save_regs_def:
  cv_x87_save_regs pad 0 (r:word3) (x:word80 spt x87_state) = [] : word8 list ∧
  cv_x87_save_regs pad (SUC n) r x =
    bytes_of_num 10 (w2n (lookup_word 0w x.st r)) ++ REPLICATE pad 0w ++
    cv_x87_save_regs pad n (r + 1w) x
End

Triviality cv_x87_save_regs_eq:
  ∀n pad r x. cv_x87_save_regs pad n r x = x87_save_regs finite_storage pad n r x
Proof
  Induct >> simp[cv_x87_save_regs_def, x87_save_regs_def, x87_read_phys_def, finite_storage_def]
QED

Definition cv_x87_load_regs_def:
  cv_x87_load_regs stride 0 (r:word3) bytes (st:word80 spt) = st ∧
  cv_x87_load_regs stride (SUC n) r bytes st =
    cv_x87_load_regs stride n (r + 1w) (DROP stride bytes)
      (insert_word r (n2w (x87_image_num 10 0 bytes)) st)
End

Triviality cv_x87_load_regs_eq:
  ∀n stride r bytes st. cv_x87_load_regs stride n r bytes st =
                          x87_load_regs finite_storage stride n r bytes st
Proof
  Induct >> simp[cv_x87_load_regs_def, x87_load_regs_def, finite_storage_def]
QED

Definition cv_fxsave_xmms_def:
  cv_fxsave_xmms 0 (r:word4) (xmm:word128 spt) = [] : word8 list ∧
  cv_fxsave_xmms (SUC n) r xmm =
    bytes_of_num 16 (w2n (lookup_word 0w xmm r)) ++ cv_fxsave_xmms n (r + 1w) xmm
End

Triviality cv_fxsave_xmms_eq:
  ∀n r xmm. cv_fxsave_xmms n r xmm = fxsave_xmms finite_storage n r xmm
Proof
  Induct >> simp[cv_fxsave_xmms_def, fxsave_xmms_def, finite_storage_def]
QED

Definition cv_fxrstor_xmms_def:
  cv_fxrstor_xmms 0 (r:word4) bytes (xmm:word128 spt) = xmm ∧
  cv_fxrstor_xmms (SUC n) r bytes xmm =
    cv_fxrstor_xmms n (r + 1w) (DROP 16 bytes)
      (insert_word r (n2w (x87_image_num 16 0 bytes)) xmm)
End

Triviality cv_fxrstor_xmms_eq:
  ∀n r bytes xmm. cv_fxrstor_xmms n r bytes xmm = fxrstor_xmms finite_storage n r bytes xmm
Proof
  Induct >> simp[cv_fxrstor_xmms_def, fxrstor_xmms_def, finite_storage_def]
QED

Definition cv_x87_save_env_mem_def:
  cv_x87_save_env_mem c short full a len (s:finite_state) =
    x87_save_env_mem finite_storage (abstract_cpu c) short full a len s
End

Definition cv_x87_restore_env_mem_def:
  cv_x87_restore_env_mem short full a len (s:finite_state) =
    x87_restore_env_mem finite_storage short full a len s
End

Definition cv_fxsave_mem_def:
  cv_fxsave_mem c wide a len (s:finite_state) =
    fxsave_mem finite_storage (abstract_cpu c) wide a len s
End

Definition cv_fxrstor_mem_def:
  cv_fxrstor_mem wide a len (s:finite_state) =
    fxrstor_mem finite_storage wide a len s
End

Definition cv_x87_record_last_def:
  cv_x87_record_last len s operand t =
    x87_record_last finite_storage len s operand t
End

Definition cv_x87_record_result_def:
  cv_x87_record_result len s operand result =
    x87_record_result finite_storage len s operand result
End

Definition cv_execute_simd_ext_def:
  cv_execute_simd_ext cpu ext len s = execute_simd_ext finite_storage (abstract_cpu cpu) ext len s
End

Definition cv_execute_x87_mmx_def:
  cv_execute_x87_mmx c u i len s = execute_x87_mmx finite_storage (abstract_cpu c) u i len s
End

Definition cv_execute_sse_def:
  cv_execute_sse c u i len s = execute_sse finite_storage (abstract_cpu c) u i len s
End

Definition cv_execute_avx_def:
  cv_execute_avx c u i len s = execute_avx finite_storage (abstract_cpu c) u i len s
End

Definition cv_read_zmm_def:
  cv_read_zmm s r = read_zmm finite_storage s r
End

Definition cv_write_zmm_def:
  cv_write_zmm r v s = write_zmm finite_storage r v s
End

Definition cv_read_opmask_def:
  cv_read_opmask s k = read_opmask finite_storage s k
End

Definition cv_write_opmask_def:
  cv_write_opmask k v s = write_opmask finite_storage k v s
End

Definition cv_evex_mem_ok_def:
  (cv_evex_mem_ok k bytes 0 mask a (s:finite_state) ⇔ T) ∧
  (cv_evex_mem_ok k bytes (SUC n) mask a s ⇔
    (word_bit n mask ⇒ cv_access_ok k bytes s (a + n2w (n * bytes))) ∧
    cv_evex_mem_ok k bytes n mask a s)
End

Triviality cv_evex_mem_ok_eq:
  ∀n. cv_evex_mem_ok k bytes n mask a s ⇔ evex_mem_ok finite_storage k bytes n mask a s
Proof
  Induct >> simp[cv_evex_mem_ok_def, evex_mem_ok_def, cv_access_ok_eq]
QED

Definition cv_evex_load_lanes_def:
  cv_evex_load_lanes bytes 0 (mask:word64) a (s:finite_state) = (0w:512 word) ∧
  cv_evex_load_lanes bytes (SUC n) mask a s =
    let v = cv_evex_load_lanes bytes n mask a s in
    if word_bit n mask then
      v ‖ evex_pack_lane bytes n (le_word (cv_read_bytes bytes s (a + n2w (n * bytes))))
    else v
End

Triviality cv_evex_load_lanes_eq:
  ∀n. cv_evex_load_lanes bytes n mask a s =
      evex_load_lanes finite_storage bytes n mask a s
Proof
  Induct >> simp[cv_evex_load_lanes_def, evex_load_lanes_def, cv_read_bytes_eq]
QED

Definition cv_evex_store_lanes_def:
  cv_evex_store_lanes 0 (mask:word64) a (v:512 word) (s:finite_state) = s ∧
  cv_evex_store_lanes (SUC n) mask a v s =
    let t = cv_evex_store_lanes n mask a v s in
    if word_bit n mask then
      cv_write_bytes (le_bytes 4 (evex_lane 4 n v)) (a + n2w (n * 4)) t
    else t
End

Triviality cv_evex_store_lanes_eq:
  ∀n. cv_evex_store_lanes n mask a v s =
      evex_store_lanes finite_storage n mask a v s
Proof
  Induct >> simp[cv_evex_store_lanes_def, evex_store_lanes_def, cv_write_bytes_eq]
QED

Definition cv_evex_mask_bits_def:
  cv_evex_mask_bits s pred = evex_mask_bits finite_storage s pred
End

Definition cv_evex_merge_base_def:
  cv_evex_merge_base s d pred = evex_merge_base finite_storage s d pred
End

Definition cv_evex_read_def:
  cv_evex_read s len w bytes aligned mask src =
    evex_read finite_storage s len w bytes aligned mask src
End

Definition cv_evex_finish_def:
  cv_evex_finish d sae len result s = evex_finish finite_storage d sae len result s
End

Definition cv_evex_execute_vec_def:
  cv_evex_execute_vec op w wide aligned rc pred d v src len s =
    evex_execute_vec finite_storage op w wide aligned rc pred d v src len s
End

Definition cv_execute_avx512_def:
  cv_execute_avx512 i len s = execute_avx512 finite_storage i len s
End

Definition cv_execute_def:
  cv_execute c u i len s = execute_with finite_storage (abstract_cpu c) u i len s
End

Definition cv_read_ymmh_def:
  cv_read_ymmh s x = read_ymmh finite_storage s x
End

Definition cv_write_ymmh_def:
  cv_write_ymmh x v s = write_ymmh finite_storage x v s
End

Definition cv_write_vex_vec_def:
  cv_write_vex_vec vl d lo hi s = write_vex_vec finite_storage vl d lo hi s
End

Definition cv_read_vex_vec_def:
  cv_read_vex_vec s len vl src = read_vex_vec finite_storage s len vl src
End

Definition cv_store_vex_vec_def:
  cv_store_vex_vec vl a lo hi s = store_vex_vec finite_storage vl a lo hi s
End

Definition cv_gather_load_def:
  cv_gather_load s a iw dw idx i = gather_load finite_storage s a iw dw idx i
End

Definition cv_read_gather_def:
  cv_read_gather s shape a dst mask = read_gather finite_storage s shape a dst mask
End

Definition cv_pcmpstr_result_def:
  cv_pcmpstr_result vex lsz index d b imm len s =
    pcmpstr_result finite_storage vex lsz index d b imm len s
End

Definition cv_zero_vec_regs_def:
  cv_zero_vec_regs 0 (xs:word128 spt) = xs ∧
  cv_zero_vec_regs (SUC n) xs = insert_word (n2w n : word4) (0w:word128) (cv_zero_vec_regs n xs)
End

Triviality cv_zero_vec_regs_eq:
  ∀n xs. cv_zero_vec_regs n xs = zero_vec_regs finite_storage n xs
Proof
  Induct >> simp[cv_zero_vec_regs_def, zero_vec_regs_def, finite_storage_def]
QED

val aliases = [cv_read_reg_def, cv_write_reg_def, cv_read_xmm_def, cv_write_xmm_def,
               cv_read_ymmh_def, cv_write_ymmh_def, cv_write_vex_vec_def, cv_read_vex_vec_def,
               cv_store_vex_vec_def, cv_pcmpstr_result_def,
               cv_gather_load_def, cv_read_gather_def,
               cv_zero_vec_regs_eq, cv_read_bytes_eq, cv_access_ok_eq, cv_fetchable_eq, cv_write_bytes_eq,
               cv_write_masked_bytes_eq,
               cv_address_of_eq, cv_load_def, cv_store_def, cv_load128_def,
               cv_load80_def, cv_store80_def, cv_x87_read_phys_def, cv_x87_write_phys_def,
               cv_x87_push_def, cv_x87_arith_load_def, cv_x87_arith_write_def,
               cv_x87_push_float_def, cv_x87_store_result_def,
               cv_x87_extract_result_def, cv_x87_remainder_write_def,
               cv_x87_trans_calc_def,
               cv_x87_bcd_load_def,
               cv_x87_saved_env_def,
               cv_x87_trans_write_def,
               cv_x87_trans_execute_def,
               cv_x87_bcd_write_def,
               cv_x87_stack_tags_eq, cv_x87_save_regs_eq, cv_x87_load_regs_eq,
               cv_fxsave_xmms_eq, cv_fxrstor_xmms_eq,
               cv_x87_save_env_mem_def,
               cv_x87_restore_env_mem_def,
               cv_fxsave_mem_def,
               cv_fxrstor_mem_def,
               cv_x87_record_last_def, cv_x87_record_result_def,
               cv_mmx_read_q_def, cv_mmx_write_q_def, cv_mmx_write_def,
               cv_store128_def, cv_read_aligned_xmm_def, cv_read_sha_xmm_def, cv_read_vec_def, cv_maskmov_def,
               cv_read_operand_def,
               cv_write_operand_def, cv_write_sized_def, cv_push_def, cv_enter_frames_eq,
               cv_string_step_def, cv_execute_fp_arithmetic_def, cv_fp_approx_lane_def,
               cv_write_vfp_def, cv_execute_vfp_def, cv_execute_vfp_convert_def,
               cv_execute_vcvtph2ps_def, cv_write_vcvtps2ph_def, cv_execute_vcvtps2ph_def,
               cv_execute_vfma_def, cv_execute_simd_ext_def,
               cv_fp_approx_result_def, cv_execute_x87_mmx_def, cv_execute_sse_def,
               cv_execute_avx_def, cv_read_zmm_def, cv_write_zmm_def, cv_read_opmask_def, cv_write_opmask_def,
               cv_evex_mem_ok_eq, cv_evex_load_lanes_eq, cv_evex_store_lanes_eq,
               cv_evex_mask_bits_def, cv_evex_merge_base_def, cv_evex_read_def,
               cv_evex_finish_def, cv_evex_execute_vec_def, cv_execute_avx512_def,
               cv_execute_def, step_cv_def];

Triviality finite_storage_apply:
  finite_storage.get_reg f r = lookup_word 0w f r ∧
  finite_storage.put_reg r v f = insert_word r v f ∧
  finite_storage.get_xmm x g = lookup_word 0w x g ∧
  finite_storage.put_xmm g w x = insert_word g w x ∧
  finite_storage.get_st st i = lookup_word 0w st i ∧
  finite_storage.put_st i t st = insert_word i t st ∧
  finite_storage.get_byte m a = lookup_word 0w m a ∧
  finite_storage.put_byte a b m = insert_word a b m ∧
  finite_storage.get_perm p a = lookup_word no_access p a ∧
  finite_storage.put_zmmh g hi z = insert_word g hi z ∧
  finite_storage.get_zmmh z g = lookup_word 0w z g ∧
  finite_storage.get_zmm16 zx r = lookup_word 0w zx r ∧
  finite_storage.put_zmm16 r full zx = insert_word r full zx ∧
  finite_storage.get_opmask masks k = lookup_word 0w masks k ∧
  finite_storage.put_opmask k v masks = insert_word k v masks ∧
  finite_storage.zero_zmmh = LN
Proof
  simp[finite_storage_def]
QED

fun specialise_clause th =
  let
    val eq = SPEC_ALL th
    val args = snd (strip_comb (lhs (concl eq)))
    val arg = hd args
    val storage = ``finite_storage``
    val cpu_only = type_of arg = ``:x86_cpu``
    val theta = if cpu_only then []
                else match_type (type_of arg) (type_of storage)
    val storage_inst = if cpu_only then []
                       else [inst theta arg |-> storage]
    val cpu = mk_var ("c", ``:finite_cpu``)
    val cpu_term = mk_comb (``abstract_cpu``, cpu)
    val cpu_inst = case List.find (fn a => type_of a = ``:x86_cpu``) args of
                     NONE => []
                   | SOME a => [a |-> cpu_term]
  in
    INST (cpu_inst @ storage_inst) (INST_TYPE theta eq)
    |> PURE_REWRITE_RULE (map (GSYM o SPEC_ALL) aliases)
    |> SIMP_RULE (srw_ss()) [finite_storage_apply, abstract_cpu_def,
                              abstract_cpu_bit_scan_zero, abstract_cpu_shld16_over,
                              abstract_cpu_bswap16, abstract_cpu_approx,
                              abstract_cpu_pause_rexb, abstract_cpu_x87, abstract_cpu_sha]
    |> PURE_REWRITE_RULE (map (GSYM o SPEC_ALL) aliases)
  end;

fun translate th =
  cv_auto_trans (PURE_REWRITE_RULE [lookup_word_def, insert_word_def] th);

fun translate_specialised th =
  translate (LIST_CONJ (map specialise_clause (CONJUNCTS (SPEC_ALL th))));

fun at_finite_state th =
  let
    val def = SPEC_ALL th
    val state = List.last (snd (strip_comb (lhs (concl def))))
  in INST_TYPE (match_type (type_of state) ``:finite_state``) def end;

val aes_sbox_pre_def = cv_auto_trans_pre "aes_sbox_pre" Sbox_def;
val aes_inv_sbox_pre_def = cv_auto_trans_pre "aes_inv_sbox_pre" InvSbox_def;

val byte_bound = SIMP_RULE (srw_ss()) [] (INST_TYPE [alpha |-> ``:8``] w2n_lt);

Theorem aes_sbox_pre[cv_pre]:
  aes_sbox_pre x
Proof
  simp[aes_sbox_pre_def, byte_bound]
QED

Theorem aes_inv_sbox_pre[cv_pre]:
  aes_inv_sbox_pre x
Proof
  simp[aes_inv_sbox_pre_def, byte_bound]
QED

(* Instantiate the upstream higher-order maps at their fixed round operations. *)
fun translate_aes_map def map_def =
  cv_auto_trans (SIMP_RULE std_ss [map_def] (AP_THM def
    (mk_var ("s", dom_rng (type_of (lhs (concl def))) |> #1))));

val () = app cv_auto_trans
  [to_state_def, from_state_def, ShiftRows_def, InvShiftRows_def,
   xmm_to_aes_def, aes_pack_column_def, aes_to_xmm_def];
val () = app (fn def => translate_aes_map def genSubBytes_def) [SubBytes_def, InvSubBytes_def];
val () = app (cv_auto_trans o REWRITE_RULE [mult_unroll]) [MultCol_def, InvMultCol_def];
val () = app (fn def => translate_aes_map def genMixColumns_def) [MixColumns_def, InvMixColumns_def];
val () = app cv_auto_trans [aes_round_result_def, aes_imc_result_def, sub_word_def,
                             aes_keygen_assist_def];

val () = app cv_auto_trans
  [sha_dword_def, sha_dwords_def, sha_choose_def, sha_majority_def, sha1_round_def,
   sha1_rounds_def, sha256_sigma0_def, sha256_sigma1_def, sha256_round_def,
   sha256_rounds_def, sha_result_def];

val () = cv_auto_trans decode_def;
val () = app cv_auto_trans [lane32_def, lanes32_def, lane64_def, lanes64_def, paddd_def,
                            paddq_def, bytes_eq_def, lane_signs_def, byte_signs_def, phaddd_def,
                            pcmpgtq_lane_def, mul32_def, pmul_even_def, sat16_def,
                            sat_pair_def, pack_dwords_def, lane16_def, lane8_def, words32_def,
                            madd_pair_def, pmaddwd_def, maddubs_word_def, pmaddubsw_def,
                            sat8_def, sat_quad_def, pack_words_def, byte_lane_def,
                            byte_quad_def, byte_lanes_def, avg16_def, pavgw_def,
                            arithmeticTheory.ABS_DIFF_def, sad8_def, psadbw_def,
                            minpos_aux_def, phminposuw_def, lane_mask_def, lane_def,
                            lane_signed_def, saturate_def, lane_result_def, lanewise_def,
                            interleave_def, narrow_def, lane_shift_def, shift_lanes_def,
                            insert_lane_def, dup_lanes32_def, hlanes_def, extend_lanes_def,
                            blend_lanes_def, sad_byte_def, sad4_def, mpsad_words_def, mpsadbw_def, insertps_def,
                            str_elem_def, str_le_def, str_any_def, str_ranges_def, str_ordered_def,
                            str_bit_def, str_mask_def, str_elen_def, str_ilen_def, str_index_def,
                            expand_mask_def,
                            pbinop_bytes_def, pimm_bytes_def, vex_bytes_def, vex_pbinop_bytes_def,
                            vex_pbinop_high_def, vex_high_imm_def, vex_imm_src_def, blend_mask_def,
                            vex_aligned_def, vstr_size_def, pshufd_def, word16_at_def, pshufw_def,
                            pshufb_def, pshift_def, psrad_def,
                            ptest_flags_def, movmsk_half_def, crc32c_bit_def, crc32c_bits_def, pshiftdq_def,
                            clmul_def, pclmul_def, palignr_def, pdep_aux_def, pext_aux_def,
                            pblendvb_def, pcmpd_lane_def, pcmpd_def, pwiden_byte_def,
                            pwiden_pair_def, pwiden_def, pbinop_result_def, pimm_result_def,
                            gf256_mul_def, gf256_inv_def, gf256_affine_def, gfni_result_def,
                            vnni_products_def, vnni_lane_def, vnni_result_def];
val () = app cv_auto_trans
  [vperm2_half_def, vperm_lane_def, vperm32_half_def, vperm64_half_def, vpermil_lanes_def,
   vpermil_half_def, vpermil_imm_half_def, broadcast_bytes_def, broadcast_lanes_def,
   broadcast_half_def, vshift_lanes_def, vshift_half_def, vptest_flags_def, vtest_flags_def, vmask_merge_def,
   gather_layout_def, gather_lanes_def];
val () = cv_auto_trans
  (SIMP_RULE (srw_ss())
     [fp_daz_def, fp_order_def, fp_compare_bits, fp_magnitude_lt_def,
      fp_real_lt_def, fp_is_nan_bits, fp_is_infinite_bits, fp_is_zero_bits,
      fp_is_subnormal_bits, fp_is_signalling_bits, fp32_to_float_def,
      fp64_to_float_def, float_component_equality, word_L_def, word_T_def,
      INT_MIN_def, UINT_MAX_def, LET_THM] fp_operands_def);

val () = app cv_auto_trans
  [fp_relation_def, fp_cmp_signalling_def, fp_lane_def, fp_lanes_def, fp_masked_def];
val () = app (cv_auto_trans o SIMP_RULE (srw_ss()) [fp_daz_def, word_L_def, INT_MIN_def])
             [sd_daz_def, ss_daz_def];
val () = app cv_auto_trans
  [fp_rounding_def, sd_arithmetic_def, ss_arithmetic_def, fp_exception_bits_def,
   sd_lane_def, ss_lane_def, fp_float_sign_mask_def, fp_float_nan_def,
   fp_float_signalling_def, fp_float_quiet_def, fp_arith_lane_def,
   fp_float_daz_def, fp_to_integer_def, fp_to_signed_def, sd_to_signed_def, fp_from_integer_def,
   fp_round_lane_def, fp_vector_size_def, fp_vector_lane_def, fp_vector_lanes_def,
   fp_dot_mul_def, fp_dot_pair_def, fp_dot_mask_def, fp_dot_def, fp_vector_result_def,
   fp_convert_bytes_def, fp_widen_def, fp_narrow_def, fp_convert_lane_def,
   fp_convert_lanes_def, fp_convert_result_def, fp_dq2pd_result_def, fp_pd2dq_result_def,
   vfp_layout_def, vfp_dot_layout_def, vfp_horizontal_op_def, vfp_approx_layout_def,
   vfp_lane_result_def, vfp_convert_widens_def, vfp_convert_narrows_def, vfp_convert_half_def,
   f16c_widen_lane_def, f16c_narrow_lane_def, f16c_lanes_def];
val () = app cv_auto_trans
  [fp_float_inf_def, fp_float_zero_def, fp_float_subnormal_def, fp_fma_arithmetic_def,
   fp_fma_lane_def, fma_signs_def, fma_scalar_signs_def, fma_operands_def,
   fp_fma_lanes_def, vfma_half_def];
fun translate_x87 def =
  cv_auto_trans (INST_TYPE (map (fn ty => ty |-> ``:word80 spt``)
                           (type_vars_in_term (concl def))) def);

val () = app translate_x87
  [x87_init_def, x87_status_word_def, x87_pending_def, x87_cc_def, x87_empty_def,
   x87_free_def, x87_pop_def, x87_indefinite_def, x87_stack_status_def,
   x87_control_def, x87_mmx_def];
val () = app translate [cv_read_bytes_def, cv_access_ok_def, cv_fetchable_def,
                        cv_write_bytes_def, cv_write_masked_bytes_def, cv_evex_mem_ok_def];
val () = app translate_specialised
  [read_reg_def, write_reg_def, read_xmm_def, write_xmm_def, read_ymmh_def, write_ymmh_def,
   write_vex_vec_def];
val () = translate cv_zero_vec_regs_def;
val () = app translate [address_offset_def, add_address_disp_def, segment_base_def,
                        gather_address_def];
val () = translate cv_address_of_def;
val () = app translate_specialised
  [load_def, store_def, load128_def, store128_def, read_aligned_xmm_def, read_sha_xmm_def,
   read_vec_def, read_vex_vec_def, maskmov_def, write_sized_def,
   store_vex_vec_def, pcmpstr_result_def, read_operand_def, write_operand_def, push_def,
   gather_load_def];
val () = translate_specialised
  (SIMP_RULE bool_ss [LET_THM, pairTheory.ELIM_UNCURRY] read_gather_def);
val () = translate cv_enter_frames_def;
Triviality x87_write_phys_constructor:
  x87_write_phys ops r v x =
    x87_state (ops.put_st r v x.st) x.top x.fcw x.fsw
              (x.tags || (1w << w2n r)) x.fip x.fdp x.fop x.save_context
Proof
  simp[x87_write_phys_def, x87_state_component_equality]
QED

Triviality cv_load80_eq:
  cv_load80 a s =
    if cv_access_ok Read 10 s a then
      SOME ((w2w (le_word (cv_read_bytes 2 s (a + 8w))) << 64) ||
            w2w (le_word (cv_read_bytes 8 s a)) : word80)
    else NONE
Proof
  simp[cv_load80_def, load80_def, cv_access_ok_eq, cv_read_bytes_eq]
QED

Triviality cv_store80_eq:
  cv_store80 a v s =
    if cv_access_ok Write 10 s a then
      Next (cv_write_bytes (le_bytes 8 (w2w v) ++ le_bytes 2 (w2w (v >>> 64))) a s)
    else Fault Store
Proof
  simp[cv_store80_def, store80_def, cv_access_ok_eq, cv_write_bytes_eq]
QED

val () = app translate [cv_load80_eq, cv_store80_eq];

(* The binary32 and binary64 ancestors both translate integer ABS. *)
val () = cv_rep_delete "binary32Arith.cv_ABS_thm";

val () = app cv_auto_trans
  [f80_is_nan_def, f80_compare_def, f80_integer_def, f80_round_quotient_def,
   f80_to_integer_def, f80_round_integral_def, f80_narrow_def, f80_scale_def];
Triviality f80_significand_nonzero:
  f80_class w ≠ B80Zero ∧ f80_class w ≠ B80Unsupported ⇒ f80_significand w ≠ 0
Proof
  `word_bit 63 w ⇔ f80_significand w DIV 2 ** 63 = 1` by
    (CONV_TAC (LAND_CONV (RAND_CONV (REWR_CONV (GSYM n2w_w2n)))) >>
     simp[word_bit_n2w, bitTheory.BIT_def, bitTheory.BITS_THM2, f80_significand_def]) >>
  Cases_on `f80_significand w = 0` >> fs[f80_class_def] >>
  Cases_on `f80_exponent w = 0` >> fs[]
QED

val f80_extract_pre_def = cv_auto_trans_pre "f80_extract_pre" f80_extract_def;
val f80_remainder_pre_def = cv_auto_trans_pre "f80_remainder_pre" f80_remainder_def;

Theorem f80_extract_pre[cv_pre]:
  f80_extract_pre w
Proof
  rw[f80_extract_pre_def] >> metis_tac[f80_significand_nonzero]
QED

Theorem f80_remainder_pre[cv_pre]:
  f80_remainder_pre nearest underflow_masked a b
Proof
  rw[f80_remainder_pre_def, f80_units_def] >> metis_tac[f80_significand_nonzero]
QED

val () = app cv_auto_trans
  [x87_trans_push_def, x87_trans_pop_def, x87_trans_trig_def, x87_trans_range_def,
   x87_tan_special_operand_def, x87_atan_axis_def, x87_log_special_def, x87_trans_special_def,
   x87_bcd_decode_def, x87_bcd_encode_def, x87_bcd_indefinite_def, x87_bcd_store_def,
   x87_image_num_def, x87_env_length_def, x87_full_tag_def, x87_abridge_tags_def,
   x87_encode_env_def, x87_decode_env_def, x87_profile_value_def];
val () = translate_x87 x87_restore_env_def;
val () = app translate
  [cv_x87_stack_tags_def, cv_x87_save_regs_def, cv_x87_load_regs_def,
   cv_fxsave_xmms_def, cv_fxrstor_xmms_def];

Triviality cv_x87_trans_calc_eq:
  cv_x87_trans_calc c op cw a b =
    case x87_trans_special op (fp_rounding (w2w cw << 3)) a b of
      SOME ans => SOME ans
    | NONE =>
        case c of CpuX87 p =>
          if x87_trans_push op then ALOOKUP p.trans (op,cw,a,0w)
          else OPTION_MAP (λ(v, raised, up). (v, 0w, raised, up))
                 (x87_profile_value p op cw a (if x87_trans_pop op then b else 0w))
        | _ => NONE
Proof
  Cases_on `op` >> Cases_on `c` >>
  simp[cv_x87_trans_calc_def, x87_trans_calc_def, x87_trans_approx_def, default_cpu_def, abstract_cpu_def]
QED

val () = cv_auto_trans cv_x87_trans_calc_eq;
val () = app cv_auto_trans [x87_load_integer_def, x87_examine_def, x87_constant_word_def];
val () = translate (at_finite_state x87_compare_result_def);

val () = app translate_specialised
  [fp_approx_lane_def, fp_approx_result_def, string_step_def, execute_fp_arithmetic_def,
   write_vfp_def, execute_vfp_def, execute_vfp_convert_def,
   execute_vcvtph2ps_def, write_vcvtps2ph_def, execute_vcvtps2ph_def,
   execute_vfma_def, execute_simd_ext_def,
   x87_read_phys_def, x87_write_phys_constructor,
   x87_push_def, x87_arith_load_def, x87_arith_write_def,
   x87_push_float_def, x87_store_result_def, x87_extract_result_def, x87_remainder_write_def,
   x87_bcd_load_def, x87_saved_env_def, mmx_write_def, mmx_read_q_def, mmx_write_q_def];
val () = app (translate_specialised o at_finite_state)
  [x87_trans_write_def, x87_trans_execute_def, x87_bcd_write_def,
   x87_save_env_mem_def, fxsave_mem_def];

Triviality x87_set_st_constructor:
  (x with st := st) = x87_state st x.top x.fcw x.fsw x.tags x.fip x.fdp x.fop x.save_context
Proof
  simp[x87_state_component_equality]
QED

Triviality fxrstor_state_constructor:
  (s with <| x87 := x; xmm := xmm; mxcsr := mxcsr; rip := rip |>) =
  x86_machine s.regs xmm s.ymmh s.fs_base s.gs_base rip s.flags s.df mxcsr x s.mem s.perms
              s.zmmh s.zmm16 s.opmask
Proof
  simp[x86_machine_component_equality]
QED

val () = translate_specialised
  (SIMP_RULE bool_ss [x87_set_st_constructor] (at_finite_state x87_restore_env_mem_def));
val () = translate_specialised
  (SIMP_RULE bool_ss [x87_set_st_constructor, fxrstor_state_constructor] (at_finite_state fxrstor_mem_def));
Triviality x87_set_save_context_constructor:
  (x with save_context := context) =
    x87_state x.st x.top x.fcw x.fsw x.tags x.fip x.fdp x.fop context
Proof
  simp[x87_state_component_equality]
QED

Triviality x87_set_last_pointers_constructor:
  (context with <| last_instruction := instr; last_operand := operand |>) =
    x87_save_context instr operand context.restored_selectors
Proof
  simp[x87_save_context_component_equality]
QED

val () = translate_specialised
  (SIMP_RULE bool_ss [x87_set_save_context_constructor, x87_set_last_pointers_constructor]
     x87_record_last_def);
val () = app cv_auto_trans
  [evex_broadcast_def, evex_lane_def, evex_pack_lane_def, evex_lane_result_def,
   evex_lanes_def, evex_mxcsr_def, evex_has_active_lane_def,
   k_binary_result_def, k_test_flags_def];
val () = app cv_auto_trans [cv_evex_load_lanes_def, cv_evex_store_lanes_def];
val () = app translate_specialised
  [read_zmm_def, write_zmm_def, read_opmask_def, write_opmask_def,
   evex_mask_bits_def, evex_merge_base_def,
   evex_read_def,
   evex_finish_def, evex_execute_vec_def, execute_avx512_def];

val () = app translate_specialised
  [x87_record_result_def, execute_x87_mmx_def, execute_sse_def, execute_avx_def,
   execute_with_dispatch_def, step_with_def];
