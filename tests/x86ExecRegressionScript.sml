Theory x86ExecRegression
Ancestors x86TestHarness
Libs cv_transLib wordsLib

(* Model-only checks for fail-closed behavior. *)
Definition place_def:
  place address bytes (s:finite_state) = s with mem := put_many address bytes s.mem
End

Definition set_perm_def:
  set_perm address p (s:finite_state) = s with perms := insert address p s.perms
End

Definition set_rip_def:
  set_rip address (s:finite_state) = s with rip := address
End

val () = cv_auto_trans place_def;
val () = cv_auto_trans set_rip_def;
val () = cv_auto_trans set_perm_def;

val start = ``test_state [] (0x100100w, REPLICATE 16 0w, REPLICATE 16 0w, 0w, [], 0w,
                             perm T T F, perm T T F)``;

fun check_fault name state reason =
  let
    val result = cv_eval ``step_cv CpuFault (word_flags 0w) ^state``
    val expected = ``Fault ^reason : finite_state x86_result``
  in
    if aconv (rhs (concl result)) expected then ignore (save_thm (name, result))
    else raise Fail (name ^ ": expected " ^ term_to_string expected)
  end;

(* xor eax, eax with its second byte writable *)
val () = check_fault "fetch_rejects_writable_code"
  ``set_perm 0x100101 (perm T T T)
      (place 0x100100 [0x31w; 0xC0w] ^start)`` ``Fetch``;
(* xor eax, eax straddling the end of the code page *)
val () = check_fault "fetch_rejects_instruction_past_code"
  ``set_rip 0x100FFFw (place 0x100FFF [0x31w; 0xC0w] ^start)`` ``Fetch``;
(* 31 then 00, a xor to memory if the second byte were fetched *)
val () = check_fault "fetch_rejects_undecodable_instruction_past_code"
  ``set_rip 0x100FFFw (place 0x100FFF [0x31w; 0x00w] ^start)`` ``Fetch``;
(* ud2 *)
val () = check_fault "unmodelled_opcode_is_unsupported"
  ``place 0x100100 [0x0Fw; 0x0Bw] ^start`` ``Unsupported``;
val () = check_fault "pause_rexb_without_cpu_choice_is_unsupported"
  ``place 0x100100 [0xF3w; 0x41w; 0x90w] ^start`` ``Unsupported``;

(* Replay the full register results of the native PAUSE probe. *)
local
  fun registers a b = ``^a::REPLICATE 3 0w ++
    0x300FF8w::REPLICATE 3 0w ++ ^b::REPLICATE 7 (0w:word64)``
  val input_regs = registers ``0x123456789ABCDEF0w:word64`` ``0xFEDCBA9876543210w:word64``
  fun replay (name, code, stop, exchanged) =
    let
      fun check suffix cpu expected =
        save_thm (name ^ suffix, EQT_ELIM (cv_eval
          ``agrees (CpuPauseRexB ^cpu)
              (^code, (0x100100w, ^input_regs, REPLICATE 16 0w, 0w, [],
                       0x1001F0w, perm T T F, perm T T F),
               Reached ^stop ^expected (REPLICATE 16 0w) 0w 0xCD5w, [], [])``))
    in
      ignore (check "_pause" T input_regs);
      ignore (check "_xchg" F exchanged)
    end
  val exchanged16 = registers ``0x123456789ABC3210w:word64`` ``0xFEDCBA987654DEF0w:word64``
in
  val () = List.app replay
    [("pause_rexb_32", ``[0xF3w; 0x41w; 0x90w]:word8 list``, ``0x100103w:word64``,
      registers ``0x76543210w:word64`` ``0x9ABCDEF0w:word64``),
     ("pause_rexb_64", ``[0xF3w; 0x49w; 0x90w]:word8 list``, ``0x100103w:word64``,
      registers ``0xFEDCBA9876543210w:word64`` ``0x123456789ABCDEF0w:word64``),
     ("pause_rexb_66_f3", ``[0x66w; 0xF3w; 0x41w; 0x90w]:word8 list``,
      ``0x100104w:word64``, exchanged16),
     ("pause_rexb_f3_66", ``[0xF3w; 0x66w; 0x41w; 0x90w]:word8 list``,
      ``0x100104w:word64``, exchanged16)]
end;

(* 15 operand-size prefixes: no instruction within the 15-byte limit *)
val () = check_fault "prefixes_past_length_limit_are_unsupported"
  ``place 0x100100 (REPLICATE 15 0x66w) ^start`` ``Unsupported``;
(* ud2 in the last two bytes of the code page: no further byte is needed *)
val () = check_fault "unmodelled_opcode_at_end_of_code_is_unsupported"
  ``set_rip 0x100FFEw (place 0x100FFE [0x0Fw; 0x0Bw] ^start)`` ``Unsupported``;
(* nops RIP-relative and without base cut short by the end of the code
   page: their displacements lie past it, so the step faults on the fetch *)
val () = check_fault "nop_rip_relative_at_end_of_code_is_truncated"
  ``set_rip 0x100FFDw (place 0x100FFD [0x0Fw; 0x1Fw; 0x05w] ^start)`` ``Fetch``;
val () = check_fault "nop_without_base_at_end_of_code_is_truncated"
  ``set_rip 0x100FFCw (place 0x100FFC [0x0Fw; 0x1Fw; 0x04w; 0x25w] ^start)`` ``Fetch``;
(* 66, a REX byte and 0F at the end of the code page: the next byte decides
   between an SSE2 form (66 44 0F EF C1, pxor) and a rejected one, so the
   step faults on the fetch. *)
val () = check_fault "sse_prefix_rex_0f_at_end_of_code_is_truncated"
  ``set_rip 0x100FFDw (place 0x100FFD [0x66w; 0x44w; 0x0Fw] ^start)`` ``Fetch``;
(* The same with REX.W: the next byte decides between movq r64, xmm
   (66 48 0F 7E) and a rejected form. *)
val () = check_fault "sse_prefix_rex_w_0f_at_end_of_code_is_truncated"
  ``set_rip 0x100FFDw (place 0x100FFD [0x66w; 0x48w; 0x0Fw] ^start)`` ``Fetch``;
(* F3 REX.W 0F: the next byte decides between a bit count (F3 48 0F BC,
   tzcnt) and a rejected form, so the step faults on the fetch. *)
val () = check_fault "f3_rex_w_0f_at_end_of_code_is_truncated"
  ``set_rip 0x100FFDw (place 0x100FFD [0xF3w; 0x48w; 0x0Fw] ^start)`` ``Fetch``;
(* F3 with another legacy prefix, and REX.W 81, at the end of the code
   page: an opcode can still complete them (66 F3 0F BC, tzcnt; REX.W 81
   /r id), so the step faults on the fetch. *)
val () = check_fault "f3_66_at_end_of_code_is_truncated"
  ``set_rip 0x100FFEw (place 0x100FFE [0xF3w; 0x66w] ^start)`` ``Fetch``;
val () = check_fault "two_e_f3_at_end_of_code_is_truncated"
  ``set_rip 0x100FFEw (place 0x100FFE [0x2Ew; 0xF3w] ^start)`` ``Fetch``;
val () = check_fault "rex_w_81_at_end_of_code_is_truncated"
  ``set_rip 0x100FFEw (place 0x100FFE [0x48w; 0x81w] ^start)`` ``Fetch``;
(* Prefixes an opcode can still complete: the step faults on the fetch. *)
val () = check_fault "f3_at_end_of_code_is_truncated"
  ``set_rip 0x100FFFw (place 0x100FFF [0xF3w] ^start)`` ``Fetch``;
val () = check_fault "f3_rex_w_at_end_of_code_is_truncated"
  ``set_rip 0x100FFEw (place 0x100FFE [0xF3w; 0x48w] ^start)`` ``Fetch``;
val () = check_fault "sse_prefix_rex_at_end_of_code_is_truncated"
  ``set_rip 0x100FFEw (place 0x100FFE [0x66w; 0x44w] ^start)`` ``Fetch``;
val () = check_fault "sse_prefix_rex_w_at_end_of_code_is_truncated"
  ``set_rip 0x100FFEw (place 0x100FFE [0x66w; 0x48w] ^start)`` ``Fetch``;
val () = check_fault "nop_prefixes_at_end_of_code_is_truncated"
  ``set_rip 0x100FFEw (place 0x100FFE [0x66w; 0x2Ew] ^start)`` ``Fetch``;
val () = check_fault "nop_group_digit_1_at_end_of_code_is_truncated"
  ``set_rip 0x100FFDw (place 0x100FFD [0x0Fw; 0x1Fw; 0x48w] ^start)`` ``Fetch``;
(* xor r/m32, r32; shl r/m32, cl; and r/m32, imm8; and mov m8, ah, each
   with a RIP-relative ModRM byte at the end of the code page: the
   displacement lies past it, so the step faults on the fetch *)
val () = check_fault "xor_to_memory_at_end_of_code_is_truncated"
  ``set_rip 0x100FFEw (place 0x100FFE [0x31w; 0x05w] ^start)`` ``Fetch``;
val () = check_fault "shift_of_memory_at_end_of_code_is_truncated"
  ``set_rip 0x100FFEw (place 0x100FFE [0xD3w; 0x25w] ^start)`` ``Fetch``;
val () = check_fault "and_imm_to_memory_at_end_of_code_is_truncated"
  ``set_rip 0x100FFEw (place 0x100FFE [0x83w; 0x25w] ^start)`` ``Fetch``;
val () = check_fault "byte_store_from_ah_at_end_of_code_is_truncated"
  ``set_rip 0x100FFEw (place 0x100FFE [0x88w; 0x25w] ^start)`` ``Fetch``;
(* F2 and F3 together, which no opcode completes, at the end of the code
   page: rejected from the bytes there, not fetched further *)
val () = check_fault "f2_f3_at_end_of_code_is_unsupported"
  ``set_rip 0x100FFEw (place 0x100FFE [0xF2w; 0xF3w] ^start)`` ``Unsupported``;
(* mov %eax, 0xffefa(%rip), a store to 0x200000, with that byte readable,
   writable and executable: the model denies stores to executable memory. *)
val () = check_fault "store_rejects_executable_memory"
  ``set_perm 0x200000 (perm T T T)
      (place 0x100100 [0x89w; 0x05w; 0xFAw; 0xFEw; 0x0Fw; 0x00w] ^start)`` ``Store``;
(* The same store with that byte writable but neither readable nor
   executable: the model allows stores only to readable bytes. *)
val () = check_fault "store_rejects_unreadable_memory"
  ``set_perm 0x200000 (perm F T F)
      (place 0x100100 [0x89w; 0x05w; 0xFAw; 0xFEw; 0x0Fw; 0x00w] ^start)`` ``Store``;
(* movups %xmm0, 0xffef9(%rip), a 16-byte store to 0x200000, with only its
   last byte 0x20000F executable as well: the whole store is denied. *)
val () = check_fault "store128_rejects_executable_last_byte"
  ``set_perm 0x20000F (perm T T T)
      (place 0x100100 [0x0Fw; 0x11w; 0x05w; 0xF9w; 0xFEw; 0x0Fw; 0x00w] ^start)`` ``Store``;
(* enter $0x10, $0 with RSP 0x300008: pushing RBP to 0x300000 succeeds, but
   the final RSP 0x2FFFF0 is unmapped, and ENTER faults if a write there
   would (QEMU doesn't check, so no generated case shows this). *)
val () = check_fault "enter_rejects_unwritable_final_rsp"
  ``test_state [0xC8w; 0x10w; 0x00w; 0x00w]
      (0x100100w, 0w::0w::0w::0w::0x300008w::REPLICATE 11 0w, REPLICATE 16 0w, 0w, [], 0w,
       perm T T F, perm T T F)`` ``Store``;

(* 67 rep movsb and 67 rep stosb with ECX 0 and the upper half of RCX or
   RDI set: Intel CPUs clear it and AMD CPUs keep it, so the model faults. *)
val () = check_fault "a32_rep_zero_count_with_upper_rcx_is_unsupported"
  ``test_state [0x67w; 0xF3w; 0xA4w]
      (0x100100w, 0w::0x100000000w::REPLICATE 14 0w, REPLICATE 16 0w, 0w, [], 0w,
       perm T T F, perm T T F)`` ``Unsupported``;
val () = check_fault "a32_rep_stos_zero_count_with_upper_rdi_is_unsupported"
  ``test_state [0x67w; 0xF3w; 0xAAw]
      (0x100100w, REPLICATE 7 0w ++ 0x100200000w::REPLICATE 8 0w, REPLICATE 16 0w, 0w, [], 0w,
       perm T T F, perm T T F)`` ``Unsupported``;

(* CPUs differ on whether these obsolete controls check pending exceptions. *)
val pending_x87 = ``^start with x87 :=
  (x87_init (LN:word80 spt) with <| fcw := 0x037Bw; fsw := 0x8084w; top := 3w |>)``;

val () = List.app (fn (name, opcode) =>
    check_fault name ``place 0x100100 [0xDBw; ^opcode] ^pending_x87`` ``Unsupported``)
  [("fneni_pending_is_unsupported", ``0xE0w:word8``),
   ("fndisi_pending_is_unsupported", ``0xE1w:word8``),
   ("fnsetpm_pending_is_unsupported", ``0xE4w:word8``)];

val invalid_bcd_input = ``place 0x200000 [0x0Aw]
  (place 0x100100 [0xDFw; 0x25w; 0xFAw; 0xFEw; 0x0Fw; 0w] ^start)``;
val () = check_fault "fbld_invalid_digit_needs_cpu_profile" invalid_bcd_input ``Unsupported``;
val () = ignore (save_thm ("fbld_uses_profile_for_invalid_digit", EQT_ELIM (cv_eval
  ``case step_cv (CpuX87 <| trans := []; partial := []; invalid_bcd := [(0xAw, 0x3FFF8000000000000000w)];
                            save_pointers := []; save_selectors := []; save_mxcsr_mask := NONE |>)
                 (word_flags 0w) ^invalid_bcd_input of
      Next t => t.rip = 0x100106w ∧ t.x87.top = 7w ∧
                cv_x87_read_phys t.x87 7w = 0x3FFF8000000000000000w
    | _ => F``)));

val () = check_fault "fxrstor_rejects_reserved_mxcsr"
  ``place 0x20001A [1w]
      (place 0x100100 [0x0Fw; 0xAEw; 0x0Dw; 0xF9w; 0xFEw; 0x0Fw; 0w] ^start)`` ``Unsupported``;

(* rep stosb with RCX 3: one step stores one byte, counts RCX down and
   advances RDI, leaving RIP on the instruction until RCX reaches 0. *)
Definition one_step_def:
  one_step (s:finite_state) =
    case step_cv CpuFault (word_flags 0w) s of
      Next t => SOME (t.rip, read_regs 8 0 t.regs, read_mem 0x200000 2 t.mem)
    | Fault _ => NONE
End

val () = cv_auto_trans one_step_def;

val result = cv_eval
  ``one_step (test_state [0xF3w; 0xAAw]
       (0x100100w, [0x41w; 3w; 0w; 0w; 0w; 0w; 0w; 0x200000w] ++ REPLICATE 8 0w,
        REPLICATE 16 0w, 0w, [], 0w, perm T T F, perm T T F))``;
val expected =
  ``SOME (0x100100w:word64, [0x41w; 2w; 0w; 0w; 0w; 0w; 0w; 0x200001w:word64],
         [0x41w; 0w:word8])``;
val () =
  if aconv (rhs (concl result)) expected then ignore (save_thm ("rep_does_one_iteration_per_step", result))
  else raise Fail ("rep_does_one_iteration_per_step: got " ^ term_to_string (rhs (concl result)));

(* 67 movl 0x80000000(%eip), %eax at 0x100100, 7 bytes long: the
   sum RIP + 7 + disp is 0xFFFFFFFF80100107 and truncates to 0x80100107, where
   the four readable bytes are. The harness's fixed pages can't show this: from
   the code page a 32-bit displacement never leaves the low 4 GiB for mapped
   data, so no generated case reaches data only after truncation. *)
val result = cv_eval
  ``one_step (set_perm 0x8010010A (perm T F F) (set_perm 0x80100109 (perm T F F)
       (set_perm 0x80100108 (perm T F F) (set_perm 0x80100107 (perm T F F)
         (place 0x80100107 [0x78w; 0x56w; 0x34w; 0x12w]
           (place 0x100100 [0x67w; 0x8Bw; 0x05w; 0x00w; 0x00w; 0x00w; 0x80w] ^start))))))``;
val expected =
  ``SOME (0x100107w:word64, [0x12345678w; 0w; 0w; 0w; 0w; 0w; 0w; 0w:word64], [0w; 0w:word8])``;
val () =
  if aconv (rhs (concl result)) expected then ignore (save_thm ("a32_rip_relative_truncates_the_address", result))
  else raise Fail ("a32_rip_relative_truncates_the_address: got " ^ term_to_string (rhs (concl result)));

val x87_two = ``0x40008000000000000000w:word80``;
val x87_clear_status = ``0w:word16``;

fun x87_test_start control left right status =
  let
    val stack = rhs (concl (EVAL
      ``x87_init (put_many 0 [^left; ^right] LN)
          with <| fcw := ^control; tags := 3w; fsw := ^status |>``))
  in
    ``^start with x87 := ^stack``
  end;

val compare_c1_start =
  x87_test_start ``0x037Fw:word16`` ``0x3FFF8000000000000000w:word80`` x87_two ``0x4700w:word16``;
val compare_cc = ``λr:finite_state x86_result.
  case r of Next s => SOME (s.x87.fsw && 0x4700w) | Fault _ => NONE``;

fun check_compare_c1 (name, opcodes) (suffix, flags) =
  let
    val test_name = name ^ "_c1_preserved_of_" ^ suffix
    val result = cv_eval ``step_cv CpuFault (word_flags ^flags)
      (place 0x100100 ^opcodes ^compare_c1_start)``
    val observed = AP_TERM compare_cc result
    val response = TRANS observed (EVAL (rhs (concl observed)))
    val expected = ``SOME (0x4700w:word16)``
  in
    if aconv (rhs (concl response)) expected then ignore (save_thm (test_name, response))
    else raise Fail (test_name ^ ": got " ^ term_to_string (rhs (concl response)))
  end;

val () = app (fn insn => app (check_compare_c1 insn)
    [("clear", ``0w:word64``), ("set", ``0x800w:word64``)])
  [("fcomi", ``[0xDBw; 0xF1w]:word8 list``),
   ("fcomip", ``[0xDFw; 0xF1w]:word8 list``),
   ("fucomi", ``[0xDBw; 0xE9w]:word8 list``),
   ("fucomip", ``[0xDFw; 0xE9w]:word8 list``)];

val partial_start =
  x87_test_start ``0x037Fw:word16`` ``0x40408000000000000000w:word80`` x87_two x87_clear_status;
val () = check_fault "fprem_rejects_partial_reduction"
  ``place 0x100100 [0xD9w; 0xF8w] ^partial_start`` ``Unsupported``;

local
  val a = ``0x00038000000000000002w:word80``
  val b = ``3w:word80``
  val stack = x87_test_start ``0x036Fw:word16`` a b x87_clear_status
  fun check (name, opcode, nearest) =
    ignore (save_thm (name ^ "_partial_reduction_faults_on_unmasked_underflow",
      EQT_ELIM (cv_eval
        ``step_cv (CpuX87 <| trans := []; partial := [((^nearest, ^a, ^b), 4w)];
                              invalid_bcd := []; save_pointers := []; save_selectors := [];
                              save_mxcsr_mask := NONE |>)
             (word_flags 0w) (place 0x100100 [0xD9w; ^opcode] ^stack) = Fault Unsupported``)))
in
  val () = app check [("fprem", ``0xF8w:word8``, ``F``), ("fprem1", ``0xF5w:word8``, ``T``)];
end;

val () = ignore (save_thm ("fsin_profile_only_supplies_exception_bits", EQT_ELIM (cv_eval
  ``case step_cv
      (CpuX87 <| trans := [((X87Sin, 0x037Fw, 0x3FFF8000000000000000w, 0w),
                            (0x3FFED76AA47848677021w, 0w, 0xB8E0w, F))];
                 partial := []; invalid_bcd := []; save_pointers := []; save_selectors := [];
                 save_mxcsr_mask := NONE |>)
      (word_flags 0w) (place 0x100100 [0xD9w; 0xFEw] ^compare_c1_start) of
      Next t => x87_status_word t.x87 = 0x0020w ∧ t.rip = 0x100102w
    | _ => F``)));

local
  val zero_pointers = ``<| ip := 0w; dp := 0w; opcode := 0w |>``
  val u = ``word_flags 0w``
  val input_regs = ``REPLICATE 7 0w ++ [0x200000w] ++ REPLICATE 8 (0w:word64)``
  fun replay name cpu code data stop predicate =
    ignore (save_thm (name, EQT_ELIM (cv_eval
      ``case run_to ^cpu ^stop 8 ^u
                 (test_state ^code (0x100100w, ^input_regs, REPLICATE 16 0w, 0w,
                                   ^data, 0w, perm T T F, perm T T F)) of
          (NONE, t) => t.rip = ^stop ∧ ^predicate t.mem
        | _ => F``)))
in
  (* FLDZ, FADDS [RDI], FNSTENV [RDI+8],
     FADDS [RDI+4], FNSTENV [RDI+36]. *)
  val () =
    let
      val first_context = ``<| last_instruction := SOME (0x100102w, 0x007w);
                              last_operand := SOME 0x200000w; restored_selectors := (0w, 0w) |>``
      val second_context = ``<| last_instruction := SOME (0x100107w, 0x047w);
                               last_operand := SOME 0x200004w; restored_selectors := (0w, 0w) |>``
      val observed_first = ``<| ip := 0x100102w; dp := 0x200000w; opcode := 0x007w |>``
      val observed_second = ``<| ip := 0x100107w; dp := 0x200004w; opcode := 0x047w |>``
      val key1 = ``(X87Env32, F, ^zero_pointers, ^first_context)``
      val key2 = ``(X87Env32, F, ^zero_pointers, ^second_context)``
      val cpu = ``CpuX87 <| trans := []; partial := []; invalid_bcd := [];
                           save_pointers := [(^key1, ^observed_first); (^key2, ^observed_second)];
                           save_selectors := [(^key1, (0w, 0w)); (^key2, (0w, 0w))];
                           save_mxcsr_mask := NONE |>``
      val code = ``[0xD9w; 0xEEw; 0xD8w; 0x07w; 0xD9w; 0x77w; 0x08w;
                   0xD8w; 0x47w; 0x04w; 0xD9w; 0x77w; 0x24w]:word8 list``
      val data = ``le_bytes 4 0x3F800000w ++ le_bytes 4 0x3F800000w``
      val saved_pointers =
        ``λmem. read_mem 0x200014 12 mem =
                  le_bytes 4 0x100102w ++ [0w; 0w; 7w; 0w] ++ le_bytes 4 0x200000w ∧
               read_mem 0x200030 12 mem =
                  le_bytes 4 0x100107w ++ [0w; 0w; 0x47w; 0w] ++ le_bytes 4 0x200004w``
    in
      replay "two_x87_saves_use_distinct_instruction_and_operand_addresses"
        cpu code data ``0x10010Dw:word64`` saved_pointers
    end

  (* FXRSTOR [RDI], FNSTENV [RDI+1024], FXRSTOR [RDI+512], FNSTENV [RDI+1056]. *)
  val () =
    let
      fun key cs ds =
        ``(X87Env32, F, ^zero_pointers,
           <| last_instruction := NONE; last_operand := NONE; restored_selectors := (^cs, ^ds) |>)``
      fun image cs ds =
        ``le_bytes 8 0x037Fw ++ le_bytes 4 0w ++ le_bytes 4 ^cs ++
          le_bytes 4 0w ++ le_bytes 4 ^ds ++ le_bytes 4 0x1F80w ++ REPLICATE 484 0w``
      val key1 = key ``0x23w:word16`` ``0x2Bw:word16``
      val key2 = key ``0x33w:word16`` ``0x3Bw:word16``
      val cpu = ``CpuX87 <| trans := []; partial := []; invalid_bcd := [];
                           save_pointers := [(^key1, ^zero_pointers); (^key2, ^zero_pointers)];
                           save_selectors := [(^key1, (0x23w, 0x2Bw)); (^key2, (0x33w, 0x3Bw))];
                           save_mxcsr_mask := NONE |>``
      val code = ``[0x0Fw; 0xAEw; 0x0Fw; 0xD9w; 0xB7w; 0w; 4w; 0w; 0w;
                   0x0Fw; 0xAEw; 0x8Fw; 0w; 2w; 0w; 0w;
                   0xD9w; 0xB7w; 0x20w; 4w; 0w; 0w]:word8 list``
      val first = image ``0x23w:word64`` ``0x2Bw:word64``
      val second = image ``0x33w:word64`` ``0x3Bw:word64``
      val saved_selectors =
        ``λmem. read_mem 0x200410 2 mem = [0x23w; 0w] ∧
               read_mem 0x200418 2 mem = [0x2Bw; 0w] ∧
               read_mem 0x200430 2 mem = [0x33w; 0w] ∧
               read_mem 0x200438 2 mem = [0x3Bw; 0w]``
    in
      replay "two_x87_restores_preserve_distinct_selectors" cpu code
        ``^first ++ ^second`` ``0x100116w:word64`` saved_selectors
    end
end

val () = check_fault "fptan_unmasked_invalid_faults"
  ``place 0x100100 [0xD9w; 0xF2w]
    ^(x87_test_start ``0x037Ew:word16`` ``0x7FFF8000000000000000w:word80`` x87_two x87_clear_status)``
  ``Unsupported``;
