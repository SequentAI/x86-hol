(* Checks the decoder against llvm-objdump (x86DecodeCases): on every
   vector it returns the instruction and length llvm-objdump reads, and it
   rejects every encoding outside the modelled slice. *)
Theory x86DecodeTest
Ancestors x86IsaCv x86DecodeCases
Libs cv_transLib wordsLib

Definition decode_agrees_def:
  (decode_agrees [] ⇔ T) ∧
  (decode_agrees ((bytes, expected)::rest) ⇔
     decode bytes = expected ∧ decode_agrees rest)
End

(* Each vector is decoded by cv_eval and compared by EVAL on its own, so a
   mismatch names its vector. *)
fun agrees entry =
  let
    val (bytes, expected) = pairSyntax.dest_pair entry
    val decoded = cv_eval ``decode ^bytes``
    val comparison = EVAL ``^(rhs (concl decoded)) = ^expected``
  in
    if aconv (rhs (concl comparison)) T then TRANS decoded (EQT_ELIM comparison)
    else raise Fail ("decode " ^ term_to_string bytes ^ " = " ^
                     term_to_string (rhs (concl decoded)) ^ ", expected " ^
                     term_to_string expected)
  end;

val cases_agree =
  let
    val empty = EQT_ELIM (CONJUNCT1 decode_agrees_def)
    val cons = snd (EQ_IMP_RULE (SPEC_ALL (CONJUNCT2 decode_agrees_def)))
    val cases = fst (listSyntax.dest_list (rhs (concl decode_cases_def)))
  in
    List.foldr (fn (entry, rest) => MATCH_MP cons (CONJ (agrees entry) rest)) empty cases
  end;

Theorem decode_cases_agree:
  decode_agrees decode_cases
Proof
  REWRITE_TAC[decode_cases_def] >>
  ACCEPT_TAC cases_agree
QED

Theorem lock_before_vex_rejected:
  decode [0xF0w; 0xC4w; 0xE1w; 0xF8w; 0x77w] = Rejected ∧
  decode [0xF0w; 0xC5w; 0xF8w; 0x77w] = Rejected
Proof
  EVAL_TAC
QED

Theorem pause_rexb_decode:
  decode [0xF3w; 0x41w; 0x90w] = Decoded (PauseRexB S32) 3 ∧
  decode [0xF3w; 0x49w; 0x90w] = Decoded (PauseRexB S64) 3 ∧
  decode [0x66w; 0xF3w; 0x41w; 0x90w] = Decoded (PauseRexB S16) 4 ∧
  decode [0xF3w; 0x66w; 0x41w; 0x90w] = Decoded (PauseRexB S16) 4 ∧
  decode [0xF3w; 0x48w; 0x90w] = Decoded Nop 3 ∧
  decode [0xF2w; 0x41w; 0x90w] = Decoded (Xchg S32 (RmReg 8w) (RmReg 0w)) 3
Proof
  EVAL_TAC
QED
