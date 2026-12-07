structure x86CaseReplayLib :> sig
  val check : (string -> Thm.thm) -> string -> int -> int -> Term.term -> unit
end =
struct
  open HolKernel boolSyntax boolLib cv_transLib

  fun check case_def stem first count agrees =
    let
      fun replay offset =
        let
          val name = stem ^ "_" ^ Int.toString (first + offset)
          val def = case_def (name ^ "_def")
          val result = cv_eval (mk_comb (agrees, rhs (concl def)))
        in
          if aconv (rhs (concl result)) T then
            (save_thm (name ^ "_agrees",
               EQT_ELIM (PURE_REWRITE_RULE [GSYM def] result)); NONE)
          else SOME name
        end
    in
      case List.mapPartial replay (List.tabulate (count, I)) of
        [] => ()
      | names => raise Fail ("the model disagrees with " ^ String.concatWith ", " names)
    end
end
