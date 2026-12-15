Theory x86CaseTypes
Ancestors x86IsaCv

(* entry, RAX..R15, XMM0..XMM15, flags, data window at DATA_BASE, return
   address at STACK_TOP, data page permissions, stack page permissions *)
Type exec_input = ``:word64 # word64 list # word128 list # word64 # word8 list #
                     word64 # perm # perm``

(* The int3 reached, with RAX..R15, XMM0..XMM15 and the flags there (CF PF
   AF ZF SF DF OF bits, those outside the mask cleared), and the mask of flags
   compared: all but the undefined ones. Or the fault raised. *)
Datatype:
  outcome = Reached word64 (word64 list) (word128 list) word64 word64
          | Faulted fault_kind
End

(* Bytes at ENTRY in a code page of int3s, inputs, observed outcome, and the
   bytes observed where the case stopped in the data window and at the top
   of the stack page. *)
Type exec_case = ``:word8 list # exec_input # outcome # word8 list # word8 list``

Type fp_case = ``:word32 # word32 # exec_case``
Type avx_state = ``:word128 list # word64 # word64``
Type avx_case = ``:avx_state # avx_state option # exec_case``
Type avx_fp_case = ``:word32 # word32 # avx_case``

(* Physical registers, FCW, FSW including TOP, and the abridged tag word. *)
Type x87_snapshot = ``:word80 list # word16 # word16 # word8``
Type x87_case = ``:x87_snapshot # x87_snapshot # word16 # word64 # word32 # exec_case``
Type mmx_case = ``:word32 # x87_case``

Type x87_slice5_case = ``:finite_cpu # word32 # x87_case``
