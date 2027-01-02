Theory x86EvexCaseTypes
Ancestors x86CaseTypes

Type evex_snapshot = ``:512 word list # word64 list # word64 # word64 # word32 # x87_snapshot``
Type evex_case = ``:evex_snapshot # evex_snapshot # fault_kind option # bool # exec_case``
