# AVX-512 full-state hardware observations

The committed files are the `evex-full-state.txt` artifacts from the hardware probe.

- [Intel Xeon Platinum 8573C, artifact 18460134390](https://github.com/SequentAI/x86-hol/actions/runs/53285083105/attempts/2)
- [AMD EPYC 9V74, artifact 18460426990](https://github.com/SequentAI/x86-hol/actions/runs/53285083105/attempts/1)

Record with `python3 tests/evex_native.py --record-native FILE` on x86-64 Linux.
Regenerate the replay theories with `python3 tests/generate_exec.py --evex --recorded`.
Append `--check` to verify the committed theories. Preserve the CPU brand
string's padding. Each record binds the CPU header, case input and observed output.

Successful runs compare the full snapshot and the data and stack pages.
For faults marked as potentially partial, the gates compare the fault kind and the
faulting instruction's address. The full hardware snapshot remains in the recording.
