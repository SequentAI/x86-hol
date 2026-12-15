# Stateless SIMD hardware observations

These files are byte-for-byte copies of `stateless.txt` artifacts from the
hardware probe.

- [EPYC 7763, artifact 16922852133](https://github.com/SequentAI/x86-hol/actions/runs/49632048018/job/152855519961)
- [EPYC 9V45, artifact 16923199295](https://github.com/SequentAI/x86-hol/actions/runs/49632048018/job/152859936390)
- [Xeon 6973P-C, artifact 16924222710](https://github.com/SequentAI/x86-hol/actions/runs/49632048018/job/152860527883)

To capture another runner, run `python3 tests/generate_exec.py --stateless
--record-native DIR` on x86-64 Linux. Run `python3 tests/generate_exec.py
--stateless --recorded --check` to validate the committed captures and
generated replay files. Preserve the padding in the recorded CPUID brand
string because the binding includes the exact CPU header.
