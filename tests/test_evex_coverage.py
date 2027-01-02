"""Regression tests for the same scoring path used by the EVEX CI gate."""

from dataclasses import replace
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "tools"))

import evex_coverage as evex
from x86_coverage import Reading, hol_classes


class EvexCoverageTest(unittest.TestCase):
    def setUp(self) -> None:
        self.positive = evex._Case(bytes.fromhex("62f174595840ff"), "positive", "broadcast")
        self.form = "VADDPS_ZMMf32_MASKmskw_ZMMf32_MEMf32_AVX512"
        xed = evex._xed_record(f"7 {self.form} VADDPS 512 0 1 0 16 0 0 "
                              "r,ZMM0,32 r,ZMM1,32 m,INVALID,RAX,INVALID,0,-4,8,64,32,32")
        assert xed is not None
        self.xed = xed
        self.llvm = evex._llvm_record(7, "vaddps\tzmm0 {k1}, zmm1, dword ptr [rax - 4]{1to16}")
        self.rejected = Reading(None, "NONE")
        self.hol = Reading(7, "EVEX VADDPS 512 1 0 16 0 0 "
                           "r,ZMM0,32 r,ZMM1,32 m,INVALID,RAX,INVALID,0,-4,8,64,32,32")

    def score(self, observation: evex._Observation, *, enable: bool = False,
              extra_form: str = "") -> evex.EvexReport:
        forms = {self.form: "vaddps"}
        if extra_form:
            forms[extra_form] = "vaddps"
        return evex._score([observation], forms, frozenset(forms.values()) if enable else frozenset(),
                           [], set(), {})

    def test_disabled_and_enabled_families(self) -> None:
        observation = evex._Observation(self.positive, self.xed, self.llvm, self.rejected)
        disabled = self.score(observation)
        disabled.require_pass()
        self.assertEqual(disabled.forms[self.form], "unimplemented")
        with self.assertRaisesRegex(SystemExit, "missing decode in enabled family"):
            self.score(observation, enable=True).require_pass()

        enabled = replace(observation, hol=self.hol)
        self.score(enabled, enable=True).require_pass()
        with self.assertRaisesRegex(SystemExit, "unreached form in enabled family"):
            self.score(enabled, enable=True, extra_form="OTHER_VADDPS").require_pass()

    def test_negative_rejected_even_when_family_disabled(self) -> None:
        rule = evex._Case(bytes.fromhex("62f174c858c2"), "reserved", "zeroing without a mask")
        observation = evex._Observation(rule, None, None, self.hol)
        with self.assertRaisesRegex(SystemExit, "HOL accepted reserved encoding"):
            self.score(observation).require_pass()

    def test_apx_same_iform_is_excluded_before_scoring(self) -> None:
        rule = evex._Case(bytes.fromhex("62f974495840ff"), "apx", "extended base")
        # The prefix marks it out of tier even if a reference stops reporting APX.
        xed = replace(self.xed, apx=False)
        observation = evex._Observation(rule, xed, self.llvm, self.rejected)
        report = self.score(observation)
        report.require_pass()
        self.assertEqual(report.forms[self.form], "unreached")
        with self.assertRaisesRegex(SystemExit, "HOL accepted apx encoding"):
            self.score(replace(observation, hol=self.hol)).require_pass()

    def test_unexplained_scaled_displacement_difference_fails(self) -> None:
        unscaled = evex._llvm_record(7, "vaddps\tzmm0 {k1}, zmm1, dword ptr [rax - 1]{1to16}")
        observation = evex._Observation(self.positive, self.xed, unscaled, self.rejected)
        with self.assertRaisesRegex(SystemExit, "unexplained XED/LLVM split"):
            self.score(observation).require_pass()

    def test_enabled_hol_must_match_element_width(self) -> None:
        wrong_width = Reading(7, self.hol.text.replace("ZMM0,32", "ZMM0,64"))
        observation = evex._Observation(self.positive, self.xed, self.llvm, wrong_width)
        with self.assertRaisesRegex(SystemExit, "HOL operands.*differ from reference"):
            self.score(observation, enable=True).require_pass()

    def test_sib_scale_one_keeps_base_and_index(self) -> None:
        xed = evex._xed_record(f"8 {self.form} VADDPS 512 0 1 0 0 0 0 "
                              "r,ZMM0,32 r,ZMM1,32 m,INVALID,RBX,RDX,1,-64,8,64,512,32")
        assert xed is not None
        llvm = evex._llvm_record(8, "vaddps\tzmm0 {k1}, zmm1, zmmword ptr [rbx + rdx - 0x40]")
        self.assertEqual(llvm, xed.instruction)

    def test_original_vex_sweep_distinguishes_mask_operation_widths(self) -> None:
        self.assertEqual(hol_classes("EVEX kaddb 0 0 0 0 0 0 r,k4,1 r,k0,1 r,k4,1"), {"KADDB"})
        self.assertEqual(hol_classes("EVEX kaddw 0 0 0 0 0 0 r,k4,1 r,k0,1 r,k4,1"), {"KADDW"})

    def test_vex_opmask_prefix_lengths_are_separate_partitions(self) -> None:
        short = bytes.fromhex("c5ec41c3")
        long = bytes.fromhex("c4e16c41c3")
        self.assertIn(bytes.fromhex("c5f4"), set(evex._prefixes()))
        self.assertEqual(evex._vex_fields(short), evex._vex_fields(long))
        self.assertNotEqual(evex._partition(short), evex._partition(long))

    def test_prefixed_kmovw_keeps_sib_scale_partition(self) -> None:
        for scale, word in ((1, "c5f8900413"), (2, "c5f8900453")):
            with self.subTest(scale=scale):
                partition = evex._partition(bytes.fromhex("6467" + word))
                self.assertEqual(partition, evex._partition(bytes.fromhex(word)))
                self.assertEqual(partition.sib_scale, scale)

    def test_enabled_hol_must_match_sae_independently_of_rounding(self) -> None:
        word = evex._Case(bytes.fromhex("62f1747958c2"), "positive", "embedded rounding")
        form = "VADDPS_ZMMf32_MASKmskw_ZMMf32_ZMMf32_AVX512"
        xed = evex._xed_record(f"6 {form} VADDPS 512 0 1 0 0 4 1 r,ZMM0,32 r,ZMM1,32 r,ZMM2,32")
        llvm = evex._llvm_record(6, "vaddps\tzmm0 {k1}, zmm1, zmm2, {rz-sae}")
        hol = Reading(6, "EVEX VADDPS 512 1 0 0 4 0 r,ZMM0,32 r,ZMM1,32 r,ZMM2,32")
        observation = evex._Observation(word, xed, llvm, hol)
        report = evex._score([observation], {form: "vaddps"}, frozenset({"vaddps"}), [], set(), {})
        with self.assertRaisesRegex(SystemExit, "HOL operands.*differ from reference"):
            report.require_pass()
