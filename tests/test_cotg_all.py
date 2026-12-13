#!/usr/bin/env python3
"""
Deterministic Verification, Live First-Principles Re-Checks & Static Hygiene Test Suite
for Finite Simple Group Obstruction Forcing (COTG).
"""

import json
import re
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = ROOT / "lean"
PYTHON_DIR = ROOT / "python"
RESULTS_JSON = ROOT / "results" / "group_obstruction_metrics.json"
FIG_DIR = ROOT / "figures"

sys.path.insert(0, str(PYTHON_DIR))
from verify_group_obstruction_metrics import FiniteGroupTable, build_q8, build_sl2_fp  # noqa: E402


class TestCOTGArtifacts(unittest.TestCase):
    def test_lean_static_hygiene(self):
        """Zero sorry, zero admit, zero custom axiom, zero native_decide across all .lean files."""
        lean_files = sorted(LEAN_DIR.glob("*.lean"))
        self.assertGreaterEqual(len(lean_files), 6)
        forbidden = [
            (r"\bsorry\b", "sorry"),
            (r"\badmit\b", "admit"),
            (r"^\s*axiom\b", "custom axiom"),
            (r"\bnative_decide\b", "native_decide"),
            (r"Lean\.ofReduceBool", "ofReduceBool"),
            (r"\bunsafe\b", "unsafe"),
            (r"\bpartial\b", "partial"),
        ]
        for lf in lean_files:
            text = lf.read_text(encoding="utf-8")
            stripped = re.sub(r"/-.*?-/", "", text, flags=re.S)
            stripped = re.sub(r"--.*", "", stripped)
            for pat, label in forbidden:
                self.assertIsNone(
                    re.search(pat, stripped, flags=re.M),
                    f"Forbidden token '{label}' found in {lf.name}",
                )

    def test_lakefile_zero_external_deps(self):
        """Confirm lakefile.toml has zero external dependencies (Mathlib-free)."""
        lake_toml = (LEAN_DIR / "lakefile.toml").read_text(encoding="utf-8")
        self.assertNotIn("require", lake_toml.lower())
        self.assertNotIn("mathlib", lake_toml.lower())

    def test_live_first_principles_q8_and_sl2_f5(self):
        """Live execution (not cached JSON) of Q_8 -> V_4 and SL(2,5) -> A_5 character spectra."""
        e_q8, m_q8 = build_q8()
        gt_q8 = FiniteGroupTable(e_q8, m_q8, "Q8_live")
        Z_q8 = gt_q8.center()
        self.assertEqual(len(Z_q8), 2)
        sec_q8 = gt_q8.character_table_degrees_by_central_character(Z_q8)
        degs_q8 = sorted([v["degrees"] for v in sec_q8.values()])
        self.assertEqual(degs_q8, [[1, 1, 1, 1], [2]])

        e5, m5 = build_sl2_fp(5)
        gt5 = FiniteGroupTable(e5, m5, "SL25_live")
        Z5 = gt5.center()
        self.assertEqual(gt5.n, 120)
        self.assertEqual(len(Z5), 2)
        sec5 = gt5.character_table_degrees_by_central_character(Z5)
        degs5 = sorted([v["degrees"] for v in sec5.values()])
        self.assertEqual(degs5, [[1, 3, 3, 4, 5], [2, 2, 4, 6]])

    def test_live_a7_ingleton_generators_even_closed_and_ratio(self):
        """Live closure and evenness verification of the 4 A_7 subgroup generator pairs from JSON."""
        data = json.loads(RESULTS_JSON.read_text(encoding="utf-8"))
        gens = data["diversity_and_ingleton"]["a7_simple_group_ingleton_violation"]["generators_in_A7_0_indexed"]

        def pmul(p, q):
            return tuple(p[q[i]] for i in range(7))

        def is_even(p):
            inv = sum(1 for i in range(7) for j in range(i + 1, 7) if p[i] > p[j])
            return inv % 2 == 0

        def close(gs):
            ident = tuple(range(7))
            S = {ident}
            q = [ident]
            while q:
                u = q.pop()
                for g in gs:
                    v = pmul(u, tuple(g))
                    if v not in S:
                        S.add(v)
                        q.append(v)
            return frozenset(S)

        Hs = [close(g) for g in gens]
        self.assertEqual([len(h) for h in Hs], [6, 20, 8, 8])
        for h in Hs:
            for p in h:
                self.assertEqual(sorted(p), list(range(7)))
                self.assertTrue(is_even(p), f"Odd permutation in A_7 subgroup: {p}")
            for u in h:
                for v in h:
                    self.assertIn(pmul(u, v), h)
        H1, H2, H3, H4 = Hs
        H12 = H1 & H2
        num = len(H1) * len(H2) * len(H3 & H4) * len(H12 & H3) * len(H12 & H4)
        den = len(H1 & H3) * len(H2 & H3) * len(H1 & H4) * len(H2 & H4) * len(H12)
        self.assertEqual((num, den), (120, 128))
        self.assertLess(num, den)

    def test_results_json_invariants(self):
        """Audit every computed group sector for Plancherel conservation, divisibility, and pinch inequalities."""
        self.assertTrue(RESULTS_JSON.exists())
        data = json.loads(RESULTS_JSON.read_text(encoding="utf-8"))
        self.assertIn("groups", data)
        expected_groups = [
            "V4_via_Q8",
            "C3xC3_via_Heis3",
            "S4_via_GL2F3",
            "A5_via_SL2F5",
            "PSL2_7_via_SL2F7",
            "PSL2_8_via_SL2F8",
            "A6_universal_6A6",
            "PSL2_11_via_SL2F11",
            "PSL2_13_via_SL2F13",
        ]
        for gname in expected_groups:
            self.assertIn(gname, data["groups"])
            g = data["groups"][gname]
            self.assertTrue(g["cocycle_audit"]["flux_gauge_invariant"])
            for sk, sv in g["sectors"].items():
                degs = sv["degrees"]
                m = sv["cocycle_order_m"]
                G_ord = sv["quotient_order"]
                self.assertEqual(sum(d * d for d in degs), G_ord, f"Plancherel failed: {gname}/{sk}")
                for d in degs:
                    self.assertEqual(d % m, 0, f"Divisibility failed: {gname}/{sk}")
                    if m >= 2:
                        self.assertNotEqual(d, 1, f"1D leakage detected: {gname}/{sk}")
                r = len(degs)
                S4 = sum(d ** 4 for d in degs)
                self.assertGreaterEqual(S4, G_ord * (m ** 2))
                self.assertGreaterEqual(r * S4, G_ord ** 2)
                self.assertGreaterEqual(G_ord ** 2, r * G_ord * (m ** 2))
                U4 = (G_ord - (r - 1) * (m ** 2)) ** 2 + (r - 1) * (m ** 4)
                self.assertLessEqual(S4, U4)

    def test_psl2_quadratic_reciprocity_dichotomy(self):
        """Verify exact quartic formula +/- 3*q*(q +/- 1)^2 across q in {5, 7, 9, 11, 13}."""
        data = json.loads(RESULTS_JSON.read_text(encoding="utf-8"))
        cases = [
            ("A5_via_SL2F5", 5, +1),
            ("PSL2_7_via_SL2F7", 7, -1),
            ("A6_universal_6A6", 9, +1),
            ("PSL2_11_via_SL2F11", 11, -1),
            ("PSL2_13_via_SL2F13", 13, +1),
        ]
        for key, q, sign in cases:
            sectors = data["groups"][key]["sectors"]
            d1 = [v["degrees"] for v in sectors.values() if v["cocycle_order_m"] == 1][0]
            d2 = [v["degrees"] for v in sectors.values() if v["cocycle_order_m"] == 2][0]
            diff4 = sum(d ** 4 for d in d2) - sum(d ** 4 for d in d1)
            expected = sign * 3 * q * ((q + sign) ** 2)
            self.assertEqual(diff4, expected, f"QR quartic mismatch at q={q}")

    def test_nonabelian_diversity_and_a7_ingleton(self):
        """Verify 250,047 Bryant-Tupper strengthened triples and A_7 Ingleton ratio 15/16."""
        data = json.loads(RESULTS_JSON.read_text(encoding="utf-8"))
        di = data["diversity_and_ingleton"]
        self.assertEqual(di["bryant_tupper_strengthened_triples_checked"], 250047)
        self.assertGreaterEqual(di["min_strengthened_margin_bits"], -1e-12)
        ing = di["a7_simple_group_ingleton_violation"]
        self.assertTrue(ing["all_elements_verified_even_in_A7"])
        self.assertEqual(ing["exact_ratio_num"], 120)
        self.assertEqual(ing["exact_ratio_den"], 128)
        self.assertLess(ing["ingleton_bits"], -0.09)

    def test_figures_exist(self):
        for fname in [
            "fig1_bidirectional_pinch.png",
            "fig2_spectral_equalization_and_refutation.png",
            "fig3_6a6_four_gear_chisel.png",
            "fig4_cat0_b2_to_m3_obstruction.png",
        ]:
            p = FIG_DIR / fname
            self.assertTrue(p.exists() and p.stat().st_size > 10_000, f"Missing/empty figure {fname}")

    def test_cat0_m3_phase_transition_artifact(self):
        """Live + cached verification of Euclidean-Flat (B_2) -> Branched CAT(0) Open Book (M_3) phase transition."""
        import math
        import numpy as np

        p = ROOT / "results" / "cat0_m3_phase_transition.json"
        self.assertTrue(p.exists())
        d = json.loads(p.read_text(encoding="utf-8"))
        self.assertEqual(d["a5x2_distinct_normal_subgroup_orders"], [1, 60, 3600])
        self.assertEqual(d["m3_schoenberg_quadratic_form"], 12)
        self.assertGreaterEqual(min(d["gram_eigenvalues_sqrt_B2"]), -1e-9)
        self.assertLess(min(d["gram_eigenvalues_sqrt_M3"]), -0.1)
        self.assertLessEqual(d["berg_nikolaev_sqrt_M3_max_margin_all_625_quads"], 1e-12)
        self.assertLess(d["m3_open_book_RxT3_isometry_max_err"], 1e-12)

        # Live computation of centered Schoenberg Gram matrices, +12 witness, and R x T_3 isometry
        D_B2 = np.array([[0, 1, 1, 2], [1, 0, 2, 1], [1, 2, 0, 1], [2, 1, 1, 0]], dtype=float)
        D_M3 = np.array(
            [
                [0, 1, 1, 1, 2],
                [1, 0, 2, 2, 1],
                [1, 2, 0, 2, 1],
                [1, 2, 2, 0, 1],
                [2, 1, 1, 1, 0],
            ],
            dtype=float,
        )
        J4 = np.eye(4) - np.ones((4, 4)) / 4.0
        J5 = np.eye(5) - np.ones((5, 5)) / 5.0
        eigs_B2 = np.linalg.eigvalsh(-0.5 * J4 @ D_B2 @ J4)
        eigs_M3 = np.linalg.eigvalsh(-0.5 * J5 @ D_M3 @ J5)
        self.assertGreaterEqual(float(np.min(eigs_B2)), -1e-12)
        self.assertAlmostEqual(float(np.min(eigs_M3)), -0.2, places=9)
        c = np.array([-3, 2, 2, 2, -3], dtype=int)
        self.assertEqual(int(c.sum()), 0)
        self.assertEqual(int(c @ D_M3 @ c), 12)
        # Live verification of all 625 4-point Berg-Nikolaev checks on (M_3, sqrt(D_M3))
        for i in range(5):
            for j in range(5):
                for k in range(5):
                    for l in range(5):
                        self.assertLessEqual(
                            D_M3[i, k] + D_M3[j, l] - (D_M3[i, l] + D_M3[j, k] + 2.0 * math.sqrt(D_M3[i, j] * D_M3[k, l])),
                            1e-12,
                        )


if __name__ == "__main__":
    unittest.main()
