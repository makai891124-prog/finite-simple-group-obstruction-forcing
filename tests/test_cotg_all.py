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
        """Zero sorry, zero admit, zero custom axiom, zero native_decide across all 12 .lean files."""
        lean_files = sorted(LEAN_DIR.glob("*.lean"))
        self.assertEqual(len(lean_files), 12)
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
            "fig5_stage1_rank2_ennola_and_designs.png",
            "fig6_stage2_dw_typeIII_and_fusion.png",
            "fig7_stage3_lorentz_inversion_and_magic.png",
            "fig8_stage4_tits_building_and_brown_quillen.png",
        ]:
            p = FIG_DIR / fname
            self.assertTrue(p.exists() and p.stat().st_size > 10_000, f"Missing/empty figure {fname}")
        for mname, min_sz in [("cotg_v3_monograph.tex", 10_000), ("cotg_v3_monograph.pdf", 100_000)]:
            mp = ROOT / "paper" / mname
            self.assertTrue(mp.exists() and mp.stat().st_size > min_sz, f"Missing/empty monograph {mname}")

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
        self.assertEqual(d["norm_c2xc2_cardinality_is_5_M3"], 5)
        self.assertEqual(d["norm_c2xc3_cardinality_is_4_B2"], 4)
        self.assertEqual(d["sl25x2_full_normal_lattice_count"], 10)
        self.assertEqual(d["sl25x2_full_normal_subgroup_orders"], [1, 2, 2, 2, 4, 120, 120, 240, 240, 14400])
        self.assertEqual(d["sl25x2_full_schoenberg_inertia_pos_neg_zero"], [5, 1, 4])
        self.assertLess(d["sl25x2_full_R2xRxT3_isometry_max_err"], 1e-12)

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

    def test_lean4_161_literal_zero_axiom_declarations_and_receipt(self):
        """Verify archived Lean 4.36.0 receipt covers all 161 audited declarations with LITERAL zero axioms ([])."""
        receipt = (ROOT / "results" / "lean4_build_and_axioms.txt").read_text(encoding="utf-8")
        self.assertIn("exit_code: 0", receipt)
        self.assertNotIn("depends on axioms:", receipt)
        decl_lines = [ln for ln in receipt.splitlines() if ln.startswith("'COTG.")]
        self.assertEqual(len(decl_lines), 161)
        for ln in decl_lines:
            self.assertTrue(
                ln.endswith("does not depend on any axioms"),
                f"Non-zero axiom dependency detected in: {ln}",
            )
        # Verify exact suite-wide public theorem/def/abbrev declaration count (356 + 319 + 13 = 688)
        top_pat = re.compile(r"^(theorem|def|abbrev)\s+([A-Za-z0-9_.']+)", re.M)
        counts = {"theorem": 0, "def": 0, "abbrev": 0}
        for fp in sorted((ROOT / "lean").glob("*.lean")):
            if fp.name == "AuditAll.lean":
                continue
            txt = fp.read_text(encoding="utf-8")
            txt = re.sub(r"/-.*?-/", "", txt, flags=re.S)
            txt = re.sub(r"--.*$", "", txt, flags=re.M)
            for m in top_pat.finditer(txt):
                counts[m.group(1)] += 1
        self.assertEqual(counts, {"theorem": 356, "def": 319, "abbrev": 13})
        self.assertEqual(sum(counts.values()), 688)

    def test_stem_extension_and_non_stem_counterexample(self):
        """Verify explicit stem-extension checks Z <= [H, H] and the C_4 o D_8 non-stem counterexample."""
        from verify_group_obstruction_metrics import verify_non_stem_c4_d8_counterexample

        data = json.loads(RESULTS_JSON.read_text(encoding="utf-8"))
        for gname, g in data["groups"].items():
            self.assertTrue(g.get("is_stem_extension"), f"Expected stem extension for {gname}")
        ns = data["non_stem_extension_counterexample"]
        ns_live = verify_non_stem_c4_d8_counterexample()
        self.assertEqual(ns, ns_live)
        self.assertEqual(ns["cover_order"], 16)
        self.assertEqual(ns["center_order"], 4)
        self.assertEqual(ns["commutator_order"], 2)
        self.assertFalse(ns["is_stem_extension"])
        self.assertEqual(ns["faithful_central_char_order"], 4)
        self.assertEqual(ns["induced_cohomology_order_m"], 2)
        self.assertEqual(ns["irrep_degree_d"], 2)
        self.assertFalse(ns["central_char_order_divides_d"])
        self.assertTrue(ns["cohomology_order_m_divides_d"])

    def test_v4_post_audit_extensions_and_sha256(self):
        """Verify deterministic SHA-256 receipt and mathematical invariants of cotg_v4_audit_extensions.json."""
        import hashlib

        v4_path = ROOT / "results" / "cotg_v4_audit_extensions.json"
        self.assertTrue(v4_path.exists())
        d = json.loads(v4_path.read_text(encoding="utf-8"))
        saved_sha = d["receipt_sha256"]
        payload = {k: v for k, v in d.items() if k != "receipt_sha256"}
        recomputed = hashlib.sha256(
            json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
        ).hexdigest()
        self.assertEqual(saved_sha, recomputed)

        self.assertEqual(d["section1_rank2_ennola_polynomial"]["degree"], 11)
        sl34 = d["section2_integer_class_algebra_and_mobius"]["f4_exact_integer_handle_operators"]["SL(3,4)"]
        self.assertEqual(sl34["group_order"], 60480)
        self.assertEqual(sl34["dS4"], 28694400)
        mob6 = d["section2_integer_class_algebra_and_mobius"]["universal_6A6_cyclic_center_mobius"]
        self.assertEqual(mob6["6"]["sector_S4"], 44064)
        q8c2 = d["section2_integer_class_algebra_and_mobius"]["non_cyclic_Q8xC2_control"]
        self.assertEqual(q8c2["group_order"], 16)
        self.assertTrue(q8c2["inequivalent_same_order_sectors"])

        sieve_map = {r["sector"]: r["count_with_div_N"] for r in d["section3_sieve_and_single_crossing"]["sieve_witness_audit"]}
        self.assertEqual(sieve_map["2.PSL(2,11)"], 1)
        self.assertEqual(sieve_map["2.PSL(2,13)"], 1)
        self.assertEqual(sieve_map["2.A_6 (ambiguous)"], 2)
        self.assertEqual(sieve_map["3.A_6 (ambiguous)"], 3)

        inert = d["section4_subspace_mobius_and_mod4_inertia"]["f2_subspace_mod4_inertia_table_n_1_to_8"]
        self.assertEqual([r["n_pos_minus_n_neg"] for r in inert], [1, 2, 1, -6, 1, 218, 1, -27558])
        for r in inert:
            self.assertEqual(r["neg_strictly_exceeds_pos"], r["n"] % 4 == 0)

        a7m = d["section5_a7_magic_strengthened_hierarchy"]
        self.assertEqual(a7m["canonical_crt_basis"]["rank_rho_E"], 64)
        self.assertEqual(a7m["canonical_crt_basis"]["lambda_max_fraction"], "73/2520")
        self.assertEqual(a7m["universal_crt_weyl_pauli_bounds"]["extremal_coset_bijection_min_rank"], 10)
        self.assertEqual(a7m["encoding_scope_contrasts"]["zero_padded_46_qubit_comp_fidelity_cap"], "256/315")
        self.assertEqual(a7m["encoding_scope_contrasts"]["zero_padded_46_qubit_min_fidelity_gap"], "59/315")

        des = d["section6_exact_number_field_t_designs"]
        self.assertTrue(des["zero_float_arithmetic"])
        self.assertEqual(des["2A5_12rays_CP1"]["exact_t_design"], 5)
        self.assertEqual(des["3A6_45rays_CP2"]["exact_t_design"], 3)
        self.assertEqual(des["3A6_36rays_CP2"]["exact_t_design"], 3)

        snf = d["section8_sl3_2_snf_and_whitehead_collapse"]
        self.assertTrue(snf["d1_torsion_free"])
        self.assertTrue(snf["d2_torsion_free"])
        self.assertEqual((snf["d1_snf_rank"], snf["d2_snf_rank"]), (76, 147))
        self.assertEqual(snf["whitehead_elementary_collapses_count"], 189)

    def test_errata_regression_guards(self):
        """Ensure historical degree-10 Ennola typo and B_2 = Norm(C_2 x C_2) typo never recur anywhere in repo."""
        forbidden_substrings = [
            "- 33q^2 - 18q - 13",
            "− 33q² − 18q − 13",
            "B_2 = Norm(C_2 x C_2)",
            "B_2 = \\mathrm{Norm}(C_2\\times C_2)",
            "B_2 = \\mathrm{Norm}(C_2 \\times C_2)",
            "B₂ = Norm(C₂ × C₂)",
        ]
        for ext in ("*.md", "*.tex", "*.py", "*.lean"):
            for fp in ROOT.rglob(ext):
                if ".lake" in fp.parts or ".git" in fp.parts or fp.name == "test_cotg_all.py":
                    continue
                txt = fp.read_text(encoding="utf-8", errors="ignore")
                for bad in forbidden_substrings:
                    self.assertNotIn(bad, txt, f"Historical erratum '{bad}' recurred in {fp.relative_to(ROOT)}")

    def test_v3_live_recomputation_and_receipt_sha256(self):
        """Live execution of ALL 4 v3.0 stages and exact bit-for-bit verification of receipt_sha256."""
        import hashlib
        from verify_cotg_v3_stages import compute_all_stages

        live = compute_all_stages()
        v3_path = ROOT / "results" / "cotg_v3_stages_summary.json"
        self.assertTrue(v3_path.exists())
        cached = json.loads(v3_path.read_text(encoding="utf-8"))

        # Recompute canonical digest of cached JSON independently (must match both cached and live!)
        canon_keys = (
            "version",
            "stage1_higher_rank_and_designs",
            "stage2_dijkgraaf_witten_and_fusion",
            "stage3_highdim_cat0_and_magic",
            "stage4_tits_buildings_and_brown_quillen",
        )
        canon_cached = {k: cached[k] for k in canon_keys}
        recomputed_sha = hashlib.sha256(
            json.dumps(canon_cached, sort_keys=True, separators=(",", ":")).encode("utf-8")
        ).hexdigest()
        self.assertEqual(cached["receipt_sha256"], recomputed_sha)
        self.assertEqual(live["receipt_sha256"], cached["receipt_sha256"])

        # Stage I assertions (live result!)
        s1 = live["stage1_higher_rank_and_designs"]
        self.assertEqual(s1["su3_2_first_principles"]["PSU3_2_untwisted"]["degrees"], [1, 1, 1, 1, 2, 8])
        self.assertEqual(s1["su3_2_first_principles"]["PSU3_2_twisted_m3"], [3, 3, 3, 3, 6])
        self.assertEqual((s1["su3_2_first_principles"]["dS3"], s1["su3_2_first_principles"]["dS4"]), (-200, -2496))
        for row in s1["psl3_ennola_sweep"]:
            self.assertGreater(row["dS3"], 0)
            self.assertGreater(row["dS4"], 0)
        for row in s1["psu3_ennola_sweep"]:
            self.assertLess(row["dS3"], 0)
            self.assertLess(row["dS4"], 0)
        for row in s1["lsz_chisel_tightening"]:
            self.assertLessEqual(row["U4_sector_min"], row["U4_LSZ_m"])
            self.assertLessEqual(row["U4_LSZ_m"], row["U4_LSZ_classical"])
            self.assertLess(row["U4_LSZ_classical"], row["U4_m"])
            self.assertGreaterEqual(row["S4_actual"], row["L2"])
            self.assertLessEqual(row["S4_actual"], row["U4_sector_min"])
        self.assertEqual(s1["projective_t_designs"]["2A5_icosahedral_12rays_C2"]["certified_exact_t"], 5)
        self.assertEqual(s1["projective_t_designs"]["3A6_valentiner_45rays_C3"]["certified_exact_t"], 3)
        self.assertEqual(s1["projective_t_designs"]["3A6_valentiner_36rays_C3"]["certified_exact_t"], 3)

        # Stage II assertions (live DW + non-integral fusion comparison!)
        s2 = live["stage2_dijkgraaf_witten_and_fusion"]
        dw = s2["dw_typeIII_Z2_3"]
        self.assertEqual(dw["pentagon_quads_verified"], 4096)
        self.assertEqual((dw["total_anyons"], dw["abelian_1d_count"], dw["nonabelian_2d_count"]), (22, 8, 14))
        self.assertEqual((dw["sum_d_sq"], dw["sum_d_4"]), (64, 232))
        fus = s2["non_integral_fusion_comparison"]
        self.assertFalse(fus["Fibonacci_tau"]["integral"])
        self.assertFalse(fus["Ising_sigma"]["integral"])
        self.assertAlmostEqual(fus["Fibonacci_tau"]["dim"] ** 2, fus["Fibonacci_tau"]["dim"] + 1.0, places=9)
        self.assertAlmostEqual(fus["Ising_sigma"]["dim"] ** 2, 2.0, places=9)

        # Stage III assertions (live exhaustive 20.15M BN, Lorentz inversion, non-tautological quotient & STAB_5!)
        s3 = live["stage3_highdim_cat0_and_magic"]
        sigs = {r["n"]: r["lorentz_signature_pos_neg_zero"] for r in s3["L_F2_n_lorentz_inversion_series"]}
        self.assertEqual(sigs, {1: [1, 0, 1], 2: [3, 1, 1], 3: [8, 7, 1], 4: [30, 36, 1]})
        f2_4 = [r for r in s3["L_F2_n_lorentz_inversion_series"] if r["n"] == 4][0]
        self.assertEqual(f2_4["bn_quads_exhaustively_verified"], 67 ** 4)
        for r in s3["Mk_L_Fp2_series"]:
            k = r["Mk_atoms"]
            self.assertAlmostEqual(r["lambda_min"], -(k - 2) / (k + 2), places=7)
            self.assertTrue(r["open_book_RxTk_isometry_certified"])
        sm = s3["stabilizer_vs_a7_magic"]
        self.assertEqual(sm["random_5qubit_stabilizer_trials"], 100)
        self.assertGreaterEqual(sm["min_stabilizer_ingleton"], 0)
        self.assertEqual(sm["max_independent_quotient_identity_err"], 0)
        self.assertGreater(sm["trace_distance_to_pure_and_code_stabilizers_ge"], 4.6e-4)
        self.assertGreater(sm["trace_distance_to_5party_convex_STAB5_ge"], 2.1e-7)
        self.assertEqual(sm["rho1234_marginal_distance_to_4party_STAB4"], 0.0)

        # Stage IV assertions (live exact F_p homology, Heawood computed Betti, S_2(A_5), Bruhat-Tits!)
        s4 = live["stage4_tits_buildings_and_brown_quillen"]
        psl = s4["S2_PSL2_7_first_principles"]
        self.assertEqual(psl["f_vector"], [77, 231, 147])
        self.assertEqual(psl["betti_numbers"], [1, 8, 0])
        self.assertEqual(psl["chi"], -7)
        self.assertEqual(psl["brown_congruence_mod_8"], 1)
        for p_key, ranks in psl["exact_fp_ranks"].items():
            self.assertEqual(ranks, [76, 147], f"Torsion/rank mismatch at p={p_key}")
        hw = s4["heawood_tits_building_Delta_SL3_2"]
        self.assertEqual(hw["girth"], 6)
        self.assertEqual(hw["betti_numbers_computed"], [1, 8, 0])
        self.assertTrue(hw["quillen_homotopy_betti_match"])
        self.assertTrue(hw["is_strictly_ramanujan"])
        self.assertEqual(s4["brown_quillen_A5"]["S_2(A_5)"]["chi"], 5)
        for tr in s4["affine_bruhat_tits_trees"]:
            self.assertEqual(tr["max_unsnowflaked_berg_nikolaev_viol"], 0)
            self.assertEqual(tr["quads_exhaustively_verified"], tr["vertices"] ** 4)

    def test_secret_and_user_path_hygiene(self):
        """Confirm zero leaked tokens/keys or local user-home/drive paths across all tracked text files."""
        secret_pats = [r"ghp_[A-Za-z0-9]{20,}", r"github_pat_[A-Za-z0-9_]{20,}", r"sk-[A-Za-z0-9]{20,}"]
        user_pat = re.compile(
            r"(?<![A-Za-z0-9_])[A-Za-z]:[/\\][A-Za-z0-9._-]+|/Users/[A-Za-z0-9._-]+|/home/[A-Za-z0-9._-]+"
        )
        for ext in ("*.py", "*.lean", "*.md", "*.json", "*.toml", "*.tex", "*.txt"):
            for fp in ROOT.rglob(ext):
                if ".lake" in fp.parts or ".git" in fp.parts:
                    continue
                txt = fp.read_text(encoding="utf-8", errors="ignore")
                for sp in secret_pats:
                    self.assertIsNone(re.search(sp, txt), f"Secret match in {fp}")
                self.assertIsNone(user_pat.search(txt), f"User/local path leak in {fp}")
        pyc_files = [fp for fp in ROOT.rglob("*.pyc") if ".lake" not in fp.parts and ".git" not in fp.parts]
        self.assertEqual(pyc_files, [], f"Found stray .pyc bytecode files embedding local paths: {pyc_files}")


if __name__ == "__main__":
    unittest.main()
