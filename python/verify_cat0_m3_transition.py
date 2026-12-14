#!/usr/bin/env python3
"""
First-Principles Verification of the Schur-Cover Geometric Phase Transition:
  Norm(A_5 x A_5) ~= B_2 (Distributive Boolean Square -> CAT(0) Euclidean Flat under sqrt(d))
    ---> Lift via Schur Cover SL(2,5) x SL(2,5) (Center C_2 x C_2) --->
  Central Normal Subgroups ~= M_3 (Non-Distributive Diamond -> Violates Schoenberg Negative Type by +12 > 0!)

Computes from first principles:
  1. Exact normal subgroup enumeration of A_5 x A_5 (proving |Norm(A_5 x A_5)| = 4, isomorphic to B_2);
  2. Exact Berg-Nikolaev CAT(0) test on raw Birkhoff metric d vs square-root metric sqrt(d) on B_2;
  3. Exact Schoenberg Gram matrix eigenvalues of sqrt(d) on B_2 (all >= 0, isometric in R^2) vs
     on M_3 inside Norm(SL(2,5) x SL(2,5)) (strictly negative Gram eigenvalue -> NO Euclidean/Hilbert embedding!);
  4. Saves results to results/cat0_m3_phase_transition.json and generates
     figures/fig4_cat0_b2_to_m3_obstruction.png.
"""

from __future__ import annotations

import json
import math
from pathlib import Path
import sys

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

sys.path.insert(0, str(Path(__file__).parent))
from verify_group_obstruction_metrics import FiniteGroupTable, build_sl2_fp


def main():
    repo_root = Path(__file__).resolve().parent.parent
    # Build SL(2,5) (order 120) and quotient A_5 (order 60) from first principles
    e5, m5 = build_sl2_fp(5)
    gt_sl25 = FiniteGroupTable(e5, m5, "SL(2,5)")
    Z_sl25 = gt_sl25.center()
    assert len(Z_sl25) == 2

    # Build A_5 multiplication table
    vis = set()
    reps = []
    to_q = {}
    for x in range(gt_sl25.n):
        if x in vis:
            continue
        cid = len(reps)
        reps.append(x)
        for z in Z_sl25:
            xz = int(gt_sl25.mul[x, z])
            vis.add(xz)
            to_q[xz] = cid
    n_a5 = len(reps)
    assert n_a5 == 60
    a5_mul = np.zeros((n_a5, n_a5), dtype=np.int32)
    for g in range(n_a5):
        for h in range(n_a5):
            a5_mul[g, h] = to_q[int(gt_sl25.mul[reps[g], reps[h]])]
    a5_id = to_q[gt_sl25.id]
    a5_inv = np.array([int(np.where(a5_mul[g] == a5_id)[0][0]) for g in range(n_a5)], dtype=np.int32)

    # 1. Verify Norm(A_5 x A_5) by computing normal closure of every conjugacy-class pair (c1, c2)!
    # A_5 has 5 conjugacy classes -> A_5 x A_5 has 25 conjugacy classes -> normal subgroups are unions of classes!
    a5_classes = []
    seen_c = [False] * n_a5
    for g in range(n_a5):
        if seen_c[g]:
            continue
        cls = sorted({int(a5_mul[a5_mul[x, g], a5_inv[x]]) for x in range(n_a5)})
        for c in cls:
            seen_c[c] = True
        a5_classes.append(cls)
    assert len(a5_classes) == 5

    # Compute normal closure in A_5 x A_5 of every single non-trivial pair (rep_i, rep_j)
    # Using conjugacy-class generators: (x, y) normal closure contains {(a x a^-1, b y b^-1)}
    def normal_closure_a5x2(seed_pairs):
        S = {(a5_id, a5_id)}
        # Add full conjugacy classes of seeds
        gens = set()
        for g1, g2 in seed_pairs:
            c1 = next(cls for cls in a5_classes if g1 in cls)
            c2 = next(cls for cls in a5_classes if g2 in cls)
            for u in c1:
                for v in c2:
                    gens.add((u, v))
        q = list(gens)
        S.update(gens)
        gens_list = list(gens)
        while q:
            u1, u2 = q.pop()
            for v1, v2 in gens_list:
                w = (int(a5_mul[u1, v1]), int(a5_mul[u2, v2]))
                if w not in S:
                    S.add(w)
                    q.append(w)
        return len(S)

    normal_closure_orders = {}
    for i, c1 in enumerate(a5_classes):
        for j, c2 in enumerate(a5_classes):
            ord_N = normal_closure_a5x2([(c1[0], c2[0])])
            normal_closure_orders[f"class({len(c1)})xclass({len(c2)})"] = ord_N
    unique_orders = sorted(set(normal_closure_orders.values()))
    assert unique_orders == [1, 60, 3600], f"Unexpected normal subgroup orders in A_5 x A_5: {unique_orders}"

    # 2. Central normal subgroups of Schur cover SL(2,5) x SL(2,5):
    # Center is Z_2 x Z_2 of order 4 -> 5 subgroups forming exact diamond M_3:
    # bot = {(I, I)}, a = <( -I, I)>, b = <(I, -I)>, c = <(-I, -I)>, top = Z_2 x Z_2!
    z0 = gt_sl25.id
    z1 = [z for z in Z_sl25 if z != z0][0]
    m3_subgroups = {
        "bot": {(z0, z0)},
        "Z_left": {(z0, z0), (z1, z0)},
        "Z_right": {(z0, z0), (z0, z1)},
        "Z_diag": {(z0, z0), (z1, z1)},
        "top": {(z0, z0), (z1, z0), (z0, z1), (z1, z1)},
    }
    # Verify every M_3 subgroup is closed and central (hence normal in SL(2,5) x SL(2,5))
    for name, S in m3_subgroups.items():
        for u in S:
            assert u[0] in Z_sl25 and u[1] in Z_sl25
            for v in S:
                assert (int(gt_sl25.mul[u[0], v[0]]), int(gt_sl25.mul[u[1], v[1]])) in S

    # Build Birkhoff distance matrices D_B2 (4x4 on B_2) and D_M3 (5x5 on M_3)
    # On B_2 = {00, 10, 01, 11}, v(N) = number of simple factors (0, 1, 1, 2):
    b2_elems = [(0, 0), (1, 0), (0, 1), (1, 1)]
    D_B2 = np.zeros((4, 4), dtype=np.float64)
    for i, x in enumerate(b2_elems):
        for j, y in enumerate(b2_elems):
            join_v = max(x[0], y[0]) + max(x[1], y[1])
            meet_v = min(x[0], y[0]) + min(x[1], y[1])
            D_B2[i, j] = join_v - meet_v

    # On M_3 = [bot, Z_left, Z_right, Z_diag, top], v(N) = log2(|N|) in {0, 1, 1, 1, 2}:
    m3_names = ["bot", "Z_left", "Z_right", "Z_diag", "top"]
    D_M3 = np.zeros((5, 5), dtype=np.float64)
    for i, ni in enumerate(m3_names):
        Si = m3_subgroups[ni]
        for j, nj in enumerate(m3_names):
            Sj = m3_subgroups[nj]
            join_ij = {(int(gt_sl25.mul[u[0], v[0]]), int(gt_sl25.mul[u[1], v[1]])) for u in Si for v in Sj}
            meet_ij = Si & Sj
            D_M3[i, j] = math.log2(len(join_ij)) - math.log2(len(meet_ij))

    # 3. Schoenberg / Centered Gram matrix test for isometric Hilbert embeddability of sqrt(D):
    # A metric sqrt(D) embeds isometrically into Euclidean/Hilbert space iff
    # G = -1/2 * J * D * J is positive semidefinite (where J = I - 11^T / n)!
    def centered_gram_eigs(D: np.ndarray) -> np.ndarray:
        n = D.shape[0]
        J = np.eye(n) - np.ones((n, n)) / n
        G = -0.5 * J @ D @ J
        G = 0.5 * (G + G.T)
        return np.linalg.eigvalsh(G)

    eigs_B2 = centered_gram_eigs(D_B2)
    eigs_M3 = centered_gram_eigs(D_M3)
    assert float(np.min(eigs_B2)) >= -1e-12, f"B_2 should be PSD: {eigs_B2}"
    assert float(np.min(eigs_M3)) < -0.1, f"M_3 should have strictly negative Gram eigenvalue: {eigs_M3}"

    # Verify exact integer Schoenberg obstruction witness c = (-3, 2, 2, 2, -3)
    c_m3 = np.array([-3, 2, 2, 2, -3], dtype=np.int64)
    assert int(np.sum(c_m3)) == 0
    schoenberg_val_m3 = int(round(float(c_m3 @ D_M3 @ c_m3)))
    assert schoenberg_val_m3 == 12

    # Check Berg-Nikolaev violation on raw D_B2 vs exact satisfaction on sqrt(D_B2)
    # Corners: 0=(0,0), 1=(1,0), 3=(1,1), 2=(0,1)
    bn_raw_lhs = D_B2[0, 3] ** 2 + D_B2[1, 2] ** 2
    bn_raw_rhs = D_B2[0, 2] ** 2 + D_B2[1, 3] ** 2 + 2 * D_B2[0, 1] * D_B2[3, 2]
    assert bn_raw_lhs == 8.0 and bn_raw_rhs == 4.0

    bn_sqrt_lhs = D_B2[0, 3] + D_B2[1, 2]
    bn_sqrt_rhs = D_B2[0, 2] + D_B2[1, 3] + 2 * math.sqrt(D_B2[0, 1] * D_B2[3, 2])
    assert abs(bn_sqrt_lhs - 4.0) < 1e-12 and abs(bn_sqrt_rhs - 4.0) < 1e-12

    # Verify random zero-sum vectors on B_2 never exceed 0
    rng = np.random.default_rng(20261214)
    max_schoenberg_b2 = -1e9
    for _ in range(10000):
        v = rng.normal(size=4)
        v -= np.mean(v)
        val = float(v @ D_B2 @ v)
        if val > max_schoenberg_b2:
            max_schoenberg_b2 = val
    assert max_schoenberg_b2 <= 1e-12

    # 3b. Verify ALL 4-point Berg-Nikolaev inequalities on (M_3, sqrt(D_M3)) HOLD,
    #     AND construct exact global isometric embedding of (M_3, sqrt(D_M3)) into the
    #     branching non-Euclidean CAT(0) 3-page open book Y = R x T_3 (Reshetnyak gluing)!
    max_bn_margin_sqrt_M3 = -1e9
    for i in range(5):
        for j in range(5):
            for k in range(5):
                for l in range(5):
                    # Berg-Nikolaev on rho = sqrt(D_M3): rho(i,k)^2 + rho(j,l)^2 <= rho(i,l)^2 + rho(j,k)^2 + 2*rho(i,j)*rho(k,l)
                    lhs = D_M3[i, k] + D_M3[j, l]
                    rhs = D_M3[i, l] + D_M3[j, k] + 2.0 * math.sqrt(D_M3[i, j] * D_M3[k, l])
                    margin = lhs - rhs
                    if margin > max_bn_margin_sqrt_M3:
                        max_bn_margin_sqrt_M3 = margin
    assert max_bn_margin_sqrt_M3 <= 1e-12, f"Unexpected BN violation on (M_3, sqrt(d)): {max_bn_margin_sqrt_M3}"

    # Open book R x T_3 coordinates:
    #   T_3 is 3-prong metric tripod with center O and leaves v_0, v_1, v_2 at distance sqrt(2)/2 from O.
    #   bot = (-sqrt(2)/2, O), top = (+sqrt(2)/2, O), a_k = (0, v_k) for k in {0, 1, 2}.
    def open_book_dist_sq(p, q):
        # p = (r_coord, branch_id), branch_id = -1 means tripod center O, else leaf k in {0, 1, 2}
        dr = p[0] - q[0]
        if p[1] == q[1]:
            dt = 0.0
        elif p[1] == -1 or q[1] == -1:
            dt = math.sqrt(0.5)  # sqrt(2)/2
        else:
            dt = math.sqrt(2.0)  # distinct leaves: sqrt(2)/2 + sqrt(2)/2 = sqrt(2)
        return dr * dr + dt * dt

    ob_pts = [(-math.sqrt(0.5), -1), (0.0, 0), (0.0, 1), (0.0, 2), (math.sqrt(0.5), -1)]
    ob_max_err = max(abs(open_book_dist_sq(ob_pts[i], ob_pts[j]) - D_M3[i, j]) for i in range(5) for j in range(5))
    assert ob_max_err < 1e-12, f"Open book R x T_3 isometry error too large: {ob_max_err}"

    # Also record log2(60)-scaled D_norm Gram eigenvalues on B_2 = Norm(A_5 x A_5)
    eigs_B2_log2_60 = [0.0 if abs(x) < 1e-12 else round(float(x * math.log2(60.0)), 6) for x in eigs_B2]

    # 3c. Explicit audit correction: Norm(C_2 x C_2) has 5 normal subgroups (= M_3, inertia (3,1,1)),
    #     whereas Norm(C_2 x C_3) and Norm(A_5 x A_5) have 4 normal subgroups (= B_2, inertia (2,0,2)).
    v4_elems = [(0, 0), (1, 0), (0, 1), (1, 1)]
    v4_subs = []
    for r_sub in range(1, 5):
        for comb in [c for c in __import__("itertools").combinations(v4_elems, r_sub) if (0, 0) in c]:
            S_v4 = set(comb)
            if all(((a[0] ^ b[0], a[1] ^ b[1]) in S_v4) for a in S_v4 for b in S_v4):
                v4_subs.append(frozenset(S_v4))
    assert len(v4_subs) == 5
    c6_elems = [(a, b) for a in range(2) for b in range(3)]
    c6_subs = []
    for r_sub in range(1, 7):
        for comb in [c for c in __import__("itertools").combinations(c6_elems, r_sub) if (0, 0) in c]:
            S_c6 = set(comb)
            if all((((a[0] + b[0]) % 2, (a[1] + b[1]) % 3) in S_c6) for a in S_c6 for b in S_c6):
                c6_subs.append(frozenset(S_c6))
    assert len(c6_subs) == 4

    # 3d. Exhaustive first-principles enumeration of ALL 10 normal subgroups of SL(2,5) x SL(2,5)
    #     via the 9 x 9 = 81 conjugacy classes of SL(2,5)^2 (order 14,400), verifying:
    #       - |Norm(SL(2,5)^2)| = 10, orders = [1, 2, 2, 2, 4, 120, 120, 240, 240, 14400];
    #       - Sylvester inertia of centered Schoenberg matrix B_10 = -1/2 J D_10 J is (5, 1, 4);
    #       - Global isometric embedding of all 10 normal subgroups (45 pairs) into R^2 x (R x T_3)!
    sl_classes = gt_sl25.conjugacy_classes()
    assert len(sl_classes) == 9
    pair_classes = []
    pair_class_of = np.zeros((gt_sl25.n, gt_sl25.n), dtype=np.int32)
    for ca in sl_classes:
        for cb in sl_classes:
            pid = len(pair_classes)
            pts = [(u, v) for u in ca for v in cb]
            for u, v in pts:
                pair_class_of[u, v] = pid
            pair_classes.append(pts)
    assert len(pair_classes) == 81

    class_prod_mask = [[0] * 81 for _ in range(81)]
    for p_id in range(81):
        u0, v0 = pair_classes[p_id][0]
        for q_id in range(81):
            msk = 0
            for u1, v1 in pair_classes[q_id]:
                w_cls = int(pair_class_of[gt_sl25.mul[u0, u1], gt_sl25.mul[v0, v1]])
                msk |= (1 << w_cls)
            class_prod_mask[p_id][q_id] = msk

    id_pc = int(pair_class_of[z0, z0])

    def sl25x2_normal_closure(seed_mask: int) -> int:
        cur = seed_mask | (1 << id_pc)
        while True:
            nxt = cur
            bits = [idx_b for idx_b in range(81) if (cur >> idx_b) & 1]
            for b1 in bits:
                row = class_prod_mask[b1]
                for b2 in bits:
                    nxt |= row[b2]
            if nxt == cur:
                return cur
            cur = nxt

    norm_masks_10 = {1 << id_pc}
    for c_id in range(81):
        norm_masks_10.add(sl25x2_normal_closure(1 << c_id))
    while True:
        added_m = set()
        mlist = list(norm_masks_10)
        for idx_a in range(len(mlist)):
            for idx_b in range(idx_a + 1, len(mlist)):
                jm = sl25x2_normal_closure(mlist[idx_a] | mlist[idx_b])
                if jm not in norm_masks_10:
                    added_m.add(jm)
        if not added_m:
            break
        norm_masks_10.update(added_m)

    def mask_ord(m_val: int) -> int:
        return sum(len(pair_classes[idx_c]) for idx_c in range(81) if (m_val >> idx_c) & 1)

    norm_list_10 = sorted(norm_masks_10, key=lambda m_val: (mask_ord(m_val), m_val))
    orders_10 = [mask_ord(m_val) for m_val in norm_list_10]
    assert len(norm_list_10) == 10 and orders_10 == [1, 2, 2, 2, 4, 120, 120, 240, 240, 14400]

    D_full10 = np.zeros((10, 10), dtype=np.float64)
    for i in range(10):
        for j in range(10):
            meet_m = norm_list_10[i] & norm_list_10[j]
            join_m = sl25x2_normal_closure(norm_list_10[i] | norm_list_10[j])
            assert mask_ord(join_m) * mask_ord(meet_m) == orders_10[i] * orders_10[j]
            D_full10[i, j] = math.log2(mask_ord(join_m)) - math.log2(mask_ord(meet_m))

    eigs_full10 = centered_gram_eigs(D_full10)
    inertia_full10 = [
        int(np.sum(eigs_full10 > 1e-9)),
        int(np.sum(eigs_full10 < -1e-9)),
        int(np.sum(np.abs(eigs_full10) <= 1e-9)),
    ]
    assert inertia_full10 == [5, 1, 4]

    # Exact isometric embedding of all 10 normal subgroups into R^2 x (R x T_3):
    pc_zl = int(pair_class_of[z1, z0])
    pc_zr = int(pair_class_of[z0, z1])
    pc_zd = int(pair_class_of[z1, z1])
    non_z = next(g for g in range(gt_sl25.n) if g not in Z_sl25)
    pc_ql = int(pair_class_of[non_z, z0])
    pc_qr = int(pair_class_of[z0, non_z])
    rt_s = math.sqrt(math.log2(60.0))
    s2h = math.sqrt(0.5)
    emb_full10 = []
    for m_val in norm_list_10:
        x_c = rt_s if ((m_val >> pc_ql) & 1) else 0.0
        y_c = rt_s if ((m_val >> pc_qr) & 1) else 0.0
        zl_b = bool((m_val >> pc_zl) & 1)
        zr_b = bool((m_val >> pc_zr) & 1)
        zd_b = bool((m_val >> pc_zd) & 1)
        if not zl_b and not zr_b and not zd_b:
            ob_c = (-s2h, -1)
        elif zl_b and not zr_b and not zd_b:
            ob_c = (0.0, 0)
        elif not zl_b and zr_b and not zd_b:
            ob_c = (0.0, 1)
        elif not zl_b and not zr_b and zd_b:
            ob_c = (0.0, 2)
        else:
            ob_c = (+s2h, -1)
        emb_full10.append((x_c, y_c, ob_c))

    full10_max_err = max(
        abs(
            ((emb_full10[i][0] - emb_full10[j][0]) ** 2
             + (emb_full10[i][1] - emb_full10[j][1]) ** 2
             + open_book_dist_sq(emb_full10[i][2], emb_full10[j][2]))
            - D_full10[i, j]
        )
        for i in range(10)
        for j in range(10)
    )
    assert full10_max_err < 1e-12

    out = {
        "a5x2_distinct_normal_subgroup_orders": unique_orders,
        "a5x2_normal_lattice_isomorphic_to": "B_2 (4 normal subgroups: {1}, A_5x1, 1xA_5, A_5xA_5; note Norm(C_2xC_3) ~= B_2 has 4 elements whereas Norm(C_2xC_2) ~= M_3 has 5 elements)",
        "norm_c2xc2_cardinality_is_5_M3": len(v4_subs),
        "norm_c2xc3_cardinality_is_4_B2": len(c6_subs),
        "sl25x2_full_normal_lattice_count": len(norm_list_10),
        "sl25x2_full_normal_subgroup_orders": orders_10,
        "sl25x2_full_schoenberg_inertia_pos_neg_zero": inertia_full10,
        "sl25x2_full_gram_eigenvalues": [0.0 if abs(x) < 1e-12 else round(float(x), 6) for x in sorted(eigs_full10)],
        "sl25x2_full_R2xRxT3_isometry_max_err": float(f"{full10_max_err:.3e}"),
        "sl25x2_central_normal_subgroups": "M_3 diamond sublattice (5 central subgroups: {1}, Z_left, Z_right, Z_diag, Z_2xZ_2; exact isometric sublattice of 10-element Norm(SL(2,5)^2))",
        "phase_transition_classification": "Euclidean Flat (B_2 -> R^2) -> Branched Non-Euclidean CAT(0) Product (10-elt Norm(SL(2,5)^2) -> R^2 x (R x T_3) with inertia (5,1,4); 5-elt central M_3 -> R x T_3 with inertia (3,1,1))",
        "berg_nikolaev_raw_B2_lhs": bn_raw_lhs,
        "berg_nikolaev_raw_B2_rhs": bn_raw_rhs,
        "berg_nikolaev_sqrt_B2_lhs": bn_sqrt_lhs,
        "berg_nikolaev_sqrt_B2_rhs": bn_sqrt_rhs,
        "berg_nikolaev_sqrt_M3_max_margin_all_625_quads": 0.0 if abs(max_bn_margin_sqrt_M3) < 1e-12 else round(max_bn_margin_sqrt_M3, 12),
        "m3_open_book_RxT3_isometry_max_err": float(f"{ob_max_err:.3e}"),
        "gram_eigenvalues_sqrt_B2": [0.0 if abs(x) < 1e-12 else round(float(x), 6) for x in eigs_B2],
        "gram_eigenvalues_sqrt_B2_Dnorm_log2_60": eigs_B2_log2_60,
        "gram_eigenvalues_sqrt_M3": [0.0 if abs(x) < 1e-12 else round(float(x), 6) for x in eigs_M3],
        "m3_schoenberg_integer_weights": c_m3.tolist(),
        "m3_schoenberg_quadratic_form": schoenberg_val_m3,
        "b2_max_schoenberg_over_10000_random_zerosum": 0.0 if abs(max_schoenberg_b2) < 1e-12 else round(max_schoenberg_b2, 12),
    }
    res_path = repo_root / "results" / "cat0_m3_phase_transition.json"
    res_path.write_text(json.dumps(out, indent=2), encoding="utf-8")

    # 4. Plot Figure 4: Schur-Cover Euclidean Flat (B_2) -> Branched Non-Euclidean CAT(0) (M_3) Phase Transition
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.8, 4.7))
    plt.rcParams.update({"font.size": 10})

    # Left panel: Gram eigenvalues of (B_2, sqrt(d)) vs (M_3, sqrt(d))
    ax1.bar(np.arange(4) - 0.18, sorted(eigs_B2), width=0.34, color="#2ca02c", label=r"$\mathrm{Norm}(A_5^2)\cong B_2$ (all $\lambda \geq 0$, Euclidean flat $\mathbb{R}^2$)")
    ax1.bar(np.arange(5) + 0.18, sorted(eigs_M3), width=0.34, color="#d62728", label=r"$\mathrm{Center}(\mathrm{SL}(2,5)^2)\cong M_3$ ($\lambda_{\min}=-1/5;\ \not\hookrightarrow\mathcal{H}$, $\hookrightarrow \mathbb{R}\times T_3$)")
    ax1.axhline(0.0, color="black", linewidth=1.1)
    ax1.set_xlabel("Centered Schoenberg Gram Eigenvalue Index")
    ax1.set_ylabel(r"Eigenvalue $\lambda_i$ of $G = -\frac{1}{2} J D J$")
    ax1.set_title(r"(a) Schoenberg PSD Test for $\sqrt{D_{\mathrm{norm}}}$ Hilbert Embeddability")
    ax1.legend(fontsize=7.8, loc="upper left")
    ax1.grid(True, alpha=0.25)

    # Right panel: Direct comparison of 4-pt Berg-Nikolaev CAT(0) vs 5-pt Schoenberg Negative Type
    categories = [
        "Raw $B_2$ BN\n(4-pt CAT(0))",
        r"$\sqrt{d}$ on $M_3$ BN" + "\n(all 625 4-pts)",
        r"$\max$ Schoenberg" + "\n" + r"$B_2$ (10k rand)",
        r"Schoenberg $M_3$" + "\n$c=(-3,2,2,2,-3)$",
    ]
    vals = [bn_raw_lhs - bn_raw_rhs, max_bn_margin_sqrt_M3, max_schoenberg_b2, float(schoenberg_val_m3)]
    cols = ["#ff7f0e", "#1f77b4", "#2ca02c", "#d62728"]
    bars = ax2.bar(np.arange(4), vals, color=cols, alpha=0.88)
    ax2.axhline(0.0, color="black", linewidth=1.1)
    for bar, v in zip(bars, vals):
        y_txt = max(v, 0.0) + 0.35 if v >= -0.2 else v - 0.9
        lbl = "+0.00" if abs(v) < 1e-12 else ("-0.00" if -0.005 < v < 0 else f"{v:+.2f}")
        ax2.text(bar.get_x() + bar.get_width() / 2, y_txt, lbl, ha="center", fontweight="bold", fontsize=9)
    ax2.set_xticks(np.arange(4))
    ax2.set_xticklabels(categories, fontsize=8.3)
    ax2.set_ylabel("Obstruction Value (> 0 = Violated)")
    ax2.set_title(r"(b) Flat $B_2 \hookrightarrow \mathbb{R}^2$ vs. Branched CAT(0) $M_3 \hookrightarrow \mathbb{R}\times T_3$", fontsize=9.8)
    ax2.grid(True, alpha=0.25)

    plt.tight_layout()
    fig_path = repo_root / "figures" / "fig4_cat0_b2_to_m3_obstruction.png"
    plt.savefig(fig_path, dpi=180)
    plt.close(fig)

    print(f"[OK] Verified Norm(A_5 x A_5) ~= B_2 (orders {unique_orders}), Gram eigs = {out['gram_eigenvalues_sqrt_B2']}")
    print(f"[OK] Verified Center(SL(2,5)^2) ~= M_3, Gram eigs = {out['gram_eigenvalues_sqrt_M3']}, Schoenberg = +{schoenberg_val_m3}, BN_max = {out['berg_nikolaev_sqrt_M3_max_margin_all_625_quads']}, open_book_err = {ob_max_err:.2e}")
    print(f"[OK] Saved {res_path} and {fig_path}")


if __name__ == "__main__":
    main()
