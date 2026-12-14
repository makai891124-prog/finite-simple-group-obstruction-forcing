#!/usr/bin/env python3
"""
Extended First-Principles Verification & Visualization Suite:
  1. Explicit construction of the full universal Schur cover 6.A_6 (order 2160)
     as a subdirect fiber product of SL(2, F_9) = 2.A_6 and Valentiner 3.A_6,
     extracting all 4 cohomological order sectors m in {1, 2, 3, 6}.
  2. Explicit construction of SL(2, F_13) = 2.PSL(2, 13) (order 2184, quotient 1092).
  3. Explicit non-abelian finite simple group Ingleton violation inside A_7
     (via S_5 -> A_7 parity embedding), verifying every element is even and closed.
  4. Explicit twisted group-algebra tensor T_{G,alpha} Wedderburn & cut-rank verification
     for V_4 (Q_8 cocycle) and S_4 (GL(2,3) cocycle).
  5. Generates 3 publication-quality figures in figures/.
"""

from __future__ import annotations

import itertools
import json
import math
from pathlib import Path
import sys

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

sys.path.insert(0, str(Path(__file__).parent))
from verify_group_obstruction_metrics import (
    FiniteGroupTable,
    build_gl2_f3,
    build_q8,
    build_sl2_f9,
    build_sl2_fp,
    build_valentiner_3a6,
    compute_forcing_metrics,
    verify_explicit_cocycle_and_flux,
)


def find_a6_standard_generators(gt: FiniteGroupTable, Z: list[int]):
    """
    Find lifts (a_tilde, b_tilde) in gt whose images (a, b) in G = gt / Z
    match the explicit permutations pa = (0 1)(2 3), pb = (1 2 3 4 5) in A_6.
    """
    visited = set()
    reps = []
    to_q = {}
    for x in range(gt.n):
        if x in visited:
            continue
        cid = len(reps)
        reps.append(x)
        for z in Z:
            xz = int(gt.mul[x, z])
            visited.add(xz)
            to_q[xz] = cid
    mG = len(reps)
    assert mG == 360
    q_id = to_q[gt.id]
    q_mul = np.zeros((mG, mG), dtype=np.int32)
    for g in range(mG):
        for h in range(mG):
            q_mul[g, h] = to_q[int(gt.mul[reps[g], reps[h]])]

    def q_ord(x: int) -> int:
        cur = x
        k = 1
        while cur != q_id:
            cur = int(q_mul[cur, x])
            k += 1
        return k

    ord2 = [g for g in range(mG) if q_ord(g) == 2]
    ord5 = [g for g in range(mG) if q_ord(g) == 5]

    def pmul(p, q):
        return tuple(p[q[i]] for i in range(6))

    def pord(p):
        cur = p
        k = 1
        ident = tuple(range(6))
        while cur != ident:
            cur = pmul(cur, p)
            k += 1
        return k

    pa = (1, 0, 3, 2, 4, 5)
    pb = (0, 2, 3, 4, 5, 1)
    seen = {tuple(range(6))}
    q = [tuple(range(6))]
    while q:
        u = q.pop()
        for g in (pa, pb):
            v = pmul(u, g)
            if v not in seen:
                seen.add(v)
                q.append(v)
    assert len(seen) == 360
    pab = pmul(pa, pb)
    pb2 = pmul(pb, pb)
    pab2 = pmul(pa, pb2)
    pab3 = pmul(pa, pmul(pb2, pb))
    p_comm = pmul(pmul(pa, pb), pmul(pa, pmul(pb2, pb2)))
    target_sig = (pord(pab), pord(pab2), pord(pab3), pord(p_comm))

    a = ord2[0]
    for b in ord5:
        ab = int(q_mul[a, b])
        if q_ord(ab) != target_sig[0]:
            continue
        b2 = int(q_mul[b, b])
        ab2 = int(q_mul[a, b2])
        if q_ord(ab2) != target_sig[1]:
            continue
        b3 = int(q_mul[b2, b])
        ab3 = int(q_mul[a, b3])
        if q_ord(ab3) != target_sig[2]:
            continue
        b4 = int(q_mul[b2, b2])
        comm = int(q_mul[ab, int(q_mul[a, b4])])
        if q_ord(comm) != target_sig[3]:
            continue
        s = {q_id}
        qq = [q_id]
        while qq:
            u = qq.pop()
            for g in (a, b):
                v = int(q_mul[u, g])
                if v not in s:
                    s.add(v)
                    qq.append(v)
        if len(s) == 360:
            iso = {tuple(range(6)): q_id}
            walk = [(tuple(range(6)), q_id)]
            ok = True
            while walk and ok:
                pu, qu = walk.pop()
                for pg, qg in ((pa, a), (pb, b)):
                    pv = pmul(pu, pg)
                    qv = int(q_mul[qu, qg])
                    if pv in iso:
                        if iso[pv] != qv:
                            ok = False
                            break
                    else:
                        iso[pv] = qv
                        walk.append((pv, qv))
            if ok and len(iso) == 360:
                return reps[a], reps[b]
    raise RuntimeError("Could not find standard A_6 generators!")


def build_universal_6a6():
    e2, m2 = build_sl2_f9()
    gt2 = FiniteGroupTable(e2, m2, "2.A_6")
    Z2 = gt2.center()
    a2, b2 = find_a6_standard_generators(gt2, Z2)

    e3, m3 = build_valentiner_3a6()
    gt3 = FiniteGroupTable(e3, m3, "3.A_6")
    Z3 = gt3.center()
    a3, b3 = find_a6_standard_generators(gt3, Z3)

    ident = (gt2.id, gt3.id)
    gens = [(a2, a3), (b2, b3)]
    seen = {ident}
    q = [ident]
    while q:
        u2, u3 = q.pop()
        for g2, g3 in gens:
            nxt = (int(gt2.mul[u2, g2]), int(gt3.mul[u3, g3]))
            if nxt not in seen:
                seen.add(nxt)
                q.append(nxt)
    elems = sorted(seen)
    assert len(elems) == 2160

    def mul_6a6(x, y):
        return (int(gt2.mul[x[0], y[0]]), int(gt3.mul[x[1], y[1]]))

    gt6 = FiniteGroupTable(elems, mul_6a6, "6.A_6")
    Z6 = gt6.center()
    assert len(Z6) == 6
    sectors = gt6.character_table_degrees_by_central_character(Z6)
    coc_audit = verify_explicit_cocycle_and_flux(gt6, Z6)
    return gt6, Z6, sectors, coc_audit


def build_a7_ingleton_witness():
    def pmul(p, q):
        return tuple(p[q[i]] for i in range(len(p)))

    def is_even(p):
        inv = sum(1 for i in range(len(p)) for j in range(i + 1, len(p)) if p[i] > p[j])
        return inv % 2 == 0

    def embed_s5_to_a7(p5):
        return p5 + (5, 6) if is_even(p5) else p5 + (6, 5)

    def closure(gens, n=7):
        ident = tuple(range(n))
        S = {ident}
        q = [ident]
        while q:
            u = q.pop()
            for g in gens:
                v = pmul(u, g)
                if v not in S:
                    S.add(v)
                    q.append(v)
        return frozenset(S)

    s5 = list(itertools.permutations(range(5)))
    s5_idx = {p: i for i, p in enumerate(s5)}
    s5_mul = np.zeros((120, 120), dtype=np.int32)
    for i, p in enumerate(s5):
        for j, q in enumerate(s5):
            s5_mul[i, j] = s5_idx[pmul(p, q)]
    ident5 = s5_idx[(0, 1, 2, 3, 4)]

    subs_by_ord = {6: set(), 20: set(), 8: set()}
    for a in range(120):
        for b in range(a + 1, 120):
            S = {ident5}
            qq = [ident5]
            while qq:
                u = qq.pop()
                for g in (a, b):
                    v = int(s5_mul[u, g])
                    if v not in S:
                        S.add(v)
                        qq.append(v)
            if len(S) in subs_by_ord:
                subs_by_ord[len(S)].add(frozenset(S))

    found = None
    for G1 in sorted(subs_by_ord[6]):
        for G2 in sorted(subs_by_ord[20]):
            G12 = G1 & G2
            if len(G12) != 2:
                continue
            for G3 in sorted(subs_by_ord[8]):
                if len(G1 & G3) < 2 or len(G2 & G3) < 4:
                    continue
                for G4 in sorted(subs_by_ord[8]):
                    if G3 == G4:
                        continue
                    num = len(G1) * len(G2) * len(G3 & G4) * len(G12 & G3) * len(G12 & G4)
                    den = len(G1 & G3) * len(G2 & G3) * len(G1 & G4) * len(G2 & G4) * len(G12)
                    if num < den:
                        found = (G1, G2, G3, G4, num, den)
                        break
                if found:
                    break
            if found:
                break
        if found:
            break

    assert found is not None
    G1_i, G2_i, G3_i, G4_i, num, den = found
    H = [frozenset(embed_s5_to_a7(s5[idx]) for idx in Gi) for Gi in (G1_i, G2_i, G3_i, G4_i)]
    for hi in H:
        assert all(is_even(p) for p in hi)
        for u in hi:
            for v in hi:
                assert pmul(u, v) in hi

    gens_out = []
    for hi in H:
        hi_list = sorted(hi)
        pair = None
        for a in hi_list:
            for b in hi_list:
                if closure([a, b], 7) == hi:
                    pair = [list(a), list(b)]
                    break
            if pair:
                break
        gens_out.append(pair)

    H1, H2, H3, H4 = H
    H12 = H1 & H2
    l1, l2, l3, l4 = len(H1), len(H2), len(H3), len(H4)
    l12, l13, l14, l23, l24, l34 = (
        len(H1 & H2), len(H1 & H3), len(H1 & H4),
        len(H2 & H3), len(H2 & H4), len(H3 & H4),
    )
    l123, l124 = len(H12 & H3), len(H12 & H4)
    num_a7 = l1 * l2 * l34 * l123 * l124
    den_a7 = l13 * l23 * l14 * l24 * l12
    assert num_a7 == 120 and den_a7 == 128

    return {
        "ambient_simple_group": "A_7 (order 2520, Schur multiplier Z_6)",
        "subgroup_orders": [l1, l2, l3, l4],
        "subgroup_types": ["S_3 (order 6)", "F_20 = AGL(1,5) (order 20)", "D_8 (order 8)", "D_8 (order 8)"],
        "generators_in_A7_0_indexed": gens_out,
        "pair_intersections": {"12": l12, "13": l13, "14": l14, "23": l23, "24": l24, "34": l34},
        "triple_intersections": {"123": l123, "124": l124},
        "exact_ratio_num": num_a7,
        "exact_ratio_den": den_a7,
        "reduced_ratio": "15/16",
        "ingleton_bits": round(math.log2(num_a7 / den_a7), 6),
        "all_elements_verified_even_in_A7": True,
    }


def verify_twisted_algebra_center_dimension():
    """
    Directly build the explicit twisted group algebra C^alpha[G] for V_4 (Q_8 cocycle)
    and S_4 (GL(2,3) cocycle), compute the dimension of its algebra center Z(C^alpha[G])
    via exact linear algebra (nullspace of [L_g - R_g]), and verify:
      dim Z(C^alpha[G]) == r_alpha (exact Wedderburn block count!).
    """
    out = {}
    for name, ctor in [("V4_Q8", build_q8), ("S4_GL2F3", build_gl2_f3)]:
        e, m = ctor()
        gt = FiniteGroupTable(e, m, name)
        Z = gt.center()
        assert len(Z) == 2
        z_non = [z for z in Z if z != gt.id][0]
        # Quotient cosets
        vis = set()
        reps = []
        to_q = {}
        for x in range(gt.n):
            if x in vis:
                continue
            cid = len(reps)
            reps.append(x)
            for z in Z:
                xz = int(gt.mul[x, z])
                vis.add(xz)
                to_q[xz] = cid
        mG = len(reps)
        q_mul = np.zeros((mG, mG), dtype=np.int32)
        alpha_sign = np.zeros((mG, mG), dtype=np.float64)
        for g in range(mG):
            for h in range(mG):
                prod = int(gt.mul[reps[g], reps[h]])
                gh = to_q[prod]
                q_mul[g, h] = gh
                coc = int(gt.mul[prod, gt.inv[reps[gh]]])
                alpha_sign[g, h] = 1.0 if coc == gt.id else -1.0

        # Build untwisted and twisted regular representation commutator constraints:
        # x in Z(A) iff forall g: e_g * x - x * e_g = 0
        for mode, signs in [("untwisted", np.ones((mG, mG))), ("twisted", alpha_sign)]:
            rows = []
            for g in range(mG):
                M = np.zeros((mG, mG), dtype=np.float64)
                for h in range(mG):
                    M[q_mul[g, h], h] += signs[g, h]
                    M[q_mul[h, g], h] -= signs[h, g]
                rows.append(M)
            A_sys = np.vstack(rows)
            svals = np.linalg.svd(A_sys, compute_uv=False)
            rank = int(np.sum(svals > 1e-8))
            center_dim = mG - rank
            out[f"{name}_{mode}_center_dim"] = center_dim
    assert out["V4_Q8_untwisted_center_dim"] == 4
    assert out["V4_Q8_twisted_center_dim"] == 1
    assert out["S4_GL2F3_untwisted_center_dim"] == 5
    assert out["S4_GL2F3_twisted_center_dim"] == 3
    return out


def generate_figures(data: dict, fig_dir: Path):
    fig_dir.mkdir(parents=True, exist_ok=True)
    plt.rcParams.update({"font.size": 10, "axes.grid": True, "grid.alpha": 0.25})

    # Collect clean ordered list of sectors for plotting
    ordered = [
        ("V4 (m=1)", data["groups"]["V4_via_Q8"]["sectors"]["sector_0_ord_1"]),
        ("V4 (m=2)*", data["groups"]["V4_via_Q8"]["sectors"]["sector_1_ord_2"]),
        ("C3^2 (m=1)", data["groups"]["C3xC3_via_Heis3"]["sectors"]["sector_0_ord_1"]),
        ("C3^2 (m=3)*", data["groups"]["C3xC3_via_Heis3"]["sectors"]["sector_1_ord_3"]),
        ("S4 (m=1)", data["groups"]["S4_via_GL2F3"]["sectors"]["sector_0_ord_1"]),
        ("S4 (m=2)*", data["groups"]["S4_via_GL2F3"]["sectors"]["sector_1_ord_2"]),
        ("A5 (m=1)", data["groups"]["A5_via_SL2F5"]["sectors"]["sector_0_ord_1"]),
        ("A5 (m=2)*", data["groups"]["A5_via_SL2F5"]["sectors"]["sector_1_ord_2"]),
        ("PSL(2,7) (m=1)", data["groups"]["PSL2_7_via_SL2F7"]["sectors"]["sector_0_ord_1"]),
        ("PSL(2,7) (m=2)*", data["groups"]["PSL2_7_via_SL2F7"]["sectors"]["sector_1_ord_2"]),
        ("A6 (m=1)", data["groups"]["A6_universal_6A6"]["sectors"]["sector_0_ord_1"]),
        ("A6 (m=2)*", data["groups"]["A6_universal_6A6"]["sectors"]["sector_1_ord_2"]),
        ("A6 (m=3)*", data["groups"]["A6_universal_6A6"]["sectors"]["sector_2_ord_3"]),
        ("A6 (m=6)*", data["groups"]["A6_universal_6A6"]["sectors"]["sector_4_ord_6"]),
        ("PSL(2,11) (m=1)", data["groups"]["PSL2_11_via_SL2F11"]["sectors"]["sector_0_ord_1"]),
        ("PSL(2,11) (m=2)*", data["groups"]["PSL2_11_via_SL2F11"]["sectors"]["sector_1_ord_2"]),
        ("PSL(2,13) (m=1)", data["groups"]["PSL2_13_via_SL2F13"]["sectors"]["sector_0_ord_1"]),
        ("PSL(2,13) (m=2)*", data["groups"]["PSL2_13_via_SL2F13"]["sectors"]["sector_1_ord_2"]),
    ]

    # Figure 1: Bidirectional Forcing Pinch Window for gamma = 9/4 (relative to log2 |G|)
    fig, ax = plt.subplots(figsize=(11.5, 5.2))
    x = np.arange(len(ordered))
    labels = [lbl for lbl, _ in ordered]
    deltas, lows, highs, ms = [], [], [], []
    for _, sv in ordered:
        G_ord = sv["quotient_order"]
        logG = math.log2(G_ord)
        gm = sv["forcing"]["gamma_metrics"]["gamma_2.25"]
        deltas.append(gm["Phi_gamma"] - logG)
        lows.append(gm["L_best_log2"] - logG)
        highs.append(gm["U_simplex_log2"] - logG)
        ms.append(sv["cocycle_order_m"])

    # Plot pinch intervals
    for i in range(len(ordered)):
        color = "#1f77b4" if ms[i] == 1 else "#d62728"
        ax.plot([x[i], x[i]], [lows[i], highs[i]], color=color, linewidth=3.0, alpha=0.45)
        ax.scatter(x[i], lows[i], marker="^", color=color, s=42, zorder=3)
        ax.scatter(x[i], highs[i], marker="v", color=color, s=42, zorder=3)
        ax.scatter(x[i], deltas[i], marker="o", color="black", s=45, zorder=5)

    ax.plot([], [], color="#1f77b4", lw=3, alpha=0.5, label="Untwisted sector (m=1) pinch window [L, U]")
    ax.plot([], [], color="#d62728", lw=3, alpha=0.5, label="Obstructed sector (m>=2) pinch window [L, U]")
    ax.scatter([], [], color="black", marker="o", label=r"Exact normalized price $\Delta_{9/4}(G,\alpha) = \Phi_{9/4} - \log_2|G|$")
    ax.set_xticks(x)
    ax.set_xticklabels(labels, rotation=42, ha="right")
    ax.set_ylabel(r"Normalized Price Gap $\Delta_{9/4}(G,\alpha)$ (bits)")
    ax.set_title("Bidirectional Forcing Pinch Windows Across Controls & Finite Simple Groups (Exact First-Principles)")
    ax.legend(loc="upper left", fontsize=9)
    plt.tight_layout()
    plt.savefig(fig_dir / "fig1_bidirectional_pinch.png", dpi=180)
    plt.close(fig)

    # Figure 2: Spectral Dispersion Equalization (d_max/d_min) vs Non-Monotonicity of dH_Planch & dPhi
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12.0, 4.8))
    sg_pairs = [
        ("A5\n(m=2)", data["groups"]["A5_via_SL2F5"]["sectors"]["sector_0_ord_1"], data["groups"]["A5_via_SL2F5"]["sectors"]["sector_1_ord_2"]),
        ("PSL(2,7)\n(m=2)", data["groups"]["PSL2_7_via_SL2F7"]["sectors"]["sector_0_ord_1"], data["groups"]["PSL2_7_via_SL2F7"]["sectors"]["sector_1_ord_2"]),
        ("A6\n(m=2)", data["groups"]["A6_universal_6A6"]["sectors"]["sector_0_ord_1"], data["groups"]["A6_universal_6A6"]["sectors"]["sector_1_ord_2"]),
        ("A6\n(m=3)", data["groups"]["A6_universal_6A6"]["sectors"]["sector_0_ord_1"], data["groups"]["A6_universal_6A6"]["sectors"]["sector_2_ord_3"]),
        ("A6\n(m=6)", data["groups"]["A6_universal_6A6"]["sectors"]["sector_0_ord_1"], data["groups"]["A6_universal_6A6"]["sectors"]["sector_4_ord_6"]),
        ("PSL(2,11)\n(m=2)", data["groups"]["PSL2_11_via_SL2F11"]["sectors"]["sector_0_ord_1"], data["groups"]["PSL2_11_via_SL2F11"]["sectors"]["sector_1_ord_2"]),
        ("PSL(2,13)\n(m=2)", data["groups"]["PSL2_13_via_SL2F13"]["sectors"]["sector_0_ord_1"], data["groups"]["PSL2_13_via_SL2F13"]["sectors"]["sector_1_ord_2"]),
    ]
    px = np.arange(len(sg_pairs))
    plabs = [p[0] for p in sg_pairs]
    sp_un = [p[1]["d_max"] / p[1]["d_min"] for p in sg_pairs]
    sp_tw = [p[2]["d_max"] / p[2]["d_min"] for p in sg_pairs]
    dH_vals = [p[1]["forcing"]["H_plancherel_bits"] - p[2]["forcing"]["H_plancherel_bits"] for p in sg_pairs]
    dPhi3_vals = [
        p[2]["forcing"]["gamma_metrics"]["gamma_3.0"]["Phi_gamma"]
        - p[1]["forcing"]["gamma_metrics"]["gamma_3.0"]["Phi_gamma"]
        for p in sg_pairs
    ]

    w = 0.36
    ax1.bar(px - w / 2, sp_un, width=w, color="#4c72b0", label="Untwisted (m=1)")
    ax1.bar(px + w / 2, sp_tw, width=w, color="#dd8452", label="Twisted (m>=2)")
    ax1.set_xticks(px)
    ax1.set_xticklabels(plabs)
    ax1.set_ylabel(r"Spectral Spread Ratio $d_{\max} / d_{\min}$")
    ax1.set_title("(a) Isotropic Spectral Equalization by Obstruction")
    ax1.legend()

    colors_dh = ["#2ca02c" if v >= 0 else "#d62728" for v in dH_vals]
    ax2.bar(px - w / 2, dH_vals, width=w, color=colors_dh, alpha=0.85, label=r"$\Delta H_{\mathrm{Planch}} = H(1)-H(\alpha)$")
    ax2.bar(px + w / 2, dPhi3_vals, width=w, color="#9467bd", alpha=0.85, label=r"$\Delta \Phi_3 = \Phi_3(\alpha)-\Phi_3(1)$")
    ax2.axhline(0.0, color="black", linewidth=1.0)
    ax2.set_xticks(px)
    ax2.set_xticklabels(plabs)
    ax2.set_ylabel("Shift (bits)")
    ax2.set_title("(b) Refutation of Naive Monotonicity on PSL(2,7/11/13)")
    ax2.legend(fontsize=8.5)
    plt.tight_layout()
    plt.savefig(fig_dir / "fig2_spectral_equalization_and_refutation.png", dpi=180)
    plt.close(fig)

    # Figure 3: 4-Gear Chisel on Universal Schur Cover 6.A_6 (m = 1, 2, 3, 6)
    fig, ax = plt.subplots(figsize=(8.8, 4.6))
    a6_sectors = [
        ("m=1 (Untwisted)\nr=7", data["groups"]["A6_universal_6A6"]["sectors"]["sector_0_ord_1"]["degrees"]),
        ("m=2 (2.A_6)\nr=6", data["groups"]["A6_universal_6A6"]["sectors"]["sector_1_ord_2"]["degrees"]),
        ("m=3 (3.A_6 Valentiner)\nr=5", data["groups"]["A6_universal_6A6"]["sectors"]["sector_2_ord_3"]["degrees"]),
        ("m=6 (6.A_6 Full)\nr=4", data["groups"]["A6_universal_6A6"]["sectors"]["sector_4_ord_6"]["degrees"]),
    ]
    colors_a6 = ["#1f77b4", "#ff7f0e", "#2ca02c", "#d62728"]
    for idx_g, (lbl, degs) in enumerate(a6_sectors):
        # Plot Plancherel mass bars (d_i^2 / 360) at horizontal positions d_i
        counts = {}
        for d in degs:
            counts[d] = counts.get(d, 0) + 1
        ds_u = sorted(counts.keys())
        masses = [counts[d] * d * d / 360.0 for d in ds_u]
        ax.stem(
            [d + (idx_g - 1.5) * 0.16 for d in ds_u],
            masses,
            linefmt=colors_a6[idx_g],
            markerfmt="o",
            basefmt=" ",
            label=lbl.replace("\n", " | "),
        )
    ax.set_xlabel("Irreducible Projective Representation Dimension $d_i$")
    ax.set_ylabel(r"Plancherel Conservation Mass $\sum_{d_\rho = d} d_\rho^2 / 360$")
    ax.set_title(r"Four-Gear Quantized Dimension Chisel on $6.A_6$ ($|A_6|=360, M(A_6)=\mathbb{Z}_6$)")
    ax.set_xticks(range(0, 17))
    ax.legend(loc="upper right", fontsize=8.5)
    plt.tight_layout()
    plt.savefig(fig_dir / "fig3_6a6_four_gear_chisel.png", dpi=180)
    plt.close(fig)


def main():
    repo_root = Path(__file__).resolve().parent.parent
    base_path = repo_root / "results" / "group_obstruction_metrics.json"
    data = json.loads(base_path.read_text(encoding="utf-8"))

    # 1. Exact 6.A_6 from first principles
    print("Constructing universal Schur cover 6.A_6 (order 2160) from first principles...")
    gt6, Z6, sectors6, coc6 = build_universal_6a6()
    s6_metrics = {sk: {**sv, "forcing": compute_forcing_metrics(sv["degrees"], sv["cocycle_order_m"])} for sk, sv in sectors6.items()}
    data["groups"]["A6_universal_6A6"] = {
        "description": "Finite simple group A_6 = PSL(2,9), FULL universal Schur cover 6.A_6 (M = Z_6, all 4 orders m=1,2,3,6)",
        "cover_order": gt6.n,
        "center_order": len(Z6),
        "quotient_order": gt6.n // len(Z6),
        "cover_commutator_order": gt6.commutator_subgroup_size(),
        "cover_is_perfect": (gt6.commutator_subgroup_size() == gt6.n),
        "is_stem_extension": gt6.is_stem_extension(Z6),
        "cocycle_audit": coc6,
        "sectors": s6_metrics,
    }
    print(f"[OK] 6.A_6 verified: |6.A_6|={gt6.n}, |Z|={len(Z6)}, perfect={gt6.commutator_subgroup_size()==gt6.n}")

    # 2. Exact SL(2, F_13) = 2.PSL(2, 13) from first principles
    print("Constructing SL(2, F_13) = 2.PSL(2,13) (order 2184) from first principles...")
    e13, m13 = build_sl2_fp(13)
    gt13 = FiniteGroupTable(e13, m13, "SL(2,13)")
    Z13 = gt13.center()
    s13 = gt13.character_table_degrees_by_central_character(Z13)
    coc13 = verify_explicit_cocycle_and_flux(gt13, Z13)
    s13_metrics = {sk: {**sv, "forcing": compute_forcing_metrics(sv["degrees"], sv["cocycle_order_m"])} for sk, sv in s13.items()}
    data["groups"]["PSL2_13_via_SL2F13"] = {
        "description": "Finite simple group PSL(2,13) (order 1092, M = Z_2), cover SL(2,13) (order 2184)",
        "cover_order": gt13.n,
        "center_order": len(Z13),
        "quotient_order": gt13.n // len(Z13),
        "cover_commutator_order": gt13.commutator_subgroup_size(),
        "cover_is_perfect": (gt13.commutator_subgroup_size() == gt13.n),
        "is_stem_extension": gt13.is_stem_extension(Z13),
        "cocycle_audit": coc13,
        "sectors": s13_metrics,
    }
    print(f"[OK] SL(2,13) verified: |SL(2,13)|={gt13.n}, |Z|={len(Z13)}, perfect={gt13.commutator_subgroup_size()==gt13.n}")

    # 3. Exact A_7 Ingleton violation witness
    a7_ing = build_a7_ingleton_witness()
    data["diversity_and_ingleton"]["a7_simple_group_ingleton_violation"] = a7_ing
    print(f"[OK] A_7 finite simple group Ingleton witness verified: ratio={a7_ing['reduced_ratio']}, Ing={a7_ing['ingleton_bits']} bits")
    print(f"     pair_intersections={a7_ing['pair_intersections']}, triple_intersections={a7_ing['triple_intersections']}")

    # 4. Exact twisted group algebra center dimension check
    center_check = verify_twisted_algebra_center_dimension()
    data["twisted_algebra_center_audit"] = center_check
    print(f"[OK] Twisted group algebra center dims verified: {center_check}")

    # 5. Clean out empty sporadic key and save
    data.pop("sporadic_atlas_verified", None)
    base_path.write_text(json.dumps(data, indent=2), encoding="utf-8")

    # 6. Generate figures
    fig_dir = repo_root / "figures"
    generate_figures(data, fig_dir)
    print(f"[OK] Saved 3 figures to {fig_dir}")

    # 7. Print full consolidated table
    print("\n================ CONSOLIDATED FIRST-PRINCIPLES TABLE ================")
    for k, v in data["groups"].items():
        print(f"\n[{k}] {v['description']}")
        seen_m = set()
        for sk, sv in v["sectors"].items():
            m = sv["cocycle_order_m"]
            if m in seen_m:
                continue
            seen_m.add(m)
            g225 = sv["forcing"]["gamma_metrics"]["gamma_2.25"]
            g3 = sv["forcing"]["gamma_metrics"]["gamma_3.0"]
            g4 = sv["forcing"]["gamma_metrics"]["gamma_4.0"]
            print(
                f"  m={m}: r={sv['r_alpha']:2d} | degs={str(sv['degrees']):36s} | "
                f"spread={sv['d_max']/sv['d_min']:5.2f} | H_pl={sv['forcing']['H_plancherel_bits']:.4f} | "
                f"Phi(9/4)={g225['Phi_gamma']:.4f} [{g225['L_best_log2']:.4f}, {g225['U_simplex_log2']:.4f}] | "
                f"S3={int(round(g3['S_gamma']))}, S4={int(round(g4['S_gamma']))}"
            )


if __name__ == "__main__":
    main()
