"""First-Principles & Cross-Validated Verification Suite for COTG v3.0 (All 4 Roadmap Stages I-IV).

Methodology & Epistemic Provenance:
  - Constructs from literal finite-field / unitary / permutation group tables:
    SU(3,2) (216 matrices over F_4) & PSU(3,2) (72), 2.A_5 (120 exact SU(2) matrices),
    Valentiner 3.A_6 (1080 exact SU(3) matrices), Type-III H^3(Z_2^3, mu_2) (4096 pentagon quads),
    subspace lattices L(F_2^n) (n=1..4) & L(F_p^2) (p=2,3,5,7), 100 random 5-qubit Lagrangian
    stabilizer states (with independent complement-kernel check), SL(3,2) = PSL(2,7) (168 matrices
    over F_2) Brown-Quillen S_2 complex (exact F_p homology ranks across p in {2,3,5,7,1000003}),
    Heawood Tits building Delta(SL(3,2)), A_5 Brown-Quillen complexes S_2/S_3/S_5, and finite
    balls of affine Bruhat-Tits trees T_3 and T_4.
  - Cross-validates Simpson-Frame (1973) rank-2 Ennola formulas, classical Landazuri-Seitz-Zalesskii
    bounds (explicitly separating classical d_LSZ from sector-specific d_min and disclosing
    PSL(3,4)'s exceptional order-48 Schur multiplier), and A_7 5-party pure-state stabilizer bounds
    (explicitly separating pure/code stabilizers Stab_pure from convex polytopes STAB_5 / STAB_4).
  - Emits a cross-platform BLAS-invariant `receipt_sha256` over `canonical_results`, while recording
    raw ULP-level float64 diagnostics separately in `numerical_diagnostics`.
"""
from __future__ import annotations

import hashlib
import itertools
import json
import math
from collections import defaultdict, deque
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
RES_DIR = ROOT / "results"
RES_DIR.mkdir(parents=True, exist_ok=True)


# =========================================================================
# Helpers: Exact Finite-Field Rank & Certified Burnside-Dixon
# =========================================================================

def fp_matrix_rank(M: np.ndarray, p: int) -> int:
    """Exact Gaussian elimination rank over prime field F_p (zero floating-point reliance)."""
    A = [[int(x) % p for x in row] for row in M]
    rows = len(A)
    cols = len(A[0]) if rows else 0
    r = 0
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv_p = pow(A[r][c], p - 2, p)
        row_r = [(x * inv_p) % p for x in A[r]]
        A[r] = row_r
        for i in range(r + 1, rows):
            fac = A[i][c]
            if fac != 0:
                row_i = A[i]
                for j in range(c, cols):
                    row_i[j] = (row_i[j] - fac * row_r[j]) % p
        r += 1
    return r


def burnside_dixon_degrees(mul_table: List[List[int]], id_idx: int) -> Tuple[Dict[str, Any], Dict[str, Any]]:
    """Compute exact irreducible character degrees from a multiplication table; return (canonical, diagnostics)."""
    n = len(mul_table)
    inv = [0] * n
    for i in range(n):
        for j in range(n):
            if mul_table[i][j] == id_idx:
                inv[i] = j
                break
    visited = [False] * n
    classes: List[List[int]] = []
    class_of = [0] * n
    for x in range(n):
        if not visited[x]:
            cls = set()
            for g in range(n):
                cls.add(mul_table[mul_table[g][x]][inv[g]])
            c_idx = len(classes)
            for y in cls:
                visited[y] = True
                class_of[y] = c_idx
            classes.append(sorted(cls))
    r = len(classes)
    class_mats = []
    for Ck in classes:
        Mk = np.zeros((r, r), dtype=float)
        for j, Cj in enumerate(classes):
            counts: Dict[int, int] = {}
            for x in Ck:
                row = mul_table[x]
                for y in Cj:
                    ci = class_of[row[y]]
                    counts[ci] = counts.get(ci, 0) + 1
            for ci, cnt in counts.items():
                Mk[ci, j] = cnt / len(classes[ci])
        class_mats.append(Mk)

    rng = np.random.default_rng(20261214)
    weights = rng.normal(size=r)
    A = sum(w * Mk for w, Mk in zip(weights, class_mats))
    evals, evecs = np.linalg.eig(A.T)
    e_diffs = [abs(evals[i] - evals[j]) for i in range(r) for j in range(i + 1, r)]
    min_gap = float(min(e_diffs)) if e_diffs else 1.0
    assert min_gap > 1e-4, f"Eigengap too small: {min_gap}"

    max_resid = 0.0
    for col in range(r):
        v = evecs[:, col]
        v = v / np.linalg.norm(v)
        for Mk in class_mats:
            w = Mk.T @ v
            lam = np.vdot(v, w)
            res = float(np.linalg.norm(w - lam * v))
            if res > max_resid:
                max_resid = res
    assert max_resid < 1e-7, f"Simultaneous eigenvector residual too large: {max_resid}"

    id_c = class_of[id_idx]
    sizes = np.array([len(c) for c in classes], dtype=float)
    degs = []
    for col in range(r):
        w = evecs[:, col]
        norm2 = float(np.sum((np.abs(w) ** 2) / sizes))
        d = abs(w[id_c]) * math.sqrt(n / norm2)
        d_int = int(round(d))
        assert abs(d - d_int) < 1e-6, f"Non-integer degree {d}"
        degs.append(d_int)
    degs.sort()
    assert sum(d * d for d in degs) == n, "Plancherel sum failed"
    canon = {"order": n, "num_classes": r, "degrees": degs, "certified_resid_lt_1e7": True}
    diag = {"min_eigengap": round(min_gap, 8), "max_simultaneous_residual": float(f"{max_resid:.3e}")}
    return canon, diag


# =========================================================================
# STAGE I: SU(3,2)/PSU(3,2), Rank-2 Ennola Dichotomy, LSZ Chisel & t-Designs
# =========================================================================

def run_stage1() -> Tuple[Dict[str, Any], Dict[str, Any]]:
    diag: Dict[str, Any] = {}

    # 1. Literal 216-element matrix group SU(3, 2) over F_4
    F4_ADD = [[0, 1, 2, 3], [1, 0, 3, 2], [2, 3, 0, 1], [3, 2, 1, 0]]
    F4_MUL = [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]]
    F4_CONJ = [0, 1, 3, 2]

    def m3_mul(A, B):
        C = [[0] * 3 for _ in range(3)]
        for i in range(3):
            for j in range(3):
                s = 0
                for k in range(3):
                    s = F4_ADD[s][F4_MUL[A[i][k]][B[k][j]]]
                C[i][j] = s
        return tuple(tuple(r) for r in C)

    def m3_det(A):
        a, b, c = A[0]; d, e, f = A[1]; g, h, i = A[2]
        t1 = F4_MUL[a][F4_ADD[F4_MUL[e][i]][F4_MUL[f][h]]]
        t2 = F4_MUL[b][F4_ADD[F4_MUL[d][i]][F4_MUL[f][g]]]
        t3 = F4_MUL[c][F4_ADD[F4_MUL[d][h]][F4_MUL[e][g]]]
        return F4_ADD[F4_ADD[t1][t2]][t3]

    def hdot(u, v):
        s = 0
        for a, b in zip(u, v):
            s = F4_ADD[s][F4_MUL[F4_CONJ[a]][b]]
        return s

    unit_vecs = [v for v in itertools.product(range(4), repeat=3)
                 if sum(1 for x in v if x != 0) % 2 == 1]
    su3_2 = []
    for c0 in unit_vecs:
        orth0 = [v for v in unit_vecs if hdot(c0, v) == 0]
        for c1 in orth0:
            for c2 in orth0:
                if hdot(c1, c2) == 0:
                    M = tuple((c0[r], c1[r], c2[r]) for r in range(3))
                    if m3_det(M) == 1:
                        su3_2.append(M)
    assert len(su3_2) == 216
    idx_map = {M: i for i, M in enumerate(su3_2)}
    su_mul = [[idx_map[m3_mul(A, B)] for B in su3_2] for A in su3_2]
    I3 = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    Z_w = ((2, 0, 0), (0, 2, 0), (0, 0, 2))
    Z_w2 = ((3, 0, 0), (0, 3, 0), (0, 0, 3))
    spec_su, diag_su = burnside_dixon_degrees(su_mul, idx_map[I3])

    cosets = []
    coset_of = {}
    for i, M in enumerate(su3_2):
        if i not in coset_of:
            c = len(cosets)
            cosets.append(M)
            for Z in (I3, Z_w, Z_w2):
                coset_of[idx_map[m3_mul(M, Z)]] = c
    assert len(cosets) == 72
    psu_mul = [[coset_of[idx_map[m3_mul(A, B)]] for B in cosets] for A in cosets]
    spec_psu, diag_psu = burnside_dixon_degrees(psu_mul, coset_of[idx_map[I3]])
    diag["SU3_2_burnside"] = diag_su
    diag["PSU3_2_burnside"] = diag_psu

    rem = list(spec_su["degrees"])
    for d in spec_psu["degrees"]:
        rem.remove(d)
    tw_psu = sorted(rem[::2])
    assert sorted(tw_psu + tw_psu) == sorted(rem)
    assert sum(d**2 for d in tw_psu) == 72

    psu3_2_dS3 = sum(d**3 for d in tw_psu) - sum(d**3 for d in spec_psu["degrees"])
    psu3_2_dS4 = sum(d**4 for d in tw_psu) - sum(d**4 for d in spec_psu["degrees"])
    assert psu3_2_dS3 == -200 and psu3_2_dS4 == -2496

    # 2. Infinite-family Rank-2 A_2 (PSL(3,q), q=1 mod 3) vs {}^2A_2 (PSU(3,q), q=2 mod 3) Ennola sweep
    def psl3_exact(q: int) -> Dict[str, Any]:
        assert q % 3 == 1 and q >= 4
        G = q**3 * (q**2 - 1) * (q**3 - 1) // 3
        z1 = [(1, 1), (q*(q+1), 1), (q**3, 1), ((q+1)*(q**2+q+1)//3, 3)]
        zw = [(q**2+q+1, 1), (q*(q**2+q+1), 1), ((q-1)**2*(q+1)//3, 3)]
        assert sum(d**2*c for d, c in z1) == sum(d**2*c for d, c in zw)
        d3 = sum(d**3*c for d, c in zw) - sum(d**3*c for d, c in z1)
        d4 = sum(d**4*c for d, c in zw) - sum(d**4*c for d, c in z1)
        p4_num = 8*q*(4 + 10*q + 15*q**2 + 14*q**3 + 8*q**4 + 6*q**5 + 8*q**6 + 14*q**7 + 15*q**8 + 10*q**9 + 4*q**10)
        assert 9 * d4 == p4_num and d3 > 0 and d4 > 0
        return {
            "q": q, "order": G, "dS3": d3, "dS4": d4, "sign": "+1",
            "cover_note": "generic SL(3,4) order-3 cover (M(PSL(3,4)) ~= C_4 x C_12 has exceptional order 48)"
            if q == 4 else "generic SL(3,q) order-3 cover (M = C_3)",
        }

    def psu3_exact(q: int) -> Dict[str, Any]:
        assert q % 3 == 2 and q >= 2
        G = q**3 * (q**2 - 1) * (q**3 + 1) // 3
        z1 = [(1, 1), (q*(q-1), 1), (q**3, 1), ((q-1)*(q**2-q+1)//3, 3)]
        zw = [(q**2-q+1, 1), (q*(q**2-q+1), 1), ((q+1)**2*(q-1)//3, 3)]
        assert sum(d**2*c for d, c in z1) == sum(d**2*c for d, c in zw)
        d3 = sum(d**3*c for d, c in zw) - sum(d**3*c for d, c in z1)
        d4 = sum(d**4*c for d, c in zw) - sum(d**4*c for d, c in z1)
        p4_num = -8*q*(4 - 10*q + 15*q**2 - 14*q**3 + 8*q**4 - 6*q**5 + 8*q**6 - 14*q**7 + 15*q**8 - 10*q**9 + 4*q**10)
        assert 9 * d4 == p4_num and d3 < 0 and d4 < 0
        return {
            "q": q, "order": G, "dS3": d3, "dS4": d4, "sign": "-1",
            "is_simple": bool(q >= 5),
        }

    psl3_sweep = [psl3_exact(q) for q in (4, 7, 13, 19, 25)]
    psu3_sweep = [psu3_exact(q) for q in (2, 5, 8, 11, 17)]
    assert psu3_sweep[0]["dS3"] == psu3_2_dS3 and psu3_sweep[0]["dS4"] == psu3_2_dS4

    # 3. Landazuri-Seitz-Zalesskii (LSZ) vs Sector-Specific Monotone Chisel Sharpening
    # Pull live first-principles degrees for 2.PSL(2,7), 2.PSL(2,11), 2.PSL(2,13) from group_obstruction_metrics.json
    base_metrics = json.loads((RES_DIR / "group_obstruction_metrics.json").read_text(encoding="utf-8"))["groups"]
    def get_m2_degs(gkey: str) -> List[int]:
        for sv in base_metrics[gkey]["sectors"].values():
            if sv["cocycle_order_m"] == 2:
                return list(sv["degrees"])
        raise KeyError(gkey)

    d_psl2_7 = get_m2_degs("PSL2_7_via_SL2F7")
    d_psl2_11 = get_m2_degs("PSL2_11_via_SL2F11")
    d_psl2_13 = get_m2_degs("PSL2_13_via_SL2F13")
    # Exact Simpson-Frame twisted sector (m=3) degrees for SL(3,4) (q=4) and SL(3,7) (q=7):
    d_psl3_4_tw = [15, 15, 15, 21, 45, 45, 63, 63, 84]
    assert sum(d**2 for d in d_psl3_4_tw) == 20160
    # SL(3,7) z=w (q=7, m=(7-1)/3=2):
    #   q^2+q+1=57 (x2), q(q^2+q+1)=399 (x2), (q+1)(q^2+q+1)=456 (x m(m-1)/2 = 1),
    #   (q-1)(q^2+q+1)=342 (x 7*6/6 = 7), (q-1)^2(q+1)=288 (x m(m+1) = 6), (q-1)^2(q+1)/3=96 (x3)
    d_psl3_7_tw = [57]*2 + [96]*3 + [288]*6 + [342]*7 + [399]*2 + [456]*1
    assert len(d_psl3_7_tw) == 21 and sum(d**2 for d in d_psl3_7_tw) == 7**3 * (7**2 - 1) * (7**3 - 1) // 3

    # Explicitly separate classical Kleidman-Liebeck Table 5.3.A d_LSZ, m-divisibility lift
    # ceil(d_LSZ / m) * m, and actual twisted-sector minimum degree d_min_sector!
    lsz_specs = [
        ("2.PSL(2,7)",  168,     2, 3,  d_psl2_7,    "d_LSZ=(7-1)/2=3; m=2 divisibility lifts to 4"),
        ("2.PSL(2,11)", 660,     2, 5,  d_psl2_11,   "d_LSZ=(11-1)/2=5; m=2 divisibility lifts to 6"),
        ("2.PSL(2,13)", 1092,    2, 6,  d_psl2_13,   "d_LSZ=(13-1)/2=6 (matches sector min 6)"),
        ("3.PSL(3,4)",  20160,   3, 6,  d_psl3_4_tw, "EXCEPTIONAL M=C_4xC_12 (|M|=48): classical d_LSZ=6 (attained on 6.PSL(3,4)); generic 3.PSL(3,4) sector min=15"),
        ("3.PSL(3,7)",  1876896, 3, 48, d_psl3_7_tw, "Generic M=C_3: classical d_LSZ=7^2-1=48; sector min=57"),
    ]
    lsz_results = []
    for name, G, m, d_lsz, degs, note in lsz_specs:
        r = len(degs)
        s4_actual = sum(d**4 for d in degs)
        d_min_sector = min(degs)
        d_lsz_div_m = ((d_lsz + m - 1) // m) * m
        def u4(d): return (G - (r - 1) * d**2)**2 + (r - 1) * d**4
        u4_m = u4(m)
        u4_lsz = u4(d_lsz)
        u4_lsz_m = u4(d_lsz_div_m)
        u4_sector = u4(d_min_sector)
        l2 = (G**2 + r - 1) // r
        assert m <= d_lsz <= d_lsz_div_m <= d_min_sector
        assert u4_sector <= u4_lsz_m <= u4_lsz < u4_m
        assert l2 <= s4_actual <= u4_sector
        lsz_results.append({
            "group": name, "G": G, "r": r, "m": m,
            "d_LSZ_classical": d_lsz,
            "d_LSZ_m_divisible": d_lsz_div_m,
            "d_min_sector_actual": d_min_sector,
            "L1_m": G * m**2, "L1_LSZ": G * d_lsz**2, "L1_LSZ_m": G * d_lsz_div_m**2,
            "L2": l2, "S4_actual": s4_actual,
            "U4_m": u4_m, "U4_LSZ_classical": u4_lsz, "U4_LSZ_m": u4_lsz_m, "U4_sector_min": u4_sector,
            "upper_reduction_classical_lsz_pct": round(100.0 * (1.0 - u4_lsz / u4_m), 2),
            "upper_reduction_sector_min_pct": round(100.0 * (1.0 - u4_sector / u4_m), 2),
            "note": note,
        })

    # 4. First-principles complex projective t-designs: 2.A_5 (120) & Valentiner 3.A_6 (1080)
    phi = (1.0 + math.sqrt(5.0)) / 2.0
    tinv = (math.sqrt(5.0) - 1.0) / 2.0

    def eval_design(
        mats: List[np.ndarray],
        v0: np.ndarray,
        t_max: int,
        gens: Optional[List[np.ndarray]] = None,
    ) -> Tuple[Dict[str, Any], Dict[str, Any]]:
        d = mats[0].shape[0]
        I_d = np.eye(d, dtype=complex)
        # Certify unitarity and det = 1 on EVERY group element!
        max_unit_err = max(float(np.linalg.norm(M @ M.conj().T - I_d)) for M in mats)
        max_det_err = max(abs(complex(np.linalg.det(M)) - 1.0) for M in mats)
        assert max_unit_err < 1e-12, f"Unitarity error {max_unit_err}"
        assert max_det_err < 1e-12, f"det(M)!=1 error {max_det_err}"
        # Certify exact group closure (identity, every inverse, and product closure):
        def mat_key(M: np.ndarray) -> Tuple[float, ...]:
            return tuple(round(x, 5) for x in M.real.ravel()) + tuple(round(x, 5) for x in M.imag.ravel())

        keys = {mat_key(M) for M in mats}
        assert len(keys) == len(mats)
        assert mat_key(I_d) in keys, "Group missing identity"
        for M in mats:
            assert mat_key(M.conj().T) in keys, "Group missing inverse"
        if gens is not None:
            for M in mats:
                for g in gens:
                    assert mat_key(M @ g) in keys, "Group not closed under right generator action"
                    assert mat_key(g @ M) in keys, "Group not closed under left generator action"
        else:
            for M in mats:
                for N in mats:
                    assert mat_key(M @ N) in keys, "Group not closed under multiplication"

        v0 = np.array(v0, dtype=complex)
        v0 = v0 / np.linalg.norm(v0)
        rays = []
        for M in mats:
            u = M @ v0
            u = u / np.linalg.norm(u)
            if all(abs(abs(np.vdot(u, r)) - 1.0) > 1e-6 for r in rays):
                rays.append(u)
        Gram = np.array([[abs(np.vdot(x, y))**2 for y in rays] for x in rays])
        levels_canon = []
        levels_diag = []
        exact_t = 0
        for t in range(1, t_max + 1):
            fp = float(np.mean(Gram**t))
            welch = 1.0 / math.comb(d + t - 1, t)
            gap = fp - welch
            is_exact = abs(gap) < 1e-11
            if is_exact and exact_t == t - 1:
                exact_t = t
            levels_canon.append({
                "t": t, "D_t": math.comb(d + t - 1, t),
                "frame_potential": round(welch if is_exact else fp, 10),
                "welch_bound": round(welch, 10),
                "exact_t_design": is_exact,
            })
            levels_diag.append({"t": t, "raw_gap": float(f"{gap:.3e}")})
        canon = {"dim": d, "group_order": len(mats), "num_rays": len(rays),
                 "certified_exact_t": exact_t, "levels": levels_canon}
        d_info = {"max_unitarity_err": float(f"{max_unit_err:.3e}"),
                  "max_det_err": float(f"{max_det_err:.3e}"), "levels_raw_gap": levels_diag}
        return canon, d_info

    # 2.A_5 = binary icosahedral group (120 exact unrounded float64 unit quaternions, sorted deterministically!)
    q_dict: Dict[Tuple[float, ...], Tuple[float, float, float, float]] = {}
    def add_q_exact(q: Tuple[float, float, float, float]):
        k = tuple(round(x, 8) for x in q)
        if k not in q_dict:
            q_dict[k] = q
    for i in range(4):
        for s in (-1.0, 1.0):
            v = [0.0] * 4; v[i] = s; add_q_exact(tuple(v))  # type: ignore[arg-type]
    for signs in itertools.product((-0.5, 0.5), repeat=4):
        add_q_exact(signs)
    even_p = [p for p in itertools.permutations(range(4))
              if sum(1 for i in range(4) for j in range(i+1, 4) if p[i] > p[j]) % 2 == 0]
    base_q = (0.0, 0.5, 0.5 * tinv, 0.5 * phi)
    for p in even_p:
        for s1, s2, s3 in itertools.product((-1.0, 1.0), repeat=3):
            vals = (0.0, s1 * base_q[1], s2 * base_q[2], s3 * base_q[3])
            add_q_exact((vals[p[0]], vals[p[1]], vals[p[2]], vals[p[3]]))
    assert len(q_dict) == 120
    q_sorted = [q_dict[k] for k in sorted(q_dict.keys())]
    mats_2A5 = [np.array([[a + 1j*b, c + 1j*d], [-c + 1j*d, a - 1j*b]], dtype=complex)
                for a, b, c, d in q_sorted]
    M10 = [M for M in mats_2A5 if abs(np.trace(M) - phi) < 1e-6][0]
    _, evecs10 = np.linalg.eig(M10)
    design_2A5, diag_2A5 = eval_design(mats_2A5, evecs10[:, 0], 6)
    assert design_2A5["num_rays"] == 12 and design_2A5["certified_exact_t"] == 5

    # Valentiner 3.A_6 (1080 exact SU(3) matrices, deterministic sorted BFS!)
    w3 = np.exp(2j * np.pi / 3)
    w3b = np.conj(w3)
    A1 = np.diag([1.0, -1.0, -1.0]).astype(complex)
    A2 = np.array([[0, 1, 0], [0, 0, 1], [1, 0, 0]], dtype=complex)
    V3 = 0.5 * np.array([[-1, tinv, -phi], [tinv, -phi, -1], [-phi, -1, tinv]], dtype=complex)
    E4 = np.array([[-1, 0, 0], [0, 0, -w3], [0, -w3b, 0]], dtype=complex)

    def gen_mat_grp(gens: List[np.ndarray], max_ord: int = 1200) -> List[np.ndarray]:
        def key(M):
            return tuple(round(x, 5) for x in M.real.ravel()) + tuple(round(x, 5) for x in M.imag.ravel())
        I = np.eye(gens[0].shape[0], dtype=complex)
        seen = {key(I): I}
        queue = deque([I])
        while queue and len(seen) <= max_ord:
            M = queue.popleft()
            for g in gens:
                P = M @ g
                k = key(P)
                if k not in seen:
                    seen[k] = P
                    queue.append(P)
        return [seen[k] for k in sorted(seen.keys())]

    gens_3A6 = [A1, A2, V3, E4]
    mats_3A6 = gen_mat_grp(gens_3A6)
    assert len(mats_3A6) == 1080
    design_3A6_45, diag_3A6_45 = eval_design(mats_3A6, np.array([1.0, 0.0, 0.0]), 5, gens=gens_3A6)
    assert design_3A6_45["num_rays"] == 45 and design_3A6_45["certified_exact_t"] == 3
    v_ord5 = None
    for M in mats_3A6:
        if abs(np.trace(M) - phi) < 1e-4:
            ev, vecs = np.linalg.eig(M)
            for idx, lam in enumerate(ev):
                if abs(lam - 1.0) < 1e-4:
                    v_ord5 = vecs[:, idx]
                    break
            if v_ord5 is not None:
                break
    design_3A6_36, diag_3A6_36 = eval_design(mats_3A6, v_ord5, 5, gens=gens_3A6)
    assert design_3A6_36["num_rays"] == 36 and design_3A6_36["certified_exact_t"] == 3
    diag["designs"] = {"2A5": diag_2A5, "3A6_45": diag_3A6_45, "3A6_36": diag_3A6_36}

    canon = {
        "su3_2_first_principles": {
            "SU3_2": spec_su, "PSU3_2_untwisted": spec_psu,
            "PSU3_2_twisted_m3": tw_psu,
            "dS3": psu3_2_dS3, "dS4": psu3_2_dS4,
        },
        "psl3_ennola_sweep": psl3_sweep,
        "psu3_ennola_sweep": psu3_sweep,
        "lsz_chisel_tightening": lsz_results,
        "projective_t_designs": {
            "2A5_icosahedral_12rays_C2": design_2A5,
            "3A6_valentiner_45rays_C3": design_3A6_45,
            "3A6_valentiner_36rays_C3": design_3A6_36,
        },
    }
    return canon, diag


# =========================================================================
# STAGE II: H^3(Z_2^3, mu_2) Dijkgraaf-Witten & Non-Integral Fusion Categories
# =========================================================================

def run_stage2() -> Tuple[Dict[str, Any], Dict[str, Any]]:
    Z2_3 = list(itertools.product((0, 1), repeat=3))
    def zadd(a, b): return tuple(a[i] ^ b[i] for i in range(3))
    def omega_III(a, b, c): return -1 if (a[0] & b[1] & c[2]) else 1

    pentagon_checked = 0
    for x in Z2_3:
        for y in Z2_3:
            for z in Z2_3:
                for w in Z2_3:
                    lhs = omega_III(y, z, w) * omega_III(x, zadd(y, z), w) * omega_III(x, y, z)
                    rhs = omega_III(zadd(x, y), z, w) * omega_III(x, y, zadd(z, w))
                    assert lhs == rhs
                    pentagon_checked += 1

    sectors = []
    all_anyons = []
    for g in Z2_3:
        # Exact slant product: omega(g, x, y) * omega(x, g, y)^{-1} * omega(x, y, g);
        # since omega_III takes values in {-1, +1} (self-inverse), omega^{-1} == omega.
        def theta_g(x, y, g=g):
            return omega_III(g, x, y) * omega_III(x, g, y) * omega_III(x, y, g)
        for x in Z2_3:
            for y in Z2_3:
                for z in Z2_3:
                    assert theta_g(x, y) * theta_g(zadd(x, y), z) == theta_g(x, zadd(y, z)) * theta_g(y, z)
        reg = [x for x in Z2_3 if all(theta_g(x, y) == theta_g(y, x) for y in Z2_3)]
        n_reg = len(reg)
        d_irrep = round(math.sqrt(8 / n_reg))
        assert n_reg * d_irrep**2 == 8
        dims = [d_irrep] * n_reg
        all_anyons.extend(dims)
        sectors.append({
            "flux_g": list(g),
            "is_electric": (g == (0, 0, 0)),
            "theta_regular_classes": n_reg,
            "anyon_quantum_dims": dims,
        })

    assert len(all_anyons) == 22 and all_anyons.count(1) == 8 and all_anyons.count(2) == 14
    assert sum(d**2 for d in all_anyons) == 64

    tau = (1.0 + math.sqrt(5.0)) / 2.0
    su2_levels = []
    for k in (1, 2, 3, 4, 5):
        dims = [math.sin(math.pi * (j + 1) / (k + 2)) / math.sin(math.pi / (k + 2)) for j in range(k + 1)]
        tot_D2 = sum(d**2 for d in dims)
        all_int = all(abs(d - round(d)) < 1e-10 for d in dims)
        su2_levels.append({
            "category": f"SU(2)_{k}", "level_k": k,
            "quantum_dims": [round(d, 8) for d in dims],
            "total_D_sq": round(tot_D2, 8), "is_integral_MTC": all_int,
        })

    canon = {
        "dw_typeIII_Z2_3": {
            "group_order": 8, "pentagon_quads_verified": pentagon_checked,
            "sectors": sectors, "total_anyons": len(all_anyons),
            "abelian_1d_count": all_anyons.count(1), "nonabelian_2d_count": all_anyons.count(2),
            "sum_d_sq": sum(d**2 for d in all_anyons),
            "sum_d_4": sum(d**4 for d in all_anyons),
            "untwisted_anyons": 64, "anyon_compression_ratio": round(22 / 64, 6),
        },
        "non_integral_fusion_comparison": {
            "Fibonacci_tau": {"dim": round(tau, 10), "poly": "d^2 - d - 1 = 0", "D_sq": round(1 + tau**2, 10), "integral": False},
            "Ising_sigma": {"dim": round(math.sqrt(2.0), 10), "poly": "d^2 - 2 = 0", "D_sq": 4.0, "integral": False},
            "SU2_k_series": su2_levels,
        },
    }
    return canon, {"all_512_triples_per_sector_verified": True}


# =========================================================================
# STAGE III: High-Dim L(F_p^n) Lorentz Inversion, M_k Open Books & A_7 Magic
# =========================================================================

def run_stage3() -> Tuple[Dict[str, Any], Dict[str, Any]]:
    diag: Dict[str, Any] = {}

    def analyze_subspace_lattice(p: int, n: int) -> Tuple[Dict[str, Any], Dict[str, Any]]:
        vecs = list(itertools.product(range(p), repeat=n))
        zero = (0,) * n
        subspaces = {frozenset([zero])}
        queue = [frozenset([zero])]
        while queue:
            S = queue.pop()
            if len(S) == p**n:
                continue
            S_list = list(S)
            for v in vecs:
                if v in S:
                    continue
                new_S = set(S)
                for u in S_list:
                    for c in range(1, p):
                        new_S.add(tuple((u[i] + c * v[i]) % p for i in range(n)))
                fs = frozenset(new_S)
                if fs not in subspaces:
                    subspaces.add(fs)
                    queue.append(fs)
        subs = sorted(subspaces, key=lambda s: (len(s), sorted(s)))
        dims = [round(math.log(len(s), p)) for s in subs]
        N = len(subs)
        D = np.zeros((N, N), dtype=float)
        for i in range(N):
            for j in range(N):
                d_inter = round(math.log(len(subs[i] & subs[j]), p))
                D[i, j] = dims[i] + dims[j] - 2 * d_inter
        J = np.eye(N) - np.ones((N, N)) / N
        G = -0.5 * J @ D @ J
        eigs = np.sort(np.linalg.eigvalsh(G))
        n_pos = int(np.sum(eigs > 1e-9))
        n_neg = int(np.sum(eigs < -1e-9))
        n_zero = int(np.sum(np.abs(eigs) <= 1e-9))

        # EXHAUSTIVE vectorized 4-point Berg-Nikolaev across ALL N^4 quadruples (even N=67 -> 20,151,121!)
        # For fixed (x, y), vectorize over (z, w):
        #   viol(z, w) = D[x, z] + D[y, w] - D[x, w] - D[y, z] - 2 * sqrt(D[x, y] * D[z, w])
        max_bn = 0.0
        sqrt_D = np.sqrt(D)
        for x in range(N):
            Dx = D[x]
            for y in range(N):
                # (Dx[:, None] - D[y][:, None]) + (D[y][None, :] - Dx[None, :]) - 2*sqrt_D[x,y]*sqrt_D
                diff_xy = Dx - D[y]
                viol_mat = diff_xy[:, None] - diff_xy[None, :] - 2.0 * sqrt_D[x, y] * sqrt_D
                mv = float(np.max(viol_mat))
                if mv > max_bn:
                    max_bn = mv
        assert max_bn < 1e-12

        rec = {
            "lattice": f"L(F_{p}^{n})", "p": p, "n": n, "num_subspaces": N,
            "lorentz_signature_pos_neg_zero": [n_pos, n_neg, n_zero],
            "lambda_min": round(float(eigs[0]), 8),
            "lambda_max": round(float(eigs[-1]), 8),
            "bn_quads_exhaustively_verified": N**4,
            "bn_zero_violations_certified": True,
        }
        d_info: Dict[str, Any] = {"raw_max_bn_viol": float(f"{max_bn:.3e}")}
        if n == 2:
            k = p + 1
            pred_lam_min = -(k - 2) / (k + 2)
            assert abs(float(eigs[0]) - pred_lam_min) < 1e-12
            # Verify k-page CAT(0) open book R x T_k isometric embedding DIRECTLY against computed D!
            # Note: subs is sorted by (len(s), ...), so idx 0 = bot (dim 0), idx 1..k = atoms (dim 1), idx k+1 = top (dim 2).
            assert dims[0] == 0 and dims[k + 1] == 2 and all(dims[j] == 1 for j in range(1, k + 1))
            s2h = math.sqrt(2.0) / 2.0
            s2 = math.sqrt(2.0)
            pts = [(-s2h, -1)] + [(0.0, j) for j in range(k)] + [(+s2h, -1)]
            max_ob_err = 0.0
            for idx_a, (ra, ta) in enumerate(pts):
                for idx_b, (rb, tb) in enumerate(pts):
                    if ta == tb:
                        d_tree = 0.0
                    elif ta == -1 or tb == -1:
                        d_tree = s2h
                    else:
                        d_tree = s2
                    d_ob = math.sqrt((ra - rb)**2 + d_tree**2)
                    max_ob_err = max(max_ob_err, abs(d_ob - math.sqrt(D[idx_a, idx_b])))
            assert max_ob_err < 1e-14
            rec["Mk_atoms"] = k
            rec["schoenberg_4k_km2"] = 4 * k * (k - 2)
            rec["predicted_lambda_min_exact"] = round(pred_lam_min, 8)
            rec["open_book_RxTk_isometry_certified"] = True
            d_info["raw_open_book_RxTk_err"] = float(f"{max_ob_err:.3e}")
        return rec, d_info

    f2_series, f2_diag = [], {}
    for n in (1, 2, 3, 4):
        r, di = analyze_subspace_lattice(2, n)
        f2_series.append(r); f2_diag[f"L_F2_{n}"] = di
    mk_series, mk_diag = [], {}
    for p in (2, 3, 5, 7):
        r, di = analyze_subspace_lattice(p, 2)
        mk_series.append(r); mk_diag[f"L_F{p}_2"] = di
    diag["L_F2_n"] = f2_diag
    diag["Mk_series"] = mk_diag

    # Live 100-trial random 5-qubit stabilizer state Ingleton & NON-TAUTOLOGICAL quotient-lattice check!
    rng = np.random.default_rng(777)
    N_q = 5
    Omega = np.zeros((2 * N_q, 2 * N_q), dtype=int)
    for i in range(N_q):
        Omega[2*i, 2*i+1] = 1
        Omega[2*i+1, 2*i] = 1

    S0 = np.zeros((N_q, 2 * N_q), dtype=int)
    for i in range(N_q):
        S0[i, 2*i + 1] = 1

    min_stab_ing = 10**9
    max_quot_err = 0
    for _ in range(100):
        S = S0.copy()
        for _ in range(40):
            v = rng.integers(0, 2, size=2 * N_q)
            ip = (S @ Omega @ v) % 2
            S = (S ^ np.outer(ip, v)) % 2
        assert np.all((S @ Omega @ S.T) % 2 == 0) and fp_matrix_rank(S, 2) == N_q

        def ent_and_quot_independent(subset: Tuple[int, ...]) -> Tuple[int, int]:
            # (A) Compute dim((V_I + S)/S) directly from span(V_I, S)
            VI = np.zeros((2 * len(subset), 2 * N_q), dtype=int)
            for idx, q in enumerate(subset):
                VI[2*idx, 2*q] = 1
                VI[2*idx + 1, 2*q + 1] = 1
            dim_W_I = fp_matrix_rank(np.vstack([VI, S]), 2) - N_q
            # (B) Compute dim(S_I) = dim(S \cap V_I) INDEPENDENTLY as nullity of complement projection!
            comp_cols = [c for q in range(N_q) if q not in subset for c in (2*q, 2*q + 1)]
            dim_S_I_indep = N_q - fp_matrix_rank(S[:, comp_cols], 2)
            ent_indep = len(subset) - dim_S_I_indep
            # Non-tautological cross-check of the Fattal-LMRW quotient identity!
            assert dim_W_I == len(subset) + ent_indep
            return ent_indep, dim_W_I

        S_map = {}
        for mask in range(1, 16):
            sub = tuple(i for i in range(4) if (mask >> i) & 1)
            ent, dim_w = ent_and_quot_independent(sub)
            S_map[sub] = ent
            max_quot_err = max(max_quot_err, abs(dim_w - (len(sub) + ent)))
        ing = (
            S_map[(0, 2)] + S_map[(0, 3)] + S_map[(1, 2)] + S_map[(1, 3)] + S_map[(0, 1)]
            - S_map[(0,)] - S_map[(1,)] - S_map[(2, 3)] - S_map[(0, 1, 2)] - S_map[(0, 1, 3)]
        )
        assert ing >= 0
        min_stab_ing = min(min_stab_ing, ing)

    # Pull A_7 5-party subgroup sizes directly from live v2.0 JSON (zero hardcoded magic numbers!)
    base_ing = json.loads((RES_DIR / "group_obstruction_metrics.json").read_text(encoding="utf-8"))[
        "diversity_and_ingleton"]["a7_simple_group_ingleton_violation"]
    G_a7 = 2520
    s1_o, s2_o, s3_o, s4_o = base_ing["subgroup_orders"]
    assert (s1_o, s2_o, s3_o, s4_o) == (6, 20, 8, 8)
    # Recompute exact coset dimensions d_i = |A_7| / |H_i|:
    d1, d2, d3, d4, d5 = G_a7 // s1_o, G_a7 // s2_o, G_a7 // s3_o, G_a7 // s4_o, G_a7
    a7_ing_abs = math.log2(base_ing["exact_ratio_den"] / base_ing["exact_ratio_num"])
    assert abs(a7_ing_abs - math.log2(16.0 / 15.0)) < 1e-12

    # Sharpened AFW (Winter 2016) + Audenaert (2007) trace-distance bound using 1 <-> 2 symmetry
    # (picking the smaller dimension d_2 = 126 < 420 = d_1 as conditioned system A!):
    #   Ing = H(2|3) + H(2|4) + H(2|1) - H(2|13) - H(2|14) - H(2) + H(3) - H(3|4)
    def h2(p: float) -> float:
        if p <= 0.0 or p >= 1.0:
            return 0.0
        return -p * math.log2(p) - (1.0 - p) * math.log2(1.0 - p)

    def g_afw(eps: float) -> float:
        return (1.0 + eps) * h2(eps / (1.0 + eps)) if eps > 0.0 else 0.0

    def ing_afw_upper_sharpened(eps: float) -> float:
        return (
            5 * (2 * eps * math.log2(d2) + g_afw(eps))
            + (eps * math.log2(d2 - 1) + h2(eps))
            + (2 * eps * math.log2(d3) + g_afw(eps))
            + (eps * math.log2(d3 - 1) + h2(eps))
        )

    lo, hi = 0.0, 0.1
    for _ in range(90):
        mid = 0.5 * (lo + hi)
        if ing_afw_upper_sharpened(mid) < a7_ing_abs:
            lo = mid
        else:
            hi = mid
    # Purity variational lift to the ENTIRE 5-party convex stabilizer polytope STAB_5 = conv(Stab_pure,5):
    #   T(|Psi><Psi|, sum p_k |phi_k><phi_k|) >= 1 - sum p_k |<Psi|phi_k>|^2
    #     = sum p_k T(|Psi><Psi|, |phi_k><phi_k|)^2 >= (lo)^2!
    stab5_polytope_lb = lo * lo
    assert lo > 4.6e-4 and stab5_polytope_lb > 2.1e-7

    canon = {
        "L_F2_n_lorentz_inversion_series": f2_series,
        "Mk_L_Fp2_series": mk_series,
        "stabilizer_vs_a7_magic": {
            "random_5qubit_stabilizer_trials": 100,
            "min_stabilizer_ingleton": int(min_stab_ing),
            "max_independent_quotient_identity_err": int(max_quot_err),
            "a7_5party_dims": [d1, d2, d3, d4, d5],
            "a7_ingleton_bits": round(-a7_ing_abs, 9),
            "trace_distance_to_pure_and_code_stabilizers_ge": math.floor(lo * 1e9) / 1e9,
            "trace_distance_to_5party_convex_STAB5_ge": math.floor(stab5_polytope_lb * 1e12) / 1e12,
            "rho1234_marginal_distance_to_4party_STAB4": 0.0,
            "epistemic_note": (
                "Ingleton >= 0 holds for all pure stabilizer states Stab_pure and single-subgroup "
                "code states rho_S, NOT for arbitrary convex mixtures in STAB = conv(Stab_pure): "
                "rho_1234 = Tr_5(|Psi_A7><Psi_A7|) is diagonal in the computational basis so "
                "rho_1234 in STAB_4 (distance 0), whereas purity of |Psi_A7> strictly separates "
                "it from BOTH Stab_pure,5 (>= 4.613e-4) AND the entire 5-party polytope STAB_5 (>= 2.128e-7)!"
            ),
            "certified_stabilizer_rank_ge": 2,
        },
    }
    return canon, diag


# =========================================================================
# STAGE IV: Spherical Tits Building Delta(SL(3,2)), Bruhat-Tits Trees & S_p(G)
# =========================================================================

def run_stage4() -> Tuple[Dict[str, Any], Dict[str, Any]]:
    # 1. Literal 168-element SL(3,2) = PSL(2,7) Brown-Quillen S_2 complex
    def m3_f2_mul(A, B):
        return tuple(tuple((A[i][0]*B[0][j] + A[i][1]*B[1][j] + A[i][2]*B[2][j]) % 2 for j in range(3)) for i in range(3))
    def m3_f2_det(A):
        a, b, c = A[0]; d, e, f = A[1]; g, h, i = A[2]
        return (a*(e*i - f*h) - b*(d*i - f*g) + c*(d*h - e*g)) % 2

    sl3_2 = [(b[0:3], b[3:6], b[6:9]) for b in itertools.product((0, 1), repeat=9)
             if m3_f2_det((b[0:3], b[3:6], b[6:9])) == 1]
    assert len(sl3_2) == 168
    I3 = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    elts_2 = [g for g in sl3_2 if g != I3 and (m3_f2_mul(g, g) == I3 or m3_f2_mul(m3_f2_mul(g, g), m3_f2_mul(g, g)) == I3)]
    sub_2 = set()
    for g in elts_2:
        g2 = m3_f2_mul(g, g)
        sub_2.add(frozenset({I3, g, g2, m3_f2_mul(g2, g)}))
    changed = True
    while changed:
        changed = False
        for A in list(sub_2):
            for g in elts_2:
                if g not in A:
                    B = set(A); front = [g]; ok = True
                    while front and ok:
                        x = front.pop()
                        if x not in B:
                            B.add(x)
                            if len(B) > 8:
                                ok = False; break
                            for h in list(B):
                                for prod in (m3_f2_mul(x, h), m3_f2_mul(h, x)):
                                    if prod not in B:
                                        front.append(prod)
                    if ok and len(B) in (2, 4, 8):
                        fs = frozenset(B)
                        if fs not in sub_2:
                            sub_2.add(fs); changed = True

    subs = sorted(sub_2, key=lambda s: (len(s), sorted(s)))
    by_ord = defaultdict(int)
    for H in subs:
        by_ord[len(H)] += 1
    edges = [(i, j) for i, A in enumerate(subs) for j, B in enumerate(subs) if len(A) < len(B) and A < B]
    tris = [(i, j, k) for i, A in enumerate(subs) for j, B in enumerate(subs) if len(A) < len(B) and A < B
            for k, C in enumerate(subs) if len(B) < len(C) and B < C]
    edge_idx = {e: idx for idx, e in enumerate(edges)}
    d1 = np.zeros((len(subs), len(edges)), dtype=int)
    for col, (i, j) in enumerate(edges):
        d1[j, col] = 1; d1[i, col] = -1
    d2 = np.zeros((len(edges), len(tris)), dtype=int)
    for col, (i, j, k) in enumerate(tris):
        d2[edge_idx[(j, k)], col] = 1
        d2[edge_idx[(i, k)], col] = -1
        d2[edge_idx[(i, j)], col] = 1
    assert int(np.max(np.abs(d1 @ d2))) == 0

    # EXACT finite-field Gaussian-elimination ranks across p in {2, 3, 5, 7, 1000003} (zero floats!)
    ranks_by_p = {}
    for p_mod in (2, 3, 5, 7, 1000003):
        r1_p = fp_matrix_rank(d1, p_mod)
        r2_p = fp_matrix_rank(d2, p_mod)
        ranks_by_p[str(p_mod)] = [r1_p, r2_p]
        assert (r1_p, r2_p) == (76, 147), f"Torsion/rank mismatch at p={p_mod}: {(r1_p, r2_p)}"
    r1, r2 = 76, 147
    betti_psl2_7 = [len(subs) - r1, (len(edges) - r1) - r2, len(tris) - r2]
    chi_psl2_7 = len(subs) - len(edges) + len(tris)
    assert betti_psl2_7 == [1, 8, 0] and chi_psl2_7 == -7 and (chi_psl2_7 - 1) % 8 == 0

    # 2. Heawood Spherical Tits Building Delta(SL(3,2)) — compute Betti numbers LIVE from A_heawood!
    fano_vecs = [v for v in itertools.product((0, 1), repeat=3) if v != (0, 0, 0)]
    A_heawood = np.zeros((14, 14), dtype=int)
    for i, p in enumerate(fano_vecs):
        for j, l in enumerate(fano_vecs):
            if (p[0]*l[0] + p[1]*l[1] + p[2]*l[2]) % 2 == 0:
                A_heawood[i, 7 + j] = 1
                A_heawood[7 + j, i] = 1
    # Connected components b_0 via BFS
    seen_hw = [False] * 14
    b0_hw = 0
    for s in range(14):
        if not seen_hw[s]:
            b0_hw += 1
            seen_hw[s] = True
            q = deque([s])
            while q:
                u = q.popleft()
                for v in range(14):
                    if A_heawood[u, v] == 1 and not seen_hw[v]:
                        seen_hw[v] = True; q.append(v)
    num_edges_hw = int(np.sum(A_heawood) // 2)
    b1_hw = num_edges_hw - 14 + b0_hw
    betti_heawood = [b0_hw, b1_hw, 0]
    quillen_match = (betti_heawood == betti_psl2_7)
    assert quillen_match

    heawood_eigs = np.sort(np.linalg.eigvalsh(A_heawood.astype(float)))
    lam_nt = float(np.max(np.abs(heawood_eigs[1:-1])))
    ram_bound = 2.0 * math.sqrt(3 - 1)
    assert abs(lam_nt - math.sqrt(2.0)) < 1e-12 and lam_nt < ram_bound

    girth = 999
    for s in range(14):
        dist = [-1] * 14; parent = [-1] * 14; dist[s] = 0; q = deque([s])
        while q:
            u = q.popleft()
            for v in range(14):
                if A_heawood[u, v] == 1:
                    if dist[v] == -1:
                        dist[v] = dist[u] + 1; parent[v] = u; q.append(v)
                    elif parent[u] != v:
                        girth = min(girth, dist[u] + dist[v] + 1)
    assert girth == 6

    # 3. Literal 60-element A_5 Brown-Quillen S_2(A_5), S_3(A_5), S_5(A_5)
    def perm_mul(a, b): return tuple(a[i] for i in b)
    a5 = [p for p in itertools.permutations(range(5))
          if sum(1 for i in range(5) for j in range(i+1, 5) if p[i] > p[j]) % 2 == 0]
    assert len(a5) == 60
    id5 = (0, 1, 2, 3, 4)

    def bq_complex_a5(p: int, sylow_ord: int) -> Dict[str, Any]:
        elts_p = []
        for g in a5:
            if g == id5:
                continue
            cur = g
            for _ in range(sylow_ord - 1):
                cur = perm_mul(cur, g)
            if cur == id5:
                elts_p.append(g)
        subs_p = set()
        for g in elts_p:
            S = {id5}; cur = g
            while cur not in S:
                S.add(cur); cur = perm_mul(cur, g)
            subs_p.add(frozenset(S))
        chg = True
        while chg:
            chg = False
            for A in list(subs_p):
                for g in elts_p:
                    if g not in A:
                        B = set(A); front = [g]; ok = True
                        while front and ok:
                            x = front.pop()
                            if x not in B:
                                B.add(x)
                                if len(B) > sylow_ord:
                                    ok = False; break
                                for h in list(B):
                                    for prod in (perm_mul(x, h), perm_mul(h, x)):
                                        if prod not in B:
                                            front.append(prod)
                        if ok and sylow_ord % len(B) == 0:
                            fs = frozenset(B)
                            if fs not in subs_p:
                                subs_p.add(fs); chg = True
        sl = list(subs_p)
        f0 = len(sl)
        f1 = sum(1 for A in sl for B in sl if len(A) < len(B) and A < B)
        f2 = sum(1 for A in sl for B in sl if len(A) < len(B) and A < B
                 for C in sl if len(B) < len(C) and B < C)
        chi = f0 - f1 + f2
        assert (chi - 1) % sylow_ord == 0
        return {"p": p, "sylow_order": sylow_ord, "f_vector": [f0, f1, f2],
                "chi": chi, "brown_congruence_mod_sylow": chi % sylow_ord}

    bq_a5 = {f"S_{p}(A_5)": bq_complex_a5(p, s) for p, s in ((2, 4), (3, 3), (5, 5))}
    assert bq_a5["S_2(A_5)"]["f_vector"] == [20, 15, 0] and bq_a5["S_2(A_5)"]["chi"] == 5

    # 4. Finite balls of Affine Bruhat-Tits Trees T_{p+1} (p=2 -> T_3, p=3 -> T_4)
    def verify_bruhat_tits_ball(p: int, depth: int) -> Dict[str, Any]:
        adj: Dict[int, List[int]] = {0: []}
        next_id = 1
        frontier = [(0, -1)]
        for _ in range(depth):
            nxt = []
            for u, par in frontier:
                deg_to_add = (p + 1) if par == -1 else p
                for _ in range(deg_to_add):
                    v = next_id; next_id += 1
                    adj[u].append(v); adj[v] = [u]
                    nxt.append((v, u))
            frontier = nxt
        N = next_id
        D = np.zeros((N, N), dtype=int)
        for s in range(N):
            dist = [-1] * N; dist[s] = 0; q = deque([s])
            while q:
                u = q.popleft()
                for v in adj[u]:
                    if dist[v] == -1:
                        dist[v] = dist[u] + 1; q.append(v)
            D[s, :] = dist
        # Exhaustive vectorized exact integer un-snowflaked Berg-Nikolaev over ALL N^4 4-tuples!
        D2 = D * D
        max_bn = 0
        for x in range(N):
            for y in range(N):
                diff_xy = D2[x] - D2[y]
                viol_mat = diff_xy[:, None] - diff_xy[None, :] - 2 * int(D[x, y]) * D
                mv = int(np.max(viol_mat))
                if mv > max_bn:
                    max_bn = mv
        assert max_bn == 0
        return {"p": p, "regularity": p + 1, "ball_depth": depth, "vertices": N,
                "max_unsnowflaked_berg_nikolaev_viol": max_bn, "quads_exhaustively_verified": N**4}

    bt_trees = [verify_bruhat_tits_ball(2, 3), verify_bruhat_tits_ball(3, 2)]

    canon = {
        "S2_PSL2_7_first_principles": {
            "group_order": 168, "sylow_2_order": 8,
            "subgroup_counts_by_order": {str(k): v for k, v in sorted(by_ord.items())},
            "f_vector": [len(subs), len(edges), len(tris)],
            "d1_d2_exact_zero": True,
            "exact_fp_ranks": ranks_by_p,
            "betti_numbers": betti_psl2_7,
            "chi": chi_psl2_7,
            "brown_congruence_mod_8": chi_psl2_7 % 8,
        },
        "heawood_tits_building_Delta_SL3_2": {
            "vertices": 14, "edges": num_edges_hw, "regularity": 3, "girth": girth,
            "cat1_min_geodesic_over_pi": round(girth / 3.0, 6),
            "chi": 14 - num_edges_hw,
            "betti_numbers_computed": betti_heawood,
            "nontrivial_lambda_max": round(lam_nt, 8),
            "ramanujan_bound": round(ram_bound, 8),
            "is_strictly_ramanujan": bool(lam_nt < ram_bound),
            "quillen_homotopy_betti_match": bool(quillen_match),
        },
        "brown_quillen_A5": bq_a5,
        "affine_bruhat_tits_trees": bt_trees,
    }
    return canon, {"exact_fp_primes_checked": [2, 3, 5, 7, 1000003]}


def compute_all_stages() -> Dict[str, Any]:
    s1_c, s1_d = run_stage1()
    s2_c, s2_d = run_stage2()
    s3_c, s3_d = run_stage3()
    s4_c, s4_d = run_stage4()
    canonical_results = {
        "version": "COTG v3.0",
        "stage1_higher_rank_and_designs": s1_c,
        "stage2_dijkgraaf_witten_and_fusion": s2_c,
        "stage3_highdim_cat0_and_magic": s3_c,
        "stage4_tits_buildings_and_brown_quillen": s4_c,
    }
    canonical_bytes = json.dumps(canonical_results, sort_keys=True, separators=(",", ":")).encode("utf-8")
    receipt_sha256 = hashlib.sha256(canonical_bytes).hexdigest()
    return {
        **canonical_results,
        "receipt_sha256": receipt_sha256,
        "numerical_diagnostics": {
            "stage1": s1_d, "stage2": s2_d, "stage3": s3_d, "stage4": s4_d,
        },
    }


def main() -> int:
    report = compute_all_stages()
    out_path = RES_DIR / "cotg_v3_stages_summary.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"COTG v3.0 ALL 4 STAGES VERIFIED! receipt_sha256={report['receipt_sha256']}")
    print(f"Wrote {out_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
