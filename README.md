# Finite Simple Group Obstruction Forcing (COTG v3.0)

**Cohomological Obstruction Tensor Geometry (COTG v3.0): Complete Realization of Roadmap Stages I–IV — Higher-Rank $A_2/{}^2A_2$ Ennola Sign Dichotomy, $H^3$ Dijkgraaf–Witten Slant Anomalies, Universal Snowflake $\mathrm{CAT}(0)$ Blindness & Infinite-$M_k$ Lorentz Inversion, Pure vs. Convex Stabilizer Magic Separation, and Spherical/Affine Tits–Brown–Quillen Geometry in Zero-Import Lean 4.36.0 (115 Audited Declarations) with Unanimous 3/3 Red–Blue Adversarial Audit PASS**

[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0%20Zero--Import-brightgreen.svg)](lean/)
[![LeanChecker](https://img.shields.io/badge/leanchecker--fresh-PASS%20(115%20audited)-success.svg)](results/lean4_build_and_axioms.txt)
[![Tests](https://img.shields.io/badge/unittest-12%2F12%20live%20%2B%20static-blue.svg)](tests/test_cotg_all.py)
[![Adversarial Audit](https://img.shields.io/badge/Red--Blue%20Audit-3%2F3%20PASS-brightgreen.svg)](results/adversarial_audit_summary.md)

> **Epistemic Discipline**
> - All late-2026 AI mathematical preprints surveyed in [`docs/RESEARCH_PROGRAM_REPORT.md`](docs/RESEARCH_PROGRAM_REPORT.md) (`openai/math` Nov–Dec 2026; Anthropic `VP ≠ VNP` Nov 2026) are treated strictly as **unrefereed research preprints undergoing peer review** — **never** imported as Lean axioms.
> - Every Lean 4 module in [`lean/`](lean/) is **zero-import** (`packages: []`, no `Mathlib`), **0 `sorry`**, **0 `admit`**, **0 `native_decide`**, **0 custom axioms**, independently replayed by `lake env leanchecker --fresh AuditAll` (**115/115 declarations**).
> - Strict separation of **Tier A (Lean 4 kernel proved)**, **Tier A–C Bridge**, **Tier B (first-principles Python & exact $\mathbb{F}_p$ linear algebra)**, and **Tier C (classical/CFSG theorems)** is enforced throughout the [v3.0 Academic Monograph PDF](paper/cotg_v3_monograph.pdf) ([LaTeX](paper/cotg_v3_monograph.tex)) and [Research Program Report](docs/RESEARCH_PROGRAM_REPORT.md).

---

## Flagship Contributions (COTG v1.0–v3.0 — All 4 Roadmap Stages Completed)

### Zero-Import Lean 4.36.0 Suite — 10 Modules, 115 Kernel-Audited Declarations ([`lean/`](lean/))

#### Foundation Modules 1–5 (v1.0–v2.0: 70 Declarations)
- **Module 1 ([`GroupCohomologyObstruction.lean`](lean/GroupCohomologyObstruction.lean), 12 decls):** Normalized 2-cocycles, coboundary equivalence, gauge-invariant commuting-pair flux $\omega_\alpha(g,h)=\alpha(g,h)\alpha(h,g)^{-1}$, injective coefficient pushforward $\mu_2\hookrightarrow B$ (`commFlux_pushforward_noncoboundary`), central-extension cocycle law, section-shift equivalence, lifted commutator identity, determinant divisibility $m\mid d$, and simple-group projective faithfulness.
- **Module 2 ([`ModularLatticeDiversity.lean`](lean/ModularLatticeDiversity.lean), 12 decls):** Multi-site Birkhoff–Bryant–Tupper pseudo-diversity Strengthened Triangle Inequality (additive & list-indexed multiplicative in `Nat`), Goursat submodularity, and both **Additive & Exact Multiplicative Universal Normal-Subgroup Ingleton Theorems** (`modular_lattice_ingleton_ineq`, `multiplicative_normal_ingleton_ineq`).
- **Module 3 ([`BidirectionalForcingChisel.lean`](lean/BidirectionalForcingChisel.lean), 12 decls):** Exact `Nat` bidirectional forcing pinch $L_1 \le L_2 \le S_4 \le U_4$, class-count ceiling $r m^2 \le |G|$, Hölder $(2,3)$ bound $|G|^3 \le r S_3^2$, central-type collapse, equidimensional rigidity iff, zero 1D leakage, and the **Universal Spectral Spread Dominance Theorem** $\sigma(G,\alpha)\le \sigma(G,1)$.
- **Module 4 ([`Cat0NegativeTypeObstruction.lean`](lean/Cat0NegativeTypeObstruction.lean), 12 decls):** Raw $B_2$ Birkhoff Berg–Nikolaev violation ($8>4$), universal $\mathbb{Z}^n$ squared BN & Schoenberg negative type, **Boolean Normal-Subgroup Rigidity** $\mathrm{Norm}(S_1\times S_2)\cong B_2$ for any two non-abelian simple groups, and the Schur-cover **Euclidean-Flat ($B_2\hookrightarrow\mathbb{R}^2$) $\to$ Branched Non-Euclidean $\mathrm{CAT}(0)$ Open Book ($M_3\hookrightarrow\mathbb{R}\times T_3$, $Q=+12>0$, $\not\hookrightarrow\mathcal{H}$)** phase transition (`scale > 0`, ruling out all $\mathbb{Q}^n$ unconditionally).
- **Module 5 ([`FiniteSimpleGroupWitnesses.lean`](lean/FiniteSimpleGroupWitnesses.lean), 22 decls):** Concrete `D_8`/`Q_8` covers over $V_4$, infinite-family **$\mathrm{PSL}(2,q)$ Quadratic-Character Sign Dichotomy** ($\Delta S_4 = \pm 3q(q\pm 1)^2$ for $q\equiv 1$ vs. $3\pmod 4$), and **End-to-End 42-Permutation Lean Kernel Proof of $A_7$ Ingleton Violation** ($\mathrm{Ing}=\log_2(15/16)\approx -0.093109\text{ bits}$, zero `native_decide`).

#### COTG v3.0 New Modules 6–9 (Stages I–IV: 45 New Declarations)
- **Module 6 — Stage I ([`HigherRankAndDesigns.lean`](lean/HigherRankAndDesigns.lean), 12 decls):**
  - **Rank-2 $A_2$/${}^2A_2$ Ennola Sign Dichotomy (`rank2_ennola_quartic_sign_flip`):** Exact palindromic polynomial $9\Delta S_4(\mathrm{PSL}(3,q)) = P_{A_2}(q) > 0$ ($q\equiv 1\pmod 3$) vs. $9\Delta S_4(\mathrm{PSU}(3,q)) = P_{A_2}(-q) < 0$ ($q\equiv 2\pmod 3$) with conserved Plancherel ($\Delta S_2=0$) and exact cubic sign flip — independently cross-checked on literal 216-element $\mathrm{SU}(3,2)$ ($\Delta S_4=-2496$) while disclosing $\mathrm{PSL}(3,4)$'s exceptional order-48 Schur multiplier ($M\cong C_4\times C_{12}$) and $\mathrm{PSU}(3,2)$'s solvability.
  - **LSZ Monotone Bidirectional Chisel (`lsz_tightens_simplex_upper_jaw`):** Proves monotone upper-jaw sharpening $U_4(G,r,d_0)\le U_4(G,r,m)$ (strict for $r\ge 2, m<d_0$), explicitly separating classical $d_{\mathrm{LSZ}}$ from sector-specific $d_{\min}$ across `2.PSL(2,7/11/13)`, `3.PSL(3,4)`, and generic `3.PSL(3,7)`.
  - **Universal Welch Frame-Potential Bound (`welch_frame_potential_lower_bound`):** $N^2 \le D_t\sum \mu_a^2$, saturated to $<10^{-15}$ by first-principles unitary orbits of $2.A_5$ (120 in $\mathrm{SU}(2)$, 12 rays in $\mathbb{C}^2$, exact **5-design**) and Valentiner $3.A_6$ (1,080 in $\mathrm{SU}(3)$, 45 & 36 rays in $\mathbb{C}^3$, exact **3-designs**) with exhaustive multiplication/generator closure.
- **Module 7 — Stage II ([`DijkgraafWittenAnomaly.lean`](lean/DijkgraafWittenAnomaly.lean), 15 decls):**
  - **Exact Slant-Product Homomorphism (`slantProductTwoCocycle`, `slantProduct_threeCoboundary_is_twoCoboundary`):** First-principles 3-cocycles, 3-coboundaries, centralizers $C_G(g)$ (with non-abelian `d8NonAbelianCentralizer`), and 4-shuffle pentagon proof of $\theta_g: H^3(G,A)\to H^2(C_G(g),A)$ with trivial electric sector $\theta_1(\omega)\equiv 1$.
  - **Type-III $\mathbb{Z}_2^3$ Anomaly (`typeIII_forbids_1d_over_any_extension`, `typeIII_not_3coboundary_over_any_extension`):** Proves ALL 7 nonzero magnetic flux sectors of $\omega_{\mathrm{III}}(a,b,c)=(-1)^{a_0 b_1 c_2}$ forbid 1D representations over ANY injective extension $\mu_2\hookrightarrow B$ (including $\mathbb{C}^\times$), compressing $\mathcal{D}^{\omega_{\mathrm{III}}}(\mathbb{Z}_2^3)$ from 64 abelian to 22 anyons ($8\times 1\mathrm{D} + 14\times 2\mathrm{D}$, $\sum d_a^2=64$, $\sum d_a^4: 64\to 232$).
  - **Irrational Fusion Boundary (`fibonacci_fusion_no_rational_dim`, `ising_fusion_no_rational_dim`):** Unconditional parity-descent proofs that $d^2=d+1$ and $d^2=2$ have no rational solutions, separating integral group-theoretical MTCs from non-integral $U_q(\mathfrak{g})/\mathrm{SU}(2)_k$ fusion categories.
- **Module 8 — Stage III ([`HighDimCat0AndMagic.lean`](lean/HighDimCat0AndMagic.lean), 13 decls):**
  - **Universal Snowflake $\mathrm{CAT}(0)$ Blindness (`snowflake_sqrt_always_obeys_berg_nikolaev`):** Proves EVERY metric snowflake $(X,\sqrt{d})$ unconditionally obeys 4-point Berg–Nikolaev, explaining 0 violations across all $67^4=20{,}151{,}121$ quads of $\mathcal{L}(\mathbb{F}_2^4)$ even as 5-point Schoenberg reveals Lorentz negative-inertia inversion $(n_+,n_-,n_0)=(30,36,1)$!
  - **Infinite-$M_k$ Obstruction (`mk_diamond_schoenberg_exact_formula`, `mk_diamond_no_euclidean_sqrt_embedding`):** Proves $Q(M_k)=4k(k-2)>0$ ($\lambda_{\min}=-\frac{k-2}{k+2}$) for all $k\ge 3$, unconditionally forbidding all $\mathbb{Q}^n$ embeddings while embedding into the $k$-page $\mathrm{CAT}(0)$ open book $\mathbb{R}\times T_k$.
  - **Unbounded Multiplicative Stabilizer Ingleton & Magic Separation (`stabilizer_composite_multiplicative_ingleton`):** Exact `Nat` proof (`[propext]` only) for all pure and code stabilizer states across ALL prime, composite, and heterogeneous dimensions, strictly distinguished from convex mixtures $\mathrm{STAB}$ ($\rho_{1234}\in\mathrm{STAB}_4$, $T=0.0$), with purity-lifted trace-distance bounds $T(|\Psi_{A_7}\rangle,\mathrm{Stab}_{\mathrm{pure},5})\ge 4.61326\times 10^{-4}$ (stabilizer rank $\ge 2$) and $T(|\Psi_{A_7}\rangle,\mathrm{STAB}_5)\ge 2.12821\times 10^{-7} > 0$.
- **Module 9 — Stage IV ([`TitsBuildingAndBrownQuillen.lean`](lean/TitsBuildingAndBrownQuillen.lean), 5 decls):**
  - **Heawood Spherical Tits Building $\Delta(\mathrm{SL}(3,2))$ (`heawood_tits_building_exact_girth_six`):** Proves 3-regularity, bipartiteness, $V=14, E=21, \chi=-7$, and exact girth 6 ($6\cdot\frac{\pi}{3}=2\pi$, critical $\mathrm{CAT}(1)$ threshold with $\mathrm{CAT}(0)$ Euclidean cone and Ramanujan eigenvalues $\pm\sqrt{2}<2\sqrt{2}$).
  - **Affine Bruhat–Tits Trees (`tree_h_config_obeys_berg_nikolaev_cat0`):** Exact un-snowflaked squared Berg–Nikolaev $\mathrm{CAT}(0)$ across all H-tree pairings (cross-checked exhaustively on $234{,}256$ quads of $T_3$ and $83{,}521$ quads of $T_4$).
  - **100% End-to-End Literal-Permutation Brown–Quillen $S_2(A_5)$ (`s2_a5_brown_quillen_congruence`):** Encodes all 20 actual 2-subgroups of $A_5$ inside Lean (`[propext]` only, $f=(20,15,0), \chi=5\equiv 1\pmod 4$), paired with literal 168-element $\mathrm{SL}(3,2)$ $S_2(\mathrm{PSL}(2,7))$ verified by exact $\mathbb{F}_p$ Gaussian elimination across $p\in\{2,3,5,7,1000003\}$ (torsion-free Betti `[1,8,0]`, $\chi=-7\equiv 1\pmod 8$, matching $\Delta(\mathrm{SL}(3,2))$ identically).
- **Module 10 ([`AuditAll.lean`](lean/AuditAll.lean)):** Master `#print axioms` target auditing all **115** declarations (`lake env leanchecker --fresh AuditAll` exit 0).

---

## Publication Figures (v2.0 + v3.0 Stages I–IV)

| Stage / Focus | Figure |
| :--- | :--- |
| **Stage I:** Rank-2 Ennola Sign Dichotomy, LSZ Chisel & Welch $t$-Designs | ![Stage I](figures/fig5_stage1_rank2_ennola_and_designs.png) |
| **Stage II:** Type-III $H^3(\mathbb{Z}_2^3,\mu_2)$ Anyon Splitting & Irrational Fusion | ![Stage II](figures/fig6_stage2_dw_typeIII_and_fusion.png) |
| **Stage III:** $\mathcal{L}(\mathbb{F}_2^n)$ Lorentz Inversion, Infinite $M_k$ Law & $A_7$ Magic | ![Stage III](figures/fig7_stage3_lorentz_inversion_and_magic.png) |
| **Stage IV:** Heawood $\Delta(\mathrm{SL}(3,2))$, Ramanujan Gap & Brown–Quillen Homology | ![Stage IV](figures/fig8_stage4_tits_building_and_brown_quillen.png) |

---

## Reproducibility

```bash
# 1. Build and kernel-replay all 10 zero-import Lean 4.36.0 modules from scratch (115 declarations)
cd lean
lake build
lake env leanchecker --fresh AuditAll

# 2. Run live first-principles + static hygiene unit tests (12/12 tests)
cd ..
python -B -m unittest discover -s tests -v

# 3. Recompute all v3.0 Stage I-IV datasets (deterministic receipt_sha256), figures, and monograph
python -B python/verify_cotg_v3_stages.py
python -B python/generate_v3_figures.py
python -B python/build_v3_monograph.py
```

---

## Repository Structure

```text
finite-simple-group-obstruction-forcing/
├── paper/
│   ├── cotg_v3_monograph.pdf                # Full 6-page publication-grade COTG v3.0 monograph PDF
│   └── cotg_v3_monograph.tex                # Complete standalone LaTeX monograph source
├── docs/
│   └── RESEARCH_PROGRAM_REPORT.md           # Full Chinese/bilingual v1.0-v3.0 monograph & Zhihu synthesis
├── lean/
│   ├── lean-toolchain                       # leanprover/lean4:v4.36.0
│   ├── lakefile.toml                        # Zero external dependencies (v0.3.0)
│   ├── GroupCohomologyObstruction.lean      # Module 1 (12 decls): H^2, flux, pushforward, central extensions
│   ├── ModularLatticeDiversity.lean         # Module 2 (12 decls): Strengthened diversity & add/mul Ingleton
│   ├── BidirectionalForcingChisel.lean      # Module 3 (12 decls): Pinch L1<=L2<=S4<=U4, rigidity, spread
│   ├── Cat0NegativeTypeObstruction.lean     # Module 4 (12 decls): Berg-Nikolaev, Schoenberg M_3, B_2->M_3
│   ├── FiniteSimpleGroupWitnesses.lean      # Module 5 (22 decls): D_8/Q_8, PSL(2,q) QR flip, A_7 42-perm proof
│   ├── HigherRankAndDesigns.lean            # Module 6 (12 decls): Rank-2 A_2/^2A_2 Ennola, LSZ pinch, Welch
│   ├── DijkgraafWittenAnomaly.lean          # Module 7 (15 decls): H^3 slant product, Type-III Z_2^3, fusion
│   ├── HighDimCat0AndMagic.lean             # Module 8 (13 decls): Snowflake BN blindness, M_k, stabilizer Ingleton
│   ├── TitsBuildingAndBrownQuillen.lean     # Module 9 (5 decls):  Heawood girth-6 CAT(1), trees, literal S_2(A_5)
│   └── AuditAll.lean                        # Module 10 (115 decls): Master #print axioms & leanchecker target
├── python/
│   ├── verify_group_obstruction_metrics.py  # v1.0/v2.0 Burnside-Dixon group suite
│   ├── verify_6a6_and_ingleton.py           # 2160-element 6.A_6 & A_7 Ingleton verification
│   ├── verify_cat0_m3_transition.py         # B_2 -> M_3 open-book CAT(0) phase transition
│   ├── verify_cotg_v3_stages.py             # v3.0 Stages I-IV first-principles & exact F_p suite
│   ├── generate_v3_figures.py               # Publication figure generator (Figures 5-8)
│   └── build_v3_monograph.py                # LaTeX + PyMuPDF monograph generator
├── results/
│   ├── group_obstruction_metrics.json
│   ├── cat0_m3_phase_transition.json
│   ├── cotg_v3_stages_summary.json          # Deterministic receipt_sha256: f8df43bc757d46e2...
│   ├── lean4_build_and_axioms.txt           # 115/115 audited declarations (leanchecker --fresh exit 0)
│   └── adversarial_audit_summary.md         # Full Phase I-III Red-Blue audit trail (3/3 PASS)
├── figures/
│   ├── fig1_bidirectional_pinch.png ... fig4_cat0_b2_to_m3_obstruction.png
│   └── fig5_stage1_rank2_ennola_and_designs.png ... fig8_stage4_tits_building_and_brown_quillen.png
├── tests/
│   └── test_cotg_all.py                     # 12/12 live + static verification & path/secret hygiene tests
├── LICENSE
└── README.md
```
