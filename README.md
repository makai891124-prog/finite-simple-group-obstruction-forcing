# Finite Simple Group Obstruction Forcing (COTG)

**Cohomological Obstruction Tensor Geometry (COTG): Formal & Computational Foundations across Stages I–IV — Higher-Rank $A_2/{}^2A_2$ Ennola Sign Dichotomy, $H^3$ Dijkgraaf–Witten Slant Anomalies, Universal Snowflake $\mathrm{CAT}(0)$ Blindness & Period-4 Sylvester Inertia, Stabilizer Magic Boundaries, Tits–Brown–Quillen Geometry, and All-Order Single-Crossing Moment Dichotomy in Literal Zero-Axiom Lean 4.36.0**

[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0%20Literal%20Zero--Axiom%20%5B%5D-brightgreen.svg)](lean/)
[![LeanChecker](https://img.shields.io/badge/leanchecker--fresh-PASS%20(142%20thm%20%2B%2019%20def)-success.svg)](results/lean4_build_and_axioms.txt)
[![Tests](https://img.shields.io/badge/unittest-15%2F15%20live%20%2B%20static-blue.svg)](tests/test_cotg_all.py)
[![Adversarial Audit](https://img.shields.io/badge/Adversarial%20Audit-Phase%20I--IV%20Verified-brightgreen.svg)](results/adversarial_audit_summary.md)

> **Epistemic Discipline & Open-Source Honesty**
> - **Literal Zero Axioms (`[]`) in Lean 4.36.0:** Every module in [`lean/`](lean/) (`12` zero-import files, `packages: []`, no `Mathlib`) contains **0 `sorry`**, **0 `admit`**, **0 `native_decide`**, and **0 custom axioms**. All **161 audited declarations** in [`lean/AuditAll.lean`](lean/AuditAll.lean) — transparently separated into **142 `theorem` declarations** and **19 `def` structure/cocycle non-vacuity witnesses** (as well as all **688/688 public `theorem`/`def`/`abbrev` declarations** [`356 theorem + 319 def + 13 abbrev`] across the suite) — print literally `'COTG.<name>' does not depend on any axioms` (**zero `propext`**, **zero `Quot.sound`**, **zero `Classical.choice`**), replayed from scratch by `lake env leanchecker --fresh AuditAll` (exit `0`).
> - **Four-Tier Epistemic Separation:** We strictly separate **Tier A (Lean 4.36.0 literal zero-axiom kernel proofs)**, **Tier A–C Bridge** (constructive Lean cores joined with published theorems such as Maschke–Wedderburn over $\mathrm{char}(F)\nmid |G|$ splitting fields, Schoenberg 1938, Reshetnyak gluing, and Winter 2016 AFW continuity), **Tier B (first-principles Python group tables, zero-float integer Faddeev–LeVerrier class algebra, exact $\mathbb{Q}(\sqrt{5},\zeta_3)$ frame potentials, and pure-$\mathbb{Z}$ Smith Normal Form)**, and **Tier C (classical/CFSG literature)**.
> - **Unrefereed AI Preprints:** Late-2026 AI mathematical preprints surveyed in [`docs/RESEARCH_PROGRAM_REPORT.md`](docs/RESEARCH_PROGRAM_REPORT.md) are treated strictly as external research context undergoing peer review — **never** imported as Lean axioms or unconditional premises.

---

## Core Verified Contributions (12 Zero-Import Lean 4.36.0 Modules, 142 `theorem` + 19 `def`)

### Micro-Kernel & Foundation Modules 0–5
- **Module 0 ([`ZeroAxiomCore.lean`](lean/ZeroAxiomCore.lean), 4 audited theorems):** Constructive Martin-Löf `Nat`/`Int` commutative-ring and `Int.NonNeg` linear-order micro-kernel, plus reflective multivariate (`mpoly_eq`, `nat_mpoly_eq`) and dense univariate (`poly1_eq`, `nat_poly1_eq`) polynomial normalizers proving ring identities by pure kernel reduction (`[]`).
- **Module 1 ([`GroupCohomologyObstruction.lean`](lean/GroupCohomologyObstruction.lean), 11 theorems + 1 def):** Normalized 2-cocycles, coboundary equivalence, gauge-invariant commuting-pair flux $\omega_\alpha(g,h)=\alpha(g,h)\alpha(h,g)^{-1}$, injective coefficient pushforward $\mu_2\hookrightarrow B$ (`commFlux_pushforward_noncoboundary`), central-extension cocycle law, section-shift equivalence, determinant divisibility $m\mid d$, and simple-group projective faithfulness.
- **Module 2 ([`ModularLatticeDiversity.lean`](lean/ModularLatticeDiversity.lean), 10 theorems + 2 defs):** Multi-site Birkhoff–Bryant–Tupper pseudo-diversity Strengthened Triangle Inequality (additive & list-indexed multiplicative), Goursat submodularity, and both **Additive & Exact Multiplicative Universal Normal-Subgroup Ingleton Theorems** (`modular_lattice_ingleton_ineq`, `multiplicative_normal_ingleton_ineq`).
- **Module 3 ([`BidirectionalForcingChisel.lean`](lean/BidirectionalForcingChisel.lean), 12 theorems):** Bidirectional forcing pinch $L_1 \le L_2 \le S_4 \le U_4$, class-count ceiling $r m^2 \le |G|$, Hölder $(2,3)$ bound $|G|^3 \le r S_3^2$, central-type collapse, equidimensional rigidity iff, zero 1D leakage, and **Universal Spectral Spread Dominance** $\sigma(G,\alpha)\le \sigma(G,1)$.
- **Module 4 ([`Cat0NegativeTypeObstruction.lean`](lean/Cat0NegativeTypeObstruction.lean), 11 theorems + 1 def):** Raw $B_2$ Birkhoff Berg–Nikolaev violation ($8>4$), universal $\mathbb{Z}^n$ squared BN & Schoenberg negative type, **Boolean Normal-Subgroup Rigidity** $\mathrm{Norm}(S_1\times S_2)\cong B_2$ ($4$ elements; note $\mathrm{Norm}(C_2\times C_3)\cong B_2$ has $4$ elements whereas $\mathrm{Norm}(C_2\times C_2)\cong M_3$ has $5$ elements), and the Schur-cover geometric phase transition from Euclidean-flat $B_2\hookrightarrow\mathbb{R}^2$ to the **10-element** normal lattice $\mathrm{Norm}(\mathrm{SL}(2,5)^2)\hookrightarrow\mathbb{R}^2\times(\mathbb{R}\times T_3)$ (Sylvester inertia `(5,1,4)`) and its **5-element** central sublattice $M_3\hookrightarrow\mathbb{R}\times T_3$ (inertia `(3,1,1)`, $Q=+12>0$, ruling out all $\mathbb{Q}^n$ unconditionally).
- **Module 5 ([`FiniteSimpleGroupWitnesses.lean`](lean/FiniteSimpleGroupWitnesses.lean), 19 theorems + 6 defs):** Concrete `D_8`/`Q_8` covers over $V_4$, first-principles $2\times 2$ integer Pauli matrix projective representation deriving `ProjectiveDetWitness` (`pauliDerivedDetWitness`), infinite-family **$\mathrm{PSL}(2,q)$ Quadratic-Character Sign Dichotomy** ($\Delta S_4 = \pm 3q(q\pm 1)^2$), and **42-Permutation Kernel Proof of $A_7$ Ingleton Violation** ($\log_2(15/16)\approx -0.093109\text{ bits}$).

### Stages I–IV & Post-Audit Extension Modules 6–10
- **Module 6 — Stage I ([`HigherRankAndDesigns.lean`](lean/HigherRankAndDesigns.lean), 16 theorems):**
  - **Rank-2 $A_2$/${}^2A_2$ Ennola Sign Dichotomy (`ennolaRank2Poly_factored_eq_expanded_and_scaled`, `rank2_ennola_quartic_sign_flip`):** Exact degree-11 polynomial $P_{A_2}(q) = 9\Delta S_4(\mathrm{PSL}(3,q)) = 8q(q+1)^2(q^2+q+1)^2(4q^4-6q^3+7q^2-6q+4) > 0$ ($q\equiv 1\pmod 3$) vs. $9\Delta S_4(\mathrm{PSU}(3,q)) = P_{A_2}(-q) < 0$ ($q\equiv 2\pmod 3$), paired in Python with **zero-float integer Faddeev–LeVerrier handle operators** on literal 216-element $\mathrm{SU}(3,2)$ ($\Delta S_4=-2496$) and 60,480-element $\mathrm{SL}(3,4)$ ($\Delta S_4=+28{,}694{,}400$).
  - **LSZ Monotone Chisel & Exact $\mathbb{Z}[\sqrt{5}]$ / $\mathbb{Q}(\sqrt{5},\zeta_3)$ Projective $t$-Designs (`lsz_tightens_simplex_upper_jaw`, `cert_exact_zsqrt5_welch_moments_2A5_and_3A6`, `galois_c10_eigenvalue_obstruction_in_qsqrt5_zeta3`):** Monotone upper-jaw tightening separating classical $d_{\mathrm{LSZ}}$ from sector $d_{\min}$, zero-float number-field verification of $2.A_5$ (12-ray & 20-ray exact 5-designs in $\mathbb{C}\mathbb{P}^1$), Galois obstruction proving no 12-ray $C_{10}$-stabilizer seed exists over $\mathbb{Q}(\sqrt{5},\zeta_3)$, and Valentiner $3.A_6$ (45-ray & 36-ray exact 3-designs in $\mathbb{C}\mathbb{P}^2$).
- **Module 7 — Stage II ([`DijkgraafWittenAnomaly.lean`](lean/DijkgraafWittenAnomaly.lean), 13 theorems + 6 defs):**
  - **Slant-Product Homomorphism & $\mathbb{Z}^3/\mathbb{F}_p^3$ Cup vs. Determinant Cohomology (`slantProductTwoCocycle`, `typeIII_forbids_1d_over_any_extension`, `det_minus_six_cup_is_3coboundary`, `slant_cup_commutator_eq_det`):** 4-shuffle pentagon proof of $\theta_g: H^3(G,A)\to H^2(C_G(g),A)$, Type-III $\mathbb{Z}_2^3$ non-abelianization across all 7 magnetic sectors ($64\to 22$ anyons), exact integral coboundary identity $\omega_{\det}-6\omega_{\mathrm{cup}}=\delta\beta$ explaining why $\omega_{\det}$ trivializes in $p\in\{2,3\}$ and has order $p$ for $p\ge 5$, and Fibonacci/Ising parity-descent irrationality proofs.
- **Module 8 — Stage III ([`HighDimCat0AndMagic.lean`](lean/HighDimCat0AndMagic.lean), 23 theorems + 3 defs):**
  - **Universal Snowflake $\mathrm{CAT}(0)$ Blindness, Strict Lorentzian $M_k$, and Period-4 Subspace Inertia (`snowflake_sqrt_always_obeys_berg_nikolaev`, `mk_diamond_no_euclidean_sqrt_embedding`, `subspace_neg_gt_pos_iff_dvd_four`):** Proves every metric snowflake $(X,\sqrt{d})$ obeys 4-point Berg–Nikolaev (explaining 0 violations on $67^4=20{,}151{,}121$ quads of $\mathcal{L}(\mathbb{F}_2^4)$), proves $Q(M_k)=4k(k-2)>0$ on strict Lorentzian $M_k$, and proves the period-4 indefinite Sylvester inertia law $n_- > n_+ \iff 4\mid n$ on $\mathcal{L}(\mathbb{F}_q^n)$.
  - **Composite Stabilizer Ingleton & 3-Pillar CRT $|\Psi_{A_7}\rangle$ Magic Hierarchy (`stabilizer_composite_multiplicative_ingleton`, `a7_crt_stabilizer_rank_ge_eight`, `a7_crt_uniform_schmidt8_fidelity_cap`):** Zero-axiom multiplicative Join-Ingleton for all prime/composite/heterogeneous pure & code stabilizer states, universal AFW distance bounds ($T(|\Psi_{A_7}\rangle,\mathrm{STAB}_5)\ge 2.12821\times 10^{-7}>0$ vs. $\rho_{1234}\in\mathrm{STAB}_4$ at $T=0$), and exact fixed-CRT Weyl–Pauli bounds ($\chi(|\Psi_{A_7}\rangle)\ge 8$, $F_{\mathrm{stab}}\le 1/8$, canonical CRT $\mathrm{rank}(\rho_E)=64$ with $\lambda_{\max}=73/2520$, extremal coset-bijection $\min\mathrm{rank}(\rho_E)=10$).
- **Module 9 — Stage IV ([`TitsBuildingAndBrownQuillen.lean`](lean/TitsBuildingAndBrownQuillen.lean), 13 theorems):**
  - **Heawood Building, Bruhat–Tits Trees & 189-Step Whitehead Collapse (`heawood_tits_building_exact_girth_six`, `s2_gl3_valid_distinct_and_exhaustive_cert`, `s2_189_step_whitehead_collapse_to_subdiv_heawood`, `quillen_a2_isomorphic_to_subdiv_heawood`):** Exhaustive 60-element $A_5$ and 168-element $\mathrm{GL}(3,\mathbb{F}_2)\cong\mathrm{PSL}(2,7)$ 2-subgroup censuses, explicit 189-step Whitehead simplicial collapse from Brown's $\Delta(\mathcal{S}_2)$ ($f=(77,231,147)$) onto Bouc's $\Delta(\mathcal{B}_2)$ ($f=(35,42,0), \chi=-7$), graph isomorphism $\Delta(\mathcal{B}_2)\cong\Delta(\mathcal{A}_2)\cong\mathrm{Subdiv}(\mathrm{Heawood})$, and pure-$\mathbb{Z}$ Smith Normal Form of $\partial_1$ (`76` unit factors) and $\partial_2$ (`147` unit factors) certifying torsion-free $H_*(\mathcal{S}_2;\mathbb{Z})\cong(\mathbb{Z},\mathbb{Z}^8,0)$.
- **Module 10 ([`SpectralSieveAndSingleCrossing.lean`](lean/SpectralSieveAndSingleCrossing.lean), 10 theorems):**
  - **Non-Stem Trap, Discrete Divisibility Sieve, `6.A_6` Möbius & All-Order Single-Crossing (`cert_non_stem_c4_d8_counterexample`, `cert_discrete_spectral_sieve_uniqueness_and_honest_limits`, `cert_6A6_cyclic_center_mobius_inversion`, `single_crossing_moment_pos_all_k_ge_3`):** Certifies the 16-element non-stem $C_4\circ D_8$ counterexample, constructive partition sieve uniqueness (`2.A_5`, `2.PSL(2,7)`, `6.A_6`, `2.PSL(2,11/13)`) alongside honest ambiguity limits (`2.A_6`, `3.A_6`, `2.PSL(2,17)`), cyclic-center Euler–Möbius inversion ($S_4(6)=44{,}064$), and pure-`Int` discrete Abel single-crossing moment dichotomy simultaneously for **all integer exponents $k\ge 3$**.

---

## Honest Scope Boundaries, Negative Results & Open Problems

1. **Field Characteristic & Stem Central Extensions:** Plancherel conservation $\sum d_i^2=|G|$ and projective degree divisibility $d_i\mid|G|$ strictly require splitting fields with $\mathrm{char}(F)\nmid|G|$ (both fail in modular characteristic $p\mid|G|$, e.g. $2.\mathrm{PSL}(2,11)$ over $\overline{\mathbb{F}_{11}}$ has $d=8\nmid 660$, though $m\mid d_i$ persists). Equating central-character order $\mathrm{ord}(\chi)$ with cohomology order $m=\mathrm{ord}([\alpha_\chi])$ strictly requires a **stem extension** $Z\le[H,H]$ (`cert_non_stem_c4_d8_counterexample`).
2. **Finite Resolution of the Arithmetic Sieve:** The divisibility sieve $(m\mid d_i\mid|G|, d_i\ge d_0, \sum d_i^2=|G|)$ uniquely pins small twisted sectors (`2.A_5`, `2.PSL(2,7)`, `6.A_6 (m=6)`, `2.PSL(2,11)`, `2.PSL(2,13)`) but leaves `2` candidates on `2.A_6`, `3` on `3.A_6`, `285` on `3.PSL(3,4)`, and loses uniqueness on `2.PSL(2,q)` for $q\ge 17$; moreover, non-cyclic Schur multipliers (e.g. $M(\mathrm{PSL}(3,4))\cong C_3\times C_4\times C_4$) admit inequivalent degree spectra at the same cocycle order $m=4$.
3. **Hilbert-Space Encoding Dependence of Quantum Magic:** The algebraic bounds $\chi(|\Psi_{A_7}\rangle)\ge 8$, $F_{\mathrm{stab}}\le 1/8$, and canonical CRT $\lambda_{\max}(\rho_E)=73/2520$ apply to the fixed heterogeneous CRT Weyl–Pauli model $(420,126,315,315,2520)$; homogeneous embedding into $(\mathbb{C}^{2520})^{\otimes 5}$ is an $A_7$-subgroup code state, while under computational-basis 46-qubit zero-padding ($9+7+9+9+12=46$), support-size divisibility ($2^k$ vs. $2520$) caps computational-basis stabilizer fidelity at $F_{\mathrm{comp,46q}}\le 2048/2520 = 256/315$ (minimum fidelity gap $1 - F \ge 59/315$).
4. **Open Problems:** Closed-form Ennola quartic positivity for arbitrary-rank $A_n/{}^2A_n$ ($n\ge 3$); subgroup-lattice Möbius character separation for non-cyclic centers; and zero-import Lean formalization of splitting-field Maschke–Wedderburn theory.

---

## Publication Figures

| Stage / Focus | Figure |
| :--- | :--- |
| **Stage I:** Rank-2 Ennola Sign Dichotomy, LSZ Chisel & Welch $t$-Designs | ![Stage I](figures/fig5_stage1_rank2_ennola_and_designs.png) |
| **Stage II:** Type-III $H^3(\mathbb{Z}_2^3,\mu_2)$ Anyon Splitting & Irrational Fusion | ![Stage II](figures/fig6_stage2_dw_typeIII_and_fusion.png) |
| **Stage III:** $\mathcal{L}(\mathbb{F}_2^n)$ Period-4 Sylvester Inertia, $M_k$ Law & $A_7$ Magic | ![Stage III](figures/fig7_stage3_lorentz_inversion_and_magic.png) |
| **Stage IV:** Heawood $\Delta(\mathrm{SL}(3,2))$, Ramanujan Gap & Brown/Quillen Homology | ![Stage IV](figures/fig8_stage4_tits_building_and_brown_quillen.png) |

---

## Reproducibility

```bash
# 1. Build and kernel-replay all 12 zero-import Lean 4.36.0 modules (161 audited decls, 100% literal zero axioms [])
cd lean
lake build
lake env leanchecker --fresh AuditAll

# 2. Run all 15/15 live first-principles + static zero-axiom + errata + hygiene unit tests
cd ..
python -B -m unittest discover -s tests -v

# 3. Recompute all datasets (deterministic SHA-256 receipts), figures, and monograph (TeX + PDF)
python -B python/verify_group_obstruction_metrics.py
python -B python/verify_6a6_and_ingleton.py
python -B python/verify_cat0_m3_transition.py
python -B python/verify_cotg_v3_stages.py
python -B python/verify_cotg_v4_extensions.py
python -B python/generate_v3_figures.py
python -B python/build_v3_monograph.py
```

---

## Acknowledgments & Selected References

We gratefully acknowledge the external GPT-6.3 mathematical audit report for identifying the manuscript degree-10 Ennola transcription typo, the $B_2$ vs. $\mathrm{Norm}(C_2\times C_2)\cong M_3$ distinction, the stem-extension hypothesis $Z\le[H,H]$, and the integer class-algebra, algebraic number-field $t$-design, CRT stabilizer, and Whitehead collapse upgrade paths, as well as our 10-agent Red–Blue adversarial verification tree. Full 25-reference academic bibliographies appear in [`paper/cotg_v3_monograph.tex`](paper/cotg_v3_monograph.tex) and [`docs/RESEARCH_PROGRAM_REPORT.md`](docs/RESEARCH_PROGRAM_REPORT.md) (Schur 1904/1907, Schoenberg 1938, Birkhoff 1940, Ennola 1963, Rota 1964, Ingleton 1971, Simpson–Frame 1973, Welch 1974, Landazuri–Seitz 1974, Brown 1975, Quillen 1978, Howlett–Isaacs 1982, Bouc 1984, Dijkgraaf–Witten 1990, de Wild Propitius 1995, Bridson–Haefliger 1999, Audenaert 2007, Berg–Nikolaev 2008, Mao–Hassibi 2009, Kunyavskii 2010, Looi–Griffiths 2011, Bryant–Tupper 2012, Linden–Matúš–Ruskai–Winter 2013, Winter 2016, Mattila–Haukkanen 2018).
