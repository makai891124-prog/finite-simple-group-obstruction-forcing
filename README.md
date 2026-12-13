# Finite Simple Group Obstruction Forcing (COTG)

**From Arithmetic Tensor Geometry to Finite Simple Group Topological Obstructions as a Bidirectional Forcing Mathematical Chisel: Zero-Import Lean 4.36.0 Formalization, First-Principles Group Computations, and Dual-Subagent Adversarial Audits**

[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0%20Zero--Import-brightgreen.svg)](lean/)
[![LeanChecker](https://img.shields.io/badge/leanchecker--fresh-PASS%20(56%20audited)-success.svg)](results/lean4_build_and_axioms.txt)
[![Tests](https://img.shields.io/badge/unittest-8%2F8%20live%20%2B%20static-blue.svg)](tests/test_cotg_all.py)

> **Epistemic Discipline**
> - All late-2026 AI mathematical preprints discussed in the survey (`openai/math` Nov 24 & Dec 11–12, 2026; Anthropic `VP ≠ VNP` Nov 2026) are treated strictly as **unrefereed research preprints undergoing peer review** — **never** imported as Lean axioms.
> - Every Lean 4 theorem in [`lean/`](lean/) is **zero-import** (`packages: []`, no `Mathlib`), **0 `sorry`**, **0 `admit`**, **0 `native_decide`**, **0 custom axioms**, replayed cleanly by `lake env leanchecker --fresh AuditAll`.
> - Strict separation of **Tier A (Lean 4 kernel proved)**, **Tier B (Python first-principles group computations)**, and **Tier C (classical/CFSG theorems)** is enforced throughout [`docs/RESEARCH_PROGRAM_REPORT.md`](docs/RESEARCH_PROGRAM_REPORT.md).

---

## Core Mathematical Contributions

1. **Zero-Import Lean 4.36.0 Group Cohomology, Modular-Lattice Diversity & Bidirectional Forcing Suite ([`lean/`](lean/))**:
   - [`GroupCohomologyObstruction.lean`](lean/GroupCohomologyObstruction.lean): Normalized 2-cocycles, coboundary equivalence, gauge-invariant commuting-pair flux $\omega_\alpha(g,h) = \alpha(g,h)\alpha(h,g)^{-1}$, injective coefficient-group pushforward (`commFlux_pushforward_noncoboundary`, bridging $\mu_2 \hookrightarrow \mathbb{C}^\times$), central-extension section cocycle law, section-shift gauge equivalence (`extensionCocycle_section_shift`), lifted commutator identity $\iota(\omega_\alpha(g,h)) = [s(g), s(h)]$, determinant divisibility floor (`cocycle_order_divides_dim`), and simple-group projective faithfulness forcing.
   - [`ModularLatticeDiversity.lean`](lean/ModularLatticeDiversity.lean): Generalizes Birkhoff (1940) and Bryant–Tupper diversities to multi-site normal-subgroup lattices, proving the **Strengthened Triangle Inequality** $D(A\cup C) + D(B) \le D(A\cup B) + D(B\cup C)$ (both additive and exact list-indexed multiplicative in `Nat`), non-abelian Goursat submodularity, weighted cut-diversity triangle inequality, **and the Universal Modular-Lattice Ingleton Theorem** (`modular_lattice_ingleton_ineq`) — proving that **no normal-subgroup subdirect group code (abelian or non-abelian) can ever violate Ingleton**.
   - [`BidirectionalForcingChisel.lean`](lean/BidirectionalForcingChisel.lean): Exact `Nat` bidirectional forcing pinch bounds on Wedderburn spectral moments $S_k = \sum_{i=1}^{r_\alpha} d_i^k$ (equivalently Plancherel Rényi entropy moments; explicitly *not* Strassen spectral points for $k \ge 3$): class-count ceiling $r m^2 \le G$, exact lower-jaw hierarchy $L_1 \le L_2 \le S_4$, exact polynomial Hölder $(2,3)$ bound $G^3 \le r S_3^2$, sharp quartic simplex ceiling $S_4 \le (G - (r-1)m^2)^2 + (r-1)m^4$, $r=1$ central-type collapse, equidimensional rigidity iff, zero 1D leakage, and the arithmetic core of the **Universal Spectral Spread Dominance Theorem** $\sigma(G,\alpha) \le \sigma(G,1)$.
   - [`FiniteSimpleGroupWitnesses.lean`](lean/FiniteSimpleGroupWitnesses.lean):
     - Explicit concrete `D_8` and `Q_8` central extensions over $V_4$ (`d8CentralExt`, `q8CentralExt`) + concrete non-vacuity witnesses for all 5 Lean structures + pushforward 1D-impossibility over any over-group $\mu_2 \hookrightarrow B$;
     - **End-to-End Lean-Kernel Finite Simple Group $A_7$ Ingleton Violation** (`a7_subgroups_valid_even_and_closed`, `a7_ingleton_end_to_end_violation`): encodes all 42 explicit permutations of $\{0,\dots,6\}$ forming $(S_3, F_{20}, D_8, D_8) \le A_7$, proving inside the Lean kernel (zero `native_decide`) bijectivity, even parity ($\in A_7$), duplicate-freeness, composition & inverse closure, exact intersection sizes, and $120 < 128$ ($\mathrm{Ing} = \log_2(15/16) \approx -0.093109\text{ bits} < 0$);
     - **Infinite-Family $\mathrm{PSL}(2, q)$ Quadratic-Character Sign Dichotomy** polynomial identities (`psl2_mod1_*`, `psl2_mod3_*`, `psl2_quadratic_reciprocity_sign_flip`):
       $$S_4\bigl(\mathrm{PSL}(2,q), \alpha_{\mathrm{can}}\bigr) - S_4\bigl(\mathrm{PSL}(2,q), 1\bigr) = \begin{cases} +3q(q+1)^2 > 0, & q \equiv 1 \pmod 4, \\ -3q(q-1)^2 < 0, & q \equiv 3 \pmod 4, \end{cases}$$
       decisively refuting naive spectral-price monotonicity (explicitly witnessed on $\mathrm{PSL}(2,7) = \mathrm{Aut}(\text{Fano})$ and $\mathrm{PSL}(2,11)$, and intra-group on $6.A_6$ between $m=3$ and $m=6$).

2. **First-Principles Python Computation Suite ([`python/`](python/), [`results/`](results/), [`figures/`](figures/))**:
   - Explicitly constructs multiplication tables, Burnside–Dixon projective spectra (with eigenvalue-gap and simultaneous-eigenvector residual assertions $< 10^{-7}$), explicit 2-cocycles, and gauge-invariant fluxes from scratch for $V_4/Q_8$, $C_3^2/\mathrm{Heis}_3$, $S_4/\mathrm{GL}(2,3)$, $A_5/\mathrm{SL}(2,5)$, $\mathrm{PSL}(2,7)/\mathrm{SL}(2,7)$, $\mathrm{PSL}(2,8)$ ($M=1$ control), **the full 2160-element universal Schur cover $6.A_6$** (matching $\mathrm{SL}(2,\mathbb{F}_9)$ and Valentiner $3.A_6 \le \mathrm{SL}(3,\mathbb{F}_{19})$), $\mathrm{PSL}(2,11)/\mathrm{SL}(2,11)$, and $\mathrm{PSL}(2,13)/\mathrm{SL}(2,13)$.
   - Exhaustively verifies all 250,047 subset triples for $D_{\mathrm{norm}}$ on the 480-element non-abelian fiber product $\mathrm{SL}(2,5)^3 \times_{A_5}$ and exact matrix flattening ranks matching Goursat's formula on $S_3^3$.

3. **Comprehensive Monograph & Dual-Subagent Adversarial Verification**:
   - Full research report in [`docs/RESEARCH_PROGRAM_REPORT.md`](docs/RESEARCH_PROGRAM_REPORT.md), revised through ruthless independent red-teaming by both a pure-mathematics referee (`math-referee`) and a formal-methods semantic-fidelity auditor (`lean-auditor`).

---

## Reproducibility

```bash
# 1. Build and kernel-replay all 5 zero-import Lean 4.36.0 modules from scratch
cd lean
lake build
lake env leanchecker --fresh AuditAll

# 2. Run live first-principles + static hygiene unit tests
cd ..
python -B -m unittest discover -s tests -v

# 3. (Optional) Recompute the full finite simple group dataset and regenerate figures
python -B python/verify_group_obstruction_metrics.py
python -B python/verify_6a6_and_ingleton.py
```

---

## Repository Structure

```text
finite-simple-group-obstruction-forcing/
├── docs/
│   └── RESEARCH_PROGRAM_REPORT.md      # Full monograph, Zhihu/primary synthesis, roadmap & audit log
├── lean/
│   ├── lean-toolchain                  # leanprover/lean4:v4.36.0
│   ├── lakefile.toml                   # Zero external dependencies
│   ├── GroupCohomologyObstruction.lean # Module 1: H^2, flux, pushforward, central extensions
│   ├── ModularLatticeDiversity.lean    # Module 2: Strengthened diversity & universal Ingleton law
│   ├── BidirectionalForcingChisel.lean # Module 3: Bidirectional pinch, L2>=L1, rigidity, spread
│   ├── FiniteSimpleGroupWitnesses.lean # Module 4: D_8/Q_8, PSL(2,q) QR dichotomy, A_7 kernel proof
│   └── AuditAll.lean                   # Module 5: #print axioms on all 56 audited declarations
├── python/
│   ├── verify_group_obstruction_metrics.py
│   └── verify_6a6_and_ingleton.py
├── results/
│   ├── group_obstruction_metrics.json
│   └── lean4_build_and_axioms.txt
├── figures/
│   ├── fig1_bidirectional_pinch.png
│   ├── fig2_spectral_equalization_and_refutation.png
│   └── fig3_6a6_four_gear_chisel.png
├── tests/
│   └── test_cotg_all.py
├── LICENSE
└── README.md
```
