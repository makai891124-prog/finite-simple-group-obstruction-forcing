# Dual-Subagent Adversarial Verification Trail (Round 1 -> Revisions -> Round 2 PASS)

This archive summarizes the two independent adversarial subagent audits performed on `finite-simple-group-obstruction-forcing` prior to open-source release.

## 1. Adversarial Mathematical Referee (`math-referee`, Annals / JAMS Standard)
- **Round 1 Verdict:** `REVISE`
  - **5 CRITICAL findings:**
    - `[C1]` $\gamma = 3, 4$ cannot be Strassen spectral points ($d^2 \le \phi(\langle d,d,d\rangle) \le d^\omega < d^{2.3714}$); $\gamma = 9/4$ depends conditionally on OpenAI's unrefereed Nov 24, 2026 preprint.
    - `[C2]` Normal-subgroup subdirect group codes ALWAYS satisfy Ingleton's inequality; $A_7$ Ingleton violation requires non-normal subgroups (and 4-party mixed or 5-party pure states for von Neumann entropy).
    - `[C3]` General finite groups with non-trivial Bogomolov multiplier $B_0(G) \neq 0$ have $r_\alpha(G) = k(G)$; $r_\alpha < k(G)$ for finite simple groups relies on Kunyavskii (2010, CFSG) $B_0(G) = 0$.
    - `[C4]` Sutherland semantic gap on `witness_A7` (`120 < 128`) and coefficient-group trap ($H^2(G,\mu_m)$ vs $H^2(G,\mathbb{C}^\times)$ on non-perfect groups).
    - `[C5]` Roadmap Stage II ($\mathcal{D}^\omega(G)$ is always an integral MTC; non-integer quantum dimensions lie beyond $\mathcal{D}^\omega(G)$) and Stage IV (spherical Tits buildings are $\mathrm{CAT}(1)$, not $\mathrm{CAT}(0)$; $\mathrm{CAT}(0)$ arises on their Euclidean cones or affine Bruhat–Tits buildings).
  - **6 MAJOR findings:** `[M1]` $L_2 \ge L_1$ dominance whenever $r_\alpha$ known; `[M2]` pseudo-diversity vs strict diversity + Birkhoff (1940) citation; `[M3]` $L_\infty$-hyperconvex tight span vs $\mathrm{CAT}(0)$ (unit-square counterexample); `[M4]` $\mathrm{PSL}(2,q)$ canonical order-2 cocycle, torus square-root mechanism, Karamata majorization for all real $\gamma > 2$ ($q \equiv 1 \pmod 4$), positive characteristic $\mathrm{char}(F) \mid |G|$ caveat; `[M5]` Universal Spectral Spread Dominance Theorem $\sigma(G,\alpha) \le \sigma(G,1)$; `[M6]` Fekete asymptotic rank flow vs constant spectral-point evaluation and Rota–Baxter / Spitzer context.
- **Round 2 Final Verdict:** **`PASS`** (0 CRITICAL, 0 MAJOR remaining).

## 2. Independent Lean 4 Semantic-Fidelity Auditor (`lean-auditor`, Andrew Sutherland Criterion)
- **Round 1 Verdict:** `REVISE` (Syntactic soundness: `PASS`; Semantic fidelity: `REVISE`)
  - Flagged $V_4 / D_8$ vs $Q_8$ cocycle over $\mu_2$, 5 uninstantiated structures, 2 unimplemented header docstring claims (`extensionCocycle_section_shift`, `PSL(2,11)`/`PSL(2,13)` certificates), trivial `120 < 128` $A_7$ check, hardcoded Windows paths, and cache-only unit tests.
- **Remediation Implemented:**
  - Formalized BOTH `d8Group`/`d8CentralExt` and `q8Group`/`q8CentralExt`, `commFlux_pushforward_noncoboundary`, `extensionCocycle_section_shift`, `modular_lattice_ingleton_ineq`, `mulDiversity_strengthened_triangle`, `forcing_lower_L2_dominates_L1_p4`, `spectral_spread_dominance_bound`, concrete non-vacuity instances for all 8 structures, and an **end-to-end Lean 4 kernel proof on all 42 explicit permutations of $A_7$** (`a7_subgroups_valid_even_and_closed`, `a7_ingleton_end_to_end_violation`, zero `native_decide`).
  - Added 3-tier epistemic verification boundary table (Tier A / Tier A–C Bridge / Tier B / Tier C), fixed relative paths, added eigensolver gap & residual checks, and added live `Q_8`, `SL(2,5)`, and $A_7$ closure unit tests (`8/8` pass).
- **Round 2 Final Verdict:** **`PASS`** (Syntactic soundness: `PASS`, Semantic fidelity: `PASS`, Python & live tests: `PASS`; `lake build` + `leanchecker --fresh AuditAll` exit 0 on 56 audited declarations).
