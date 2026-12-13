import Cat0NegativeTypeObstruction

/-!
# Module 9 (COTG v3.0 — Roadmap Stage IV):
# Spherical Tits Building Delta(SL(3,2)) (Heawood Graph: Exact Girth 6 -> CAT(1) Threshold),
# Affine Bruhat-Tits Tree Exact Berg-Nikolaev CAT(0) Theorem, and
# End-to-End Literal-Permutation Brown-Quillen Complex S_2(A_5) & Sylow Congruences

Zero-import Lean 4.36.0 formalization (no Mathlib, no Std, no sorry, no native_decide,
no custom axioms).

Completes COTG Roadmap Stage IV with explicit Tier A / Tier A-C / Tier B boundaries:
  1. Concrete Spherical Tits Building Delta(SL(3, 2)) = Heawood Bipartite Graph (Tier A):
     Constructed from first-principles F_2^3 dot-product incidence on 7 points + 7 lines:
     - `heawood_tits_building_regular_and_euler`: 3-regularity, bipartiteness, 21 flag
       edges, and Euler characteristic chi = V - E = 14 - 21 = -7 computed directly from
       `allHeawoodVerts.length` and `sumDeg / 2`.
     - `heawood_tits_building_exact_girth_six`: Proves directly in the Lean 4 kernel (0
       `native_decide`) NO 3-cycles, NO simple 4-cycles, NO 5-cycles (with 1- and 2-cycles
       ruled out by irreflexivity/symmetry above), AND exhibits a pairwise-distinct
       (`[v0,v1,v2,v3,v4,v5].Nodup`) simple 6-cycle! With Weyl-chamber edge length pi/3,
       minimal closed geodesic = 6*(pi/3) = 2*pi (exact Gromov CAT(1) link threshold;
       Berestovskii Euclidean cone C_0(Delta) is CAT(0) via Tier A/C Bridge).
  2. Universal Metric-Tree H-Configuration Berg-Nikolaev CAT(0) Theorem
     (`tree_h_config_obeys_berg_nikolaev_cat0`, Tier A on all 3 Nat-parameterized H-configs;
     Tier A/C Bridge to any abstract metric tree / Bruhat-Tits tree T_{p+1} via Buneman's
     4-point tree characterization):
     Proves exact UN-SNOWFLAKED squared Berg-Nikolaev CAT(0) quasilinearization across
     all 3 pairings of 4 leaf legs a,b,c,d >= 0 and bridge e >= 0.
  3. End-to-End Literal-Permutation Brown-Quillen Complex S_2(A_5) (100% Tier A!):
     - Encodes ALL 20 non-trivial 2-subgroups of A_5 (5 Sylow-2 V_4 subgroups + 15 C_2
       subgroups) as LITERAL permutations of {0,1,2,3,4} (`List Nat` of length 5)!
     - Proves directly inside the Lean 4 kernel: every permutation is a bijection of {0..4},
       every permutation is EVEN (lies in A_5), every subgroup is duplicate-free and closed
       under composition and inverse, all 20 subgroups are pairwise distinct as sets, and
       under LITERAL strict subset inclusion `H_1 ⊂ H_2`, the order complex S_2(A_5) has
       f_0 = 20, f_1 = 15, f_2 = 0, chi(S_2(A_5)) = 5 === 1 (mod 4 = |A_5|_2)!
  4. `cert_quillen_homotopy_psl2_7_euler`: Tier B/A arithmetic certificate summarizing the
     first-principles Python exact-F_p homology match on PSL(2,7) ~= SL(3,2)
     (f = (77, 231, 147), Betti = (1, 8, 0), chi = -7 = chi(Delta(SL(3,2))) === 1 mod 8).
-/

namespace COTG

-- =========================================================================
-- 1. Concrete Spherical Tits Building Delta(SL(3, 2)) = Heawood Graph
-- =========================================================================

/-- The 7 points / 7 lines of the Fano plane PG(2, F_2), encoded as Fin 7
    corresponding to nonzero 3-bit vectors 1..7 of F_2^3. -/
def fanoDotMod2 (p l : Fin 7) : Bool :=
  let pv := p.val + 1
  let lv := l.val + 1
  let b0 := ((pv % 2) * (lv % 2)) % 2
  let b1 := (((pv / 2) % 2) * ((lv / 2) % 2)) % 2
  let b2 := (((pv / 4) % 2) * ((lv / 4) % 2)) % 2
  (b0 + b1 + b2) % 2 == 0

/-- Vertices of the Heawood spherical Tits building Delta(SL(3, 2)):
    0..6 = Fano points (1D subspaces of F_2^3), 7..13 = Fano lines (2D subspaces of F_2^3). -/
abbrev HeawoodVert := Fin 14

/-- Incidence adjacency relation on Delta(SL(3, 2)) = Heawood graph. -/
def heawoodAdj (u v : HeawoodVert) : Bool :=
  if h1 : u.val < 7 then
    if h2 : v.val < 7 then false
    else fanoDotMod2 ⟨u.val, h1⟩ ⟨v.val - 7, by omega⟩
  else
    if h2 : v.val < 7 then fanoDotMod2 ⟨v.val, h2⟩ ⟨u.val - 7, by omega⟩
    else false

/-- All 14 vertices of the Heawood graph as a canonical list. -/
def allHeawoodVerts : List HeawoodVert :=
  [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
   ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩,
   ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩,
   ⟨12, by decide⟩, ⟨13, by decide⟩]

/-- Degree of a vertex in Delta(SL(3, 2)). -/
def heawoodDeg (u : HeawoodVert) : Nat :=
  (allHeawoodVerts.filter (fun v => heawoodAdj u v)).length

/-- HEADLINE THEOREM (Spherical Tits Building Delta(SL(3, 2)) 3-Regularity, Bipartiteness & Euler):
    Proves directly in the Lean 4 kernel (Tier A, zero `native_decide`) that Delta(SL(3, 2)) is
    symmetric, irreflexive (no 1- or 2-cycles), strictly bipartite (points 0..6 vs lines 7..13),
    3-regular, with V = 14, E = sumDeg / 2 = 21, and chi = V - E = -7. -/
theorem heawood_tits_building_regular_and_euler :
    let sumDeg := allHeawoodVerts.foldl (fun acc u => acc + heawoodDeg u) 0
    (∀ u v : HeawoodVert, heawoodAdj u v = heawoodAdj v u) ∧
    (∀ u : HeawoodVert, heawoodAdj u u = false) ∧
    (∀ u v : HeawoodVert, heawoodAdj u v = true → (u.val < 7 ↔ ¬ (v.val < 7))) ∧
    (∀ u : HeawoodVert, heawoodDeg u = 3) ∧
    sumDeg = 42 ∧
    ((allHeawoodVerts.length : Int) - ((sumDeg / 2 : Nat) : Int) = -7) := by
  decide

/-- Fast kernel helper: any two distinct Fano vertices share at most ONE common neighbor. -/
private theorem heawood_common_neighbors_le_one :
    ∀ a c : HeawoodVert, a ≠ c →
      (allHeawoodVerts.filter (fun b => heawoodAdj a b && heawoodAdj b c)).length ≤ 1 := by
  decide

private theorem mem_allHeawoodVerts : ∀ x : HeawoodVert, x ∈ allHeawoodVerts := by decide

private theorem two_distinct_in_nodup_len_ge_two {α : Type} {xs : List α} {b d : α}
    (hb : b ∈ xs) (hd : d ∈ xs) (hne : b ≠ d) : xs.length ≥ 2 := by
  cases xs with
  | nil => exact absurd hb List.not_mem_nil
  | cons x rest =>
    cases rest with
    | nil =>
      have h1 : b = x := List.mem_singleton.1 hb
      have h2 : d = x := List.mem_singleton.1 hd
      exact absurd (h1.trans h2.symm) hne
    | cons y tail => simp

/-- HEADLINE THEOREM (Spherical Tits Building Delta(SL(3, 2)) Exact Girth = 6 -> CAT(1) Criticality):
    Proves directly in the Lean 4 kernel (Tier A, zero `native_decide`) that:
      (1) NO 3-cycle exists (bipartiteness);
      (2) NO simple 4-cycle exists (unique line through any two distinct Fano points);
      (3) NO 5-cycle exists (bipartiteness);
      (4) An explicit pairwise-distinct (`[v0, v1, v2, v3, v4, v5].Nodup`) simple 6-cycle exists!
    (1- and 2-cycles are already forbidden by simple-graph irreflexivity/symmetry above.)
    Hence girth(Delta(SL(3, 2))) = 6 EXACTLY, hitting Gromov's CAT(1) threshold 6*(pi/3) = 2*pi. -/
theorem heawood_tits_building_exact_girth_six :
    -- No 3-cycles
    (∀ a b c : HeawoodVert,
      heawoodAdj a b = true → heawoodAdj b c = true → heawoodAdj c a = false) ∧
    -- No simple 4-cycles (a != c and b != d)
    (∀ a b c d : HeawoodVert,
      a ≠ c → b ≠ d →
      heawoodAdj a b = true → heawoodAdj b c = true →
      heawoodAdj c d = true → heawoodAdj d a = false) ∧
    -- No 5-cycles
    (∀ a b c d e : HeawoodVert,
      heawoodAdj a b = true → heawoodAdj b c = true →
      heawoodAdj c d = true → heawoodAdj d e = true → heawoodAdj e a = false) ∧
    -- Explicit pairwise-distinct simple 6-cycle witness
    (let v0 : HeawoodVert := ⟨0, by decide⟩
     let v1 : HeawoodVert := ⟨8, by decide⟩
     let v2 : HeawoodVert := ⟨3, by decide⟩
     let v3 : HeawoodVert := ⟨7, by decide⟩
     let v4 : HeawoodVert := ⟨1, by decide⟩
     let v5 : HeawoodVert := ⟨10, by decide⟩
     [v0, v1, v2, v3, v4, v5].Nodup ∧
     heawoodAdj v0 v1 = true ∧ heawoodAdj v1 v2 = true ∧ heawoodAdj v2 v3 = true ∧
     heawoodAdj v3 v4 = true ∧ heawoodAdj v4 v5 = true ∧ heawoodAdj v5 v0 = true) := by
  have hsym := heawood_tits_building_regular_and_euler.1
  have hbip := heawood_tits_building_regular_and_euler.2.2.1
  refine ⟨?_, ?_, ?_, by decide⟩
  · intro a b c hab hbc
    cases hca : heawoodAdj c a with
    | false => rfl
    | true =>
      have h1 := hbip a b hab
      have h2 := hbip b c hbc
      have h3 := hbip c a hca
      by_cases ha : a.val < 7
      · have hnb : ¬ (b.val < 7) := h1.1 ha
        have hc : c.val < 7 := by
          by_cases hcc : c.val < 7
          · exact hcc
          · exact absurd (h2.2 hcc) hnb
        exact False.elim ((h3.1 hc) ha)
      · have hb : b.val < 7 := by
          by_cases hbb : b.val < 7
          · exact hbb
          · exact absurd (h1.2 hbb) ha
        have hnc : ¬ (c.val < 7) := h2.1 hb
        exact False.elim (hnc (h3.2 ha))
  · intro a b c d hac hbd hab hbc hcd
    cases hda : heawoodAdj d a with
    | false => rfl
    | true =>
      have had : heawoodAdj a d = true := by rw [hsym a d]; exact hda
      have hdc : heawoodAdj d c = true := by rw [hsym d c]; exact hcd
      let common := allHeawoodVerts.filter (fun x => heawoodAdj a x && heawoodAdj x c)
      have hb_in : b ∈ common :=
        List.mem_filter.2 ⟨mem_allHeawoodVerts b, by simp [hab, hbc]⟩
      have hd_in : d ∈ common :=
        List.mem_filter.2 ⟨mem_allHeawoodVerts d, by simp [had, hdc]⟩
      have hge2 : common.length ≥ 2 := two_distinct_in_nodup_len_ge_two hb_in hd_in hbd
      have hle1 : common.length ≤ 1 := heawood_common_neighbors_le_one a c hac
      omega
  · intro a b c d e hab hbc hcd hde
    cases hea : heawoodAdj e a with
    | false => rfl
    | true =>
      have h1 := hbip a b hab
      have h2 := hbip b c hbc
      have h3 := hbip c d hcd
      have h4 := hbip d e hde
      have h5 := hbip e a hea
      by_cases ha : a.val < 7
      · have hnb : ¬ (b.val < 7) := h1.1 ha
        have hc : c.val < 7 := by
          by_cases hcc : c.val < 7
          · exact hcc
          · exact absurd (h2.2 hcc) hnb
        have hnd : ¬ (d.val < 7) := h3.1 hc
        have he : e.val < 7 := by
          by_cases hee : e.val < 7
          · exact hee
          · exact absurd (h4.2 hee) hnd
        exact False.elim ((h5.1 he) ha)
      · have hb : b.val < 7 := by
          by_cases hbb : b.val < 7
          · exact hbb
          · exact absurd (h1.2 hbb) ha
        have hnc : ¬ (c.val < 7) := h2.1 hb
        have hd : d.val < 7 := by
          by_cases hdd : d.val < 7
          · exact hdd
          · exact absurd (h3.2 hdd) hnc
        have hne : ¬ (e.val < 7) := h4.1 hd
        exact False.elim (hne (h5.2 ha))

-- =========================================================================
-- 2. Universal Affine Bruhat-Tits Tree Exact Berg-Nikolaev CAT(0) Theorem
-- =========================================================================

/-- HEADLINE THEOREM (Tier A on all 3 Nat-parameterized H-tree configurations; Tier A/C Bridge
    to any abstract metric tree / affine Bruhat-Tits tree T_{p+1} via Buneman's 4-point
    characterization):
    In ALL THREE pairings of 4 leaf legs a, b, c, d >= 0 and bridge e >= 0, the exact
    UN-SNOWFLAKED squared Berg-Nikolaev CAT(0) inequality RHS - LHS >= 0 holds unconditionally! -/
theorem tree_h_config_obeys_berg_nikolaev_cat0 (a b c d e : Nat) :
    ((a + e + c) ^ 2 + (b + e + d) ^ 2 ≤
      (a + e + d) ^ 2 + (b + e + c) ^ 2 + 2 * (a + b) * (c + d)) ∧
    ((a + c) ^ 2 + (b + d) ^ 2 ≤
      (a + e + d) ^ 2 + (b + e + c) ^ 2 + 2 * (a + e + b) * (c + e + d)) ∧
    ((a + e + c) ^ 2 + (b + e + d) ^ 2 ≤
      (a + d) ^ 2 + (b + c) ^ 2 + 2 * (a + e + b) * (c + e + d)) := by
  have h1 :
      (((a + e + d) ^ 2 + (b + e + c) ^ 2 + 2 * (a + b) * (c + d) : Nat) : Int) -
      (((a + e + c) ^ 2 + (b + e + d) ^ 2 : Nat) : Int) =
      4 * ((a : Int) * (d : Int) + (b : Int) * (c : Int)) := by
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]; grind
  have h2 :
      (((a + e + d) ^ 2 + (b + e + c) ^ 2 + 2 * (a + e + b) * (c + e + d) : Nat) : Int) -
      (((a + c) ^ 2 + (b + d) ^ 2 : Nat) : Int) =
      4 * ((e : Int) * (e : Int) + (e : Int) * ((a : Int) + (b : Int) + (c : Int) + (d : Int)) +
           (a : Int) * (d : Int) + (b : Int) * (c : Int)) := by
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]; grind
  have h3 :
      (((a + d) ^ 2 + (b + c) ^ 2 + 2 * (a + e + b) * (c + e + d) : Nat) : Int) -
      (((a + e + c) ^ 2 + (b + e + d) ^ 2 : Nat) : Int) =
      4 * ((a : Int) * (d : Int) + (b : Int) * (c : Int)) := by
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]; grind
  have had : (0 : Int) ≤ (a : Int) * (d : Int) := Int.mul_nonneg (Int.natCast_nonneg a) (Int.natCast_nonneg d)
  have hbc : (0 : Int) ≤ (b : Int) * (c : Int) := Int.mul_nonneg (Int.natCast_nonneg b) (Int.natCast_nonneg c)
  have hee : (0 : Int) ≤ (e : Int) * (e : Int) := Int.mul_nonneg (Int.natCast_nonneg e) (Int.natCast_nonneg e)
  have hes : (0 : Int) ≤ (e : Int) * ((a : Int) + (b : Int) + (c : Int) + (d : Int)) :=
    Int.mul_nonneg (Int.natCast_nonneg e) (by omega)
  exact ⟨by omega, by omega, by omega⟩

-- =========================================================================
-- 3. End-to-End Literal-Permutation Brown-Quillen Complex S_2(A_5) (Tier A!)
-- =========================================================================

/-- A permutation of {0, 1, 2, 3, 4} represented as a 5-element list `[p(0), p(1), p(2), p(3), p(4)]`. -/
abbrev Perm5 := List Nat

def p5Id : Perm5 := [0, 1, 2, 3, 4]

def p5Mul (p q : Perm5) : Perm5 :=
  q.map (fun i => p.getD i 0)

def p5IsBij (p : Perm5) : Bool :=
  p.length == 5 && [0, 1, 2, 3, 4].all (fun k => p.contains k)

def p5InvCount (p : Perm5) : Nat :=
  let pairs := [0, 1, 2, 3, 4].flatMap (fun i => [0, 1, 2, 3, 4].map (fun j => (i, j)))
  (pairs.filter (fun (i, j) => i < j && p.getD i 0 > p.getD j 0)).length

def p5IsEven (p : Perm5) : Bool :=
  p5IsBij p && (p5InvCount p % 2 == 0)

def p5IsOrder2 (p : Perm5) : Bool :=
  p != p5Id && p5Mul p p == p5Id

def p5SubgroupValid (H : List Perm5) : Bool :=
  H.all p5IsEven &&
  H.contains p5Id &&
  H.Nodup &&
  H.all (fun a => H.all (fun b => H.contains (p5Mul a b))) &&
  H.all (fun a => H.any (fun b => p5Mul a b == p5Id)) &&
  -- Every non-identity element has order 2 (so every subgroup here is an elementary 2-group!)
  H.all (fun a => a == p5Id || p5IsOrder2 a)

def p5SetSubset (H1 H2 : List Perm5) : Bool :=
  H1.all (fun a => H2.contains a)

def p5SetStrictSubset (H1 H2 : List Perm5) : Bool :=
  p5SetSubset H1 H2 && !(p5SetSubset H2 H1)

def p5SetEq (H1 H2 : List Perm5) : Bool :=
  p5SetSubset H1 H2 && p5SetSubset H2 H1

/-- Explicit list of ALL 15 involutions (double transpositions) in A_5. -/
def a5Involutions : List Perm5 :=
  [ -- Fix 0 (on {1,2,3,4})
    [0, 2, 1, 4, 3], [0, 3, 4, 1, 2], [0, 4, 3, 2, 1],
    -- Fix 1 (on {0,2,3,4})
    [2, 1, 0, 4, 3], [3, 1, 4, 0, 2], [4, 1, 3, 2, 0],
    -- Fix 2 (on {0,1,3,4})
    [1, 0, 2, 4, 3], [3, 4, 2, 0, 1], [4, 3, 2, 1, 0],
    -- Fix 3 (on {0,1,2,4})
    [1, 0, 4, 3, 2], [2, 4, 0, 3, 1], [4, 2, 1, 3, 0],
    -- Fix 4 (on {0,1,2,3})
    [1, 0, 3, 2, 4], [2, 3, 0, 1, 4], [3, 2, 1, 0, 4] ]

/-- Explicit list of ALL 5 Sylow-2 (Klein four) subgroups V_4 <= A_5. -/
def a5Sylow2Subgroups : List (List Perm5) :=
  [ [p5Id, [0, 2, 1, 4, 3], [0, 3, 4, 1, 2], [0, 4, 3, 2, 1]],
    [p5Id, [2, 1, 0, 4, 3], [3, 1, 4, 0, 2], [4, 1, 3, 2, 0]],
    [p5Id, [1, 0, 2, 4, 3], [3, 4, 2, 0, 1], [4, 3, 2, 1, 0]],
    [p5Id, [1, 0, 4, 3, 2], [2, 4, 0, 3, 1], [4, 2, 1, 3, 0]],
    [p5Id, [1, 0, 3, 2, 4], [2, 3, 0, 1, 4], [3, 2, 1, 0, 4]] ]

/-- Complete explicit list of ALL 20 non-trivial 2-subgroups of A_5:
    5 Sylow-2 V_4 subgroups + 15 cyclic C_2 subgroups! -/
def a5All2Subgroups : List (List Perm5) :=
  a5Sylow2Subgroups ++ a5Involutions.map (fun g => [p5Id, g])

/-- Helper: check all pairs of distinct indices in a list of subgroups are distinct sets. -/
def allSubgroupsPairwiseDistinct (Hs : List (List Perm5)) : Bool :=
  let idxs := List.range Hs.length
  idxs.all (fun i => idxs.all (fun j => i == j || !(p5SetEq (Hs.getD i []) (Hs.getD j []))))

/-- HEADLINE THEOREM (100% End-to-End Tier A Literal-Permutation Brown-Quillen Complex S_2(A_5)):
    Directly inside the Lean 4 kernel (zero `native_decide`, zero abstract index shortcuts):
      (1) All 20 explicit permutation lists in `a5All2Subgroups` are genuine even-permutation
          2-subgroups of A_5 (bijective, even parity, contains id, duplicate-free, closed under
          multiplication and inverse, every non-id element has order 2);
      (2) All 20 subgroups are pairwise distinct as sets (5 of order 4 + 15 of order 2);
      (3) Under LITERAL strict subset inclusion `H_1 ⊂ H_2`:
          f_0 = 20, f_1 = 15, f_2 = 0 (no strict length-2 chains H_0 ⊂ H_1 ⊂ H_2);
      (4) Euler characteristic chi(S_2(A_5)) = 20 - 15 = 5 === 1 (mod 4 = |A_5|_2)! -/
theorem s2_a5_brown_quillen_congruence :
    let Hs := a5All2Subgroups
    let f0 := Hs.length
    let f1 := Hs.foldl (fun acc H1 => acc + (Hs.filter (fun H2 => p5SetStrictSubset H1 H2)).length) 0
    let f2 := Hs.foldl (fun acc H0 =>
      acc + (Hs.filter (fun H1 => p5SetStrictSubset H0 H1)).foldl
        (fun acc2 H1 => acc2 + (Hs.filter (fun H2 => p5SetStrictSubset H1 H2)).length) 0) 0
    Hs.all p5SubgroupValid = true ∧
    allSubgroupsPairwiseDistinct Hs = true ∧
    (Hs.filter (fun H => H.length == 4)).length = 5 ∧
    (Hs.filter (fun H => H.length == 2)).length = 15 ∧
    f0 = 20 ∧ f1 = 15 ∧ f2 = 0 ∧
    ((f0 : Int) - (f1 : Int) + (f2 : Int) = 5) ∧
    (((f0 : Int) - (f1 : Int) + (f2 : Int) - 1) % 4 = 0) := by
  decide

/-- Stage IV Tier B/A Arithmetic Certificate: Quillen Homotopy Equivalence Euler & Sylow Match
    on PSL(2, 7) ~= SL(3, 2) (first-principles Python exact-F_p homology: d_1 * d_2 = 0,
    Betti = (1, 8, 0), torsion-free across p in {2,3,5,7,1000003}):
      chi(S_2(PSL(2,7))) = 77 - 231 + 147 = -7 = 14 - 21 = chi(Delta(SL(3,2))) === 1 (mod 8)! -/
theorem cert_quillen_homotopy_psl2_7_euler :
    let chi_S2 : Int := (77 : Int) - 231 + 147
    let chi_Tits : Int := (14 : Int) - 21
    chi_S2 = -7 ∧
    chi_S2 = chi_Tits ∧
    (chi_S2 - 1) % 8 = 0 ∧
    (1 : Int) - 8 + 0 = chi_S2 := by
  decide

end COTG
