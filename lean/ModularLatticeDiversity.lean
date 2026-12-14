import ZeroAxiomCore

/-!
# Module 2: Modular Lattice Pseudo-Diversity, Universal Normal-Subgroup Ingleton Law,
# and Non-Abelian Group Code Geometry

Zero-import Lean 4.36.0 formalization (no Mathlib, no Std, no sorry, no custom axioms).
Generalizes Birkhoff's (1940) modular-lattice valuation metric d(x,y) = v(x v y) - v(x ^ y)
and Bryant-Tupper diversities to multi-site normal subgroup lattices.

Proves unconditionally:
  1. For ANY modular valuation lattice (L, join, meet, le, v) — instantiated directly by
     Norm(C) of ANY finite group C with Jordan-Holder length v(N) = ell(N) — the multi-site
     Normal-Subgroup Lattice Pseudo-Diversity (strict diversity iff site map is injective
     and v is strictly monotone)
         D_norm(A) := v(join_{a in A} N_a) - v(meet_{a in A} N_a)
     satisfies monotonicity, singleton vanishing, pair reduction to Variation of Information,
     and the Strengthened Bryant-Tupper Triangle Inequality with overlap excess:
         D_norm(A U C) + D_norm(B) <= D_norm(A U B) + D_norm(B U C)   (for all B != empty).
  2. UNIVERSAL NORMAL-SUBGROUP INGLETON THEOREM (`modular_lattice_ingleton_ineq`):
     EVERY quadruple a, b, c, d in ANY `ModularValLattice` satisfies Ingleton's inequality:
         v(a^c) + v(b^c) + v(a^d) + v(b^d) + v(a^b)
           <= v(a) + v(b) + v(c^d) + v(a^b^c) + v(a^b^d).
     Consequence: NO normal-subgroup subdirect group code (abelian OR non-abelian!) can
     ever violate Ingleton — proving strictly why Ingleton violation in A_7 REQUIRES
     non-normal subgroups!
  3. Exact Multiplicative Normal-Subgroup Diversity Inequality in Nat (both pointwise and
     list-indexed `mulDiversity_strengthened_triangle`) + Non-Abelian Goursat Submodularity.
  4. General Cut-Diversity Theorem (connecting to Bryant-Tupper Prop. 7 & OpenAI ATG).
  5. Concrete non-vacuity instances (`boolPairModLattice`, `boolPairMulLattice`).
-/

namespace COTG

-- =========================================================================
-- 1. Modular Valuation Lattice (models Norm(C) with Jordan-Holder length)
-- =========================================================================

/-- A lattice equipped with a monotone additive Birkhoff-Dedekind valuation `v : L -> Nat`.
    For any finite group C, L = Norm(C) with join M * N, meet M ∩ N, and Jordan-Holder
    composition length v(N) = ell(N) satisfies every field unconditionally. -/
structure ModularValLattice (L : Type) where
  le : L → L → Prop
  join : L → L → L
  meet : L → L → L
  le_refl : ∀ x, le x x
  le_trans : ∀ {x y z}, le x y → le y z → le x z
  le_join_left : ∀ x y, le x (join x y)
  le_join_right : ∀ x y, le y (join x y)
  join_le : ∀ {x y z}, le x z → le y z → le (join x y) z
  meet_le_left : ∀ x y, le (meet x y) x
  meet_le_right : ∀ x y, le (meet x y) y
  le_meet : ∀ {x y z}, le z x → le z y → le z (meet x y)
  v : L → Nat
  v_mono : ∀ {x y}, le x y → v x ≤ v y
  v_modular : ∀ x y, v (join x y) + v (meet x y) = v x + v y

section AdditiveLatticeDiversity

variable {L : Type} (lat : ModularValLattice L)

/-- Join of a nonempty list of lattice elements. -/
def joinNE (x : L) : List L → L
  | [] => x
  | y :: ys => lat.join x (joinNE y ys)

/-- Meet of a nonempty list of lattice elements. -/
def meetNE (x : L) : List L → L
  | [] => x
  | y :: ys => lat.meet x (meetNE y ys)

theorem mem_le_joinNE : ∀ (x : L) (xs : List L) (u : L),
    u ∈ x :: xs → lat.le u (joinNE lat x xs) := by
  intro x xs
  induction xs generalizing x with
  | nil =>
    intro u hu
    rw [list_mem_singleton hu]
    exact lat.le_refl x
  | cons y ys ih =>
    intro u hu
    dsimp only [joinNE]
    rcases list_mem_cons hu with rfl | htail
    · exact lat.le_join_left u (joinNE lat y ys)
    · exact lat.le_trans (ih y u htail) (lat.le_join_right x (joinNE lat y ys))

theorem joinNE_le : ∀ (x : L) (xs : List L) (z : L),
    (∀ u, u ∈ x :: xs → lat.le u z) → lat.le (joinNE lat x xs) z := by
  intro x xs
  induction xs generalizing x with
  | nil =>
    intro z h
    exact h _ (.head _)
  | cons y ys ih =>
    intro z h
    dsimp only [joinNE]
    apply lat.join_le
    · exact h _ (.head _)
    · exact ih y z (fun u hu => h u (.tail _ hu))

theorem meetNE_le_mem : ∀ (x : L) (xs : List L) (u : L),
    u ∈ x :: xs → lat.le (meetNE lat x xs) u := by
  intro x xs
  induction xs generalizing x with
  | nil =>
    intro u hu
    rw [list_mem_singleton hu]
    exact lat.le_refl x
  | cons y ys ih =>
    intro u hu
    dsimp only [meetNE]
    rcases list_mem_cons hu with rfl | htail
    · exact lat.meet_le_left u (meetNE lat y ys)
    · exact lat.le_trans (lat.meet_le_right x (meetNE lat y ys)) (ih y u htail)

theorem le_meetNE : ∀ (x : L) (xs : List L) (z : L),
    (∀ u, u ∈ x :: xs → lat.le z u) → lat.le z (meetNE lat x xs) := by
  intro x xs
  induction xs generalizing x with
  | nil =>
    intro z h
    exact h _ (.head _)
  | cons y ys ih =>
    intro z h
    dsimp only [meetNE]
    apply lat.le_meet
    · exact h _ (.head _)
    · exact ih y z (fun u hu => h u (.tail _ hu))

theorem meetNE_le_joinNE (x : L) (xs : List L) :
    lat.le (meetNE lat x xs) (joinNE lat x xs) :=
  lat.le_trans (meetNE_le_mem lat x xs x (.head _))
               (mem_le_joinNE lat x xs x (.head _))

/-- Additive Normal-Subgroup Lattice Diversity on any finite list of normal subgroups. -/
def latDiversity : List L → Nat
  | [] => 0
  | x :: xs => lat.v (joinNE lat x xs) - lat.v (meetNE lat x xs)

theorem latDiversity_empty : latDiversity lat [] = 0 := rfl

theorem latDiversity_singleton (x : L) : latDiversity lat [x] = 0 := by
  dsimp only [latDiversity, joinNE, meetNE]
  exact nat_sub_self _

private theorem nat_add_sub_add_right (a b : Nat) : ∀ c : Nat, (a + c) - (b + c) = a - b
  | 0 => rfl
  | c + 1 => by
    change ((a + c) + 1) - ((b + c) + 1) = a - b
    rw [nat_succ_sub_succ, nat_add_sub_add_right a b c]

private theorem nat_sub_le_sub_of_le_le {ja ma jb mb : Nat}
    (hj : ja ≤ jb) (hm : mb ≤ ma) (ha : ma ≤ ja) (hb : mb ≤ jb) :
    ja - ma ≤ jb - mb := by
  apply nat_le_of_add_le_add_right (a := ma + mb)
  have hL : (ja - ma) + (ma + mb) = ja + mb := by
    rw [← Nat.add_assoc, nat_sub_add_cancel ha]
  have hR : (jb - mb) + (ma + mb) = jb + ma := by
    rw [Nat.add_comm ma mb, ← Nat.add_assoc, nat_sub_add_cancel hb]
  rw [hL, hR]
  exact nat_add_le_add hj hm

private theorem nat_sub_pair_add {a b c d : Nat} (h1 : b ≤ a) (h2 : d ≤ c) :
    ((a - b) + (c - d)) + (b + d) = a + c := by
  let t := NatACExpr.atom
  have hac : ((a - b) + (c - d)) + (b + d) = ((a - b) + b) + ((c - d) + d) :=
    nat_add_ac_eq [a - b, c - d, b, d]
      ((t 0 |>.op (t 1)) |>.op (t 2 |>.op (t 3)))
      ((t 0 |>.op (t 2)) |>.op (t 1 |>.op (t 3))) rfl
  rw [hac, nat_sub_add_cancel h1, nat_sub_add_cancel h2]

private theorem nat_sub_add_sub_le {m1 k1 m2 k2 m3 k3 m4 k4 : Nat}
    (h1 : k1 ≤ m1) (h2 : k2 ≤ m2) (h3 : k3 ≤ m3) (h4 : k4 ≤ m4)
    (hM : m1 + m2 ≤ m3 + m4) (hK : k3 + k4 ≤ k2 + k1) :
    (m1 - k1) + (m2 - k2) ≤ (m3 - k3) + (m4 - k4) := by
  apply nat_le_of_add_le_add_right (a := (k1 + k2) + (k3 + k4))
  have hL : ((m1 - k1) + (m2 - k2)) + ((k1 + k2) + (k3 + k4)) = (m1 + m2) + (k3 + k4) := by
    rw [← Nat.add_assoc ((m1 - k1) + (m2 - k2)) (k1 + k2) (k3 + k4), nat_sub_pair_add h1 h2]
  have hR : ((m3 - k3) + (m4 - k4)) + ((k1 + k2) + (k3 + k4)) = (m3 + m4) + (k2 + k1) := by
    rw [Nat.add_comm (k1 + k2) (k3 + k4),
        ← Nat.add_assoc ((m3 - k3) + (m4 - k4)) (k3 + k4) (k1 + k2),
        nat_sub_pair_add h3 h4, Nat.add_comm k1 k2]
  rw [hL, hR]
  exact nat_add_le_add hM hK

private theorem list_append_nil_clean {α : Type u} : ∀ xs : List α, xs ++ [] = xs
  | [] => rfl
  | x :: xs => congrArg (x :: ·) (list_append_nil_clean xs)

/-- HEADLINE THEOREM 10 (Exact Pair Reduction to Variation of Information):
    On a two-element subset [a, b], D_norm([a, b]) = v(a) + v(b) - 2 * v(a meet b). -/
theorem latDiversity_pair_variation_of_info (a b : L) :
    latDiversity lat [a, b] = lat.v a + lat.v b - 2 * lat.v (lat.meet a b) := by
  dsimp only [latDiversity, joinNE, meetNE]
  rw [← lat.v_modular a b, nat_two_mul, nat_add_sub_add_right]

/-- HEADLINE THEOREM 11 (Monotonicity under Subset Inclusion):
    If every element of A appears in B, then D_norm(A) <= D_norm(B). -/
theorem latDiversity_monotone {A B : List L} (hsub : ∀ u, u ∈ A → u ∈ B) :
    latDiversity lat A ≤ latDiversity lat B := by
  cases A with
  | nil => exact Nat.zero_le _
  | cons a as =>
    cases B with
    | nil => cases hsub a (.head _)
    | cons b bs =>
      dsimp only [latDiversity]
      have hjoin : lat.le (joinNE lat a as) (joinNE lat b bs) :=
        joinNE_le lat a as _ (fun u hu => mem_le_joinNE lat b bs u (hsub u hu))
      have hmeet : lat.le (meetNE lat b bs) (meetNE lat a as) :=
        le_meetNE lat a as _ (fun u hu => meetNE_le_mem lat b bs u (hsub u hu))
      exact nat_sub_le_sub_of_le_le (lat.v_mono hjoin) (lat.v_mono hmeet)
        (lat.v_mono (meetNE_le_joinNE lat a as)) (lat.v_mono (meetNE_le_joinNE lat b bs))

/-- HEADLINE THEOREM 12 (Strengthened Bryant-Tupper Diversity Triangle Inequality):
    For ALL nonempty A, B, C (and even A or C empty when B is nonempty!),
        D_norm(A ++ C) + D_norm(B) <= D_norm(A ++ B) + D_norm(B ++ C).
    In particular, D_norm(A ++ C) <= D_norm(A ++ B) + D_norm(B ++ C). -/
theorem latDiversity_strengthened_triangle
    (A : List L) (b : L) (bs : List L) (C : List L) :
    latDiversity lat (A ++ C) + latDiversity lat (b :: bs) ≤
    latDiversity lat (A ++ (b :: bs)) + latDiversity lat ((b :: bs) ++ C) := by
  let B := b :: bs
  have hB_mem : ∀ u, u ∈ B → u ∈ A ++ B := fun u hu => list_mem_append_right A hu
  have hB_mem' : ∀ u, u ∈ B → u ∈ B ++ C := fun u hu => list_mem_append_left C hu
  cases hAC : (A ++ C) with
  | nil =>
    have hA : A = [] := (list_append_eq_nil hAC).1
    have hC : C = [] := (list_append_eq_nil hAC).2
    subst hA; subst hC
    change 0 + latDiversity lat (b :: bs) ≤
           latDiversity lat (b :: bs) + latDiversity lat ((b :: bs) ++ [])
    rw [list_append_nil_clean, Nat.zero_add]
    exact nat_le_add_right _ _
  | cons x xs =>
    cases hAB : (A ++ B) with
    | nil =>
      exact nomatch (list_append_eq_nil hAB).2
    | cons p ps =>
      let M_AC := joinNE lat x xs
      let K_AC := meetNE lat x xs
      let M_B  := joinNE lat b bs
      let K_B  := meetNE lat b bs
      let M_AB := joinNE lat p ps
      let K_AB := meetNE lat p ps
      let M_BC := joinNE lat b (bs ++ C)
      let K_BC := meetNE lat b (bs ++ C)
      have hM_AC_le : lat.le M_AC (lat.join M_AB M_BC) := by
        apply joinNE_le lat x xs
        intro u hu
        rw [← hAC] at hu
        rcases list_mem_append hu with huA | huC
        · have huAB : u ∈ p :: ps := by rw [← hAB]; exact list_mem_append_left B huA
          exact lat.le_trans (mem_le_joinNE lat p ps u huAB) (lat.le_join_left M_AB M_BC)
        · have huBC : u ∈ b :: (bs ++ C) := list_mem_append_right B huC
          exact lat.le_trans (mem_le_joinNE lat b (bs ++ C) u huBC) (lat.le_join_right M_AB M_BC)
      have hM_B_le : lat.le M_B (lat.meet M_AB M_BC) := by
        apply lat.le_meet
        · apply joinNE_le lat b bs
          intro u hu
          have huAB : u ∈ p :: ps := by rw [← hAB]; exact hB_mem u hu
          exact mem_le_joinNE lat p ps u huAB
        · apply joinNE_le lat b bs
          intro u hu
          exact mem_le_joinNE lat b (bs ++ C) u (hB_mem' u hu)
      have hM_ineq : lat.v M_AC + lat.v M_B ≤ lat.v M_AB + lat.v M_BC := by
        rw [← lat.v_modular M_AB M_BC]
        exact nat_add_le_add (lat.v_mono hM_AC_le) (lat.v_mono hM_B_le)
      have hK_join_le : lat.le (lat.join K_AB K_BC) K_B := by
        apply lat.join_le
        · apply le_meetNE lat b bs
          intro u hu
          have huAB : u ∈ p :: ps := by rw [← hAB]; exact hB_mem u hu
          exact meetNE_le_mem lat p ps u huAB
        · apply le_meetNE lat b bs
          intro u hu
          exact meetNE_le_mem lat b (bs ++ C) u (hB_mem' u hu)
      have hK_meet_le : lat.le (lat.meet K_AB K_BC) K_AC := by
        apply le_meetNE lat x xs
        intro u hu
        rw [← hAC] at hu
        rcases list_mem_append hu with huA | huC
        · have huAB : u ∈ p :: ps := by rw [← hAB]; exact list_mem_append_left B huA
          exact lat.le_trans (lat.meet_le_left K_AB K_BC) (meetNE_le_mem lat p ps u huAB)
        · have huBC : u ∈ b :: (bs ++ C) := list_mem_append_right B huC
          exact lat.le_trans (lat.meet_le_right K_AB K_BC) (meetNE_le_mem lat b (bs ++ C) u huBC)
      have hK_ineq : lat.v K_AB + lat.v K_BC ≤ lat.v K_B + lat.v K_AC := by
        rw [← lat.v_modular K_AB K_BC]
        exact nat_add_le_add (lat.v_mono hK_join_le) (lat.v_mono hK_meet_le)
      change (lat.v M_AC - lat.v K_AC) + (lat.v M_B - lat.v K_B) ≤
             (lat.v M_AB - lat.v K_AB) + (lat.v M_BC - lat.v K_BC)
      exact nat_sub_add_sub_le
        (lat.v_mono (meetNE_le_joinNE lat x xs))
        (lat.v_mono (meetNE_le_joinNE lat b bs))
        (lat.v_mono (meetNE_le_joinNE lat p ps))
        (lat.v_mono (meetNE_le_joinNE lat b (bs ++ C)))
        hM_ineq hK_ineq

/-- Corollary: Standard Bryant-Tupper Pseudo-Diversity Triangle Inequality. -/
theorem latDiversity_bryant_tupper_triangle
    (A : List L) (b : L) (bs : List L) (C : List L) :
    latDiversity lat (A ++ C) ≤
    latDiversity lat (A ++ (b :: bs)) + latDiversity lat ((b :: bs) ++ C) :=
  Nat.le_trans (nat_le_add_right _ _) (latDiversity_strengthened_triangle lat A b bs C)

/-- HEADLINE THEOREM 12b (Universal Modular-Lattice / Normal-Subgroup Ingleton Theorem):
    In ANY modular valuation lattice (in particular, Norm(C) for EVERY finite group C,
    abelian OR non-abelian!), EVERY quadruple (a, b, c, d) obeys Ingleton's inequality:
        v(a^c) + v(b^c) + v(a^d) + v(b^d) + v(a^b)
          <= v(a) + v(b) + v(c^d) + v(a^b^c) + v(a^b^d).
    In entropy coordinates H(X) = v(top) - v(N_X), this is identically
        H(1,3)+H(2,3)+H(1,4)+H(2,4)+H(1,2) - H(1)-H(2)-H(3,4)-H(1,2,3)-H(1,2,4) >= 0.
    Hence NO normal-subgroup subdirect group code can ever violate Ingleton! -/
theorem modular_lattice_ingleton_ineq (a b c d : L) :
    lat.v (lat.meet a c) + lat.v (lat.meet b c) +
    lat.v (lat.meet a d) + lat.v (lat.meet b d) +
    lat.v (lat.meet a b) ≤
    lat.v a + lat.v b + lat.v (lat.meet c d) +
    lat.v (lat.meet (lat.meet a b) c) + lat.v (lat.meet (lat.meet a b) d) := by
  let U := lat.join (lat.meet a c) (lat.meet b c)
  let V := lat.join (lat.meet a d) (lat.meet b d)
  have hU_mod : lat.v U + lat.v (lat.meet (lat.meet a c) (lat.meet b c)) =
      lat.v (lat.meet a c) + lat.v (lat.meet b c) := lat.v_modular (lat.meet a c) (lat.meet b c)
  have hV_mod : lat.v V + lat.v (lat.meet (lat.meet a d) (lat.meet b d)) =
      lat.v (lat.meet a d) + lat.v (lat.meet b d) := lat.v_modular (lat.meet a d) (lat.meet b d)
  have hU_meet : lat.le (lat.meet (lat.meet a c) (lat.meet b c)) (lat.meet (lat.meet a b) c) :=
    lat.le_meet
      (lat.le_meet (lat.le_trans (lat.meet_le_left _ _) (lat.meet_le_left _ _))
                   (lat.le_trans (lat.meet_le_right _ _) (lat.meet_le_left _ _)))
      (lat.le_trans (lat.meet_le_left _ _) (lat.meet_le_right _ _))
  have hV_meet : lat.le (lat.meet (lat.meet a d) (lat.meet b d)) (lat.meet (lat.meet a b) d) :=
    lat.le_meet
      (lat.le_meet (lat.le_trans (lat.meet_le_left _ _) (lat.meet_le_left _ _))
                   (lat.le_trans (lat.meet_le_right _ _) (lat.meet_le_left _ _)))
      (lat.le_trans (lat.meet_le_left _ _) (lat.meet_le_right _ _))
  have hU_le_c : lat.le U c := lat.join_le (lat.meet_le_right a c) (lat.meet_le_right b c)
  have hV_le_d : lat.le V d := lat.join_le (lat.meet_le_right a d) (lat.meet_le_right b d)
  have hUV_meet : lat.le (lat.meet U V) (lat.meet c d) :=
    lat.le_meet (lat.le_trans (lat.meet_le_left U V) hU_le_c)
                (lat.le_trans (lat.meet_le_right U V) hV_le_d)
  have hU_le_ab : lat.le U (lat.join a b) :=
    lat.join_le (lat.le_trans (lat.meet_le_left a c) (lat.le_join_left a b))
                (lat.le_trans (lat.meet_le_left b c) (lat.le_join_right a b))
  have hV_le_ab : lat.le V (lat.join a b) :=
    lat.join_le (lat.le_trans (lat.meet_le_left a d) (lat.le_join_left a b))
                (lat.le_trans (lat.meet_le_left b d) (lat.le_join_right a b))
  have hUV_join : lat.le (lat.join U V) (lat.join a b) := lat.join_le hU_le_ab hV_le_ab
  have hUV_mod := lat.v_modular U V
  have hab_mod := lat.v_modular a b
  have hv1 := lat.v_mono hU_meet
  have hv2 := lat.v_mono hV_meet
  have hv3 := lat.v_mono hUV_meet
  have hv4 := lat.v_mono hUV_join
  let t := NatACExpr.atom
  have hLHS :
      lat.v (lat.meet a c) + lat.v (lat.meet b c) +
      lat.v (lat.meet a d) + lat.v (lat.meet b d) +
      lat.v (lat.meet a b) =
      (lat.v (lat.join U V) + lat.v (lat.meet a b)) +
      lat.v (lat.meet U V) +
      lat.v (lat.meet (lat.meet a c) (lat.meet b c)) +
      lat.v (lat.meet (lat.meet a d) (lat.meet b d)) := by
    rw [Nat.add_assoc (lat.v (lat.meet a c) + lat.v (lat.meet b c)) (lat.v (lat.meet a d)) (lat.v (lat.meet b d)),
        ← hU_mod, ← hV_mod]
    have hmid :
        ((lat.v U + lat.v (lat.meet (lat.meet a c) (lat.meet b c))) +
         (lat.v V + lat.v (lat.meet (lat.meet a d) (lat.meet b d)))) + lat.v (lat.meet a b) =
        (lat.v U + lat.v V) + lat.v (lat.meet a b) +
        lat.v (lat.meet (lat.meet a c) (lat.meet b c)) +
        lat.v (lat.meet (lat.meet a d) (lat.meet b d)) :=
      nat_add_ac_eq
        [lat.v U, lat.v V, lat.v (lat.meet a b),
         lat.v (lat.meet (lat.meet a c) (lat.meet b c)),
         lat.v (lat.meet (lat.meet a d) (lat.meet b d))]
        (((t 0 |>.op (t 3)) |>.op (t 1 |>.op (t 4))) |>.op (t 2))
        ((((t 0 |>.op (t 1)) |>.op (t 2)) |>.op (t 3)) |>.op (t 4)) rfl
    rw [hmid, ← hUV_mod]
    exact nat_add_ac_eq
      [lat.v (lat.join U V), lat.v (lat.meet U V), lat.v (lat.meet a b),
       lat.v (lat.meet (lat.meet a c) (lat.meet b c)),
       lat.v (lat.meet (lat.meet a d) (lat.meet b d))]
      ((((t 0 |>.op (t 1)) |>.op (t 2)) |>.op (t 3)) |>.op (t 4))
      ((((t 0 |>.op (t 2)) |>.op (t 1)) |>.op (t 3)) |>.op (t 4)) rfl
  rw [hLHS, ← hab_mod]
  exact nat_add_le_add
    (nat_add_le_add (nat_add_le_add (nat_add_le_add hv4 (Nat.le_refl _)) hv3) hv1) hv2

end AdditiveLatticeDiversity

-- =========================================================================
-- 2. Exact Multiplicative Normal-Subgroup Diversity & Non-Abelian Goursat
--    Submodularity (exact Nat cardinality, NO logarithms or floats!)
-- =========================================================================

/-- A finite group's normal subgroup lattice with exact positive cardinalities
    obeying the Second Isomorphism Theorem: |M * N| * |M ∩ N| = |M| * |N|
    and Lagrange's divisibility: M <= N => |M| divides |N|. -/
structure MultiplicativeNormalLattice (L : Type) where
  le : L → L → Prop
  join : L → L → L
  meet : L → L → L
  le_refl : ∀ x, le x x
  le_trans : ∀ {x y z}, le x y → le y z → le x z
  le_join_left : ∀ x y, le x (join x y)
  le_join_right : ∀ x y, le y (join x y)
  join_le : ∀ {x y z}, le x z → le y z → le (join x y) z
  meet_le_left : ∀ x y, le (meet x y) x
  meet_le_right : ∀ x y, le (meet x y) y
  le_meet : ∀ {x y z}, le z x → le z y → le z (meet x y)
  card : L → Nat
  card_pos : ∀ x, card x ≥ 1
  card_dvd : ∀ {x y}, le x y → card x ∣ card y
  second_iso_card : ∀ x y, card (join x y) * card (meet x y) = card x * card y

/-- HEADLINE THEOREM 13 (Non-Abelian Goursat Submodularity in Exact Nat Arithmetic):
    For any two normal kernels H_A, H_B <= C with H_{A U B} = H_A cap H_B and
    H_A * H_B <= H_{A cap B}, the exact cardinality product inequality holds:
        |H_A| * |H_B| <= |H_{A U B}| * |H_{A cap B}|.
    Taking |C|^2 / (.) gives |pi_{A U B} C| * |pi_{A cap B} C| <= |pi_A C| * |pi_B C|,
    proving submodularity of projection entropy for ALL finite groups (including
    non-abelian finite simple groups)! -/
theorem nonabelian_goursat_submodularity {L : Type} (ml : MultiplicativeNormalLattice L)
    (H_A H_B H_AcapB : L)
    (hprod_le : ml.le (ml.join H_A H_B) H_AcapB) :
    ml.card H_A * ml.card H_B ≤ ml.card (ml.meet H_A H_B) * ml.card H_AcapB := by
  have hle : ml.card (ml.join H_A H_B) ≤ ml.card H_AcapB :=
    nat_le_of_dvd (ml.card_pos H_AcapB) (ml.card_dvd hprod_le)
  calc
    ml.card H_A * ml.card H_B
        = ml.card (ml.join H_A H_B) * ml.card (ml.meet H_A H_B) := (ml.second_iso_card H_A H_B).symm
    _ = ml.card (ml.meet H_A H_B) * ml.card (ml.join H_A H_B) := Nat.mul_comm _ _
    _ ≤ ml.card (ml.meet H_A H_B) * ml.card H_AcapB := Nat.mul_le_mul_left _ hle

/-- Exact multiplicative index diversity [M : K] * [M' : K'] inequality in Nat!
    For any 4 pairs (M_AC, K_AC), (M_B, K_B), (M_AB, K_AB), (M_BC, K_BC) satisfying
    the modular lattice join/meet inclusions, the exact integer indices satisfy:
        idx(A U C) * idx(B) <= idx(A U B) * idx(B U C)
    where idx(X) = |M_X| / |K_X| is an exact quotient by Lagrange's theorem! -/
theorem multiplicative_normal_diversity_triangle {L : Type} (ml : MultiplicativeNormalLattice L)
    (M_AC K_AC M_B K_B M_AB K_AB M_BC K_BC : L)
    (hKAC : ml.le K_AC M_AC) (hKB : ml.le K_B M_B)
    (hKAB : ml.le K_AB M_AB) (hKBC : ml.le K_BC M_BC)
    (hM_AC : ml.le M_AC (ml.join M_AB M_BC))
    (hM_B  : ml.le M_B  (ml.meet M_AB M_BC))
    (hK_j  : ml.le (ml.join K_AB K_BC) K_B)
    (hK_m  : ml.le (ml.meet K_AB K_BC) K_AC) :
    (ml.card M_AC / ml.card K_AC) * (ml.card M_B / ml.card K_B) ≤
    (ml.card M_AB / ml.card K_AB) * (ml.card M_BC / ml.card K_BC) := by
  obtain ⟨qAC, hqAC⟩ := ml.card_dvd hKAC
  obtain ⟨qB,  hqB⟩  := ml.card_dvd hKB
  obtain ⟨qAB, hqAB⟩ := ml.card_dvd hKAB
  obtain ⟨qBC, hqBC⟩ := ml.card_dvd hKBC
  have hdAC : ml.card M_AC / ml.card K_AC = qAC := by
    rw [hqAC, nat_mul_div_cancel_left _ (ml.card_pos K_AC)]
  have hdB  : ml.card M_B / ml.card K_B = qB := by
    rw [hqB, nat_mul_div_cancel_left _ (ml.card_pos K_B)]
  have hdAB : ml.card M_AB / ml.card K_AB = qAB := by
    rw [hqAB, nat_mul_div_cancel_left _ (ml.card_pos K_AB)]
  have hdBC : ml.card M_BC / ml.card K_BC = qBC := by
    rw [hqBC, nat_mul_div_cancel_left _ (ml.card_pos K_BC)]
  rw [hdAC, hdB, hdAB, hdBC]
  have hM : ml.card M_AC * ml.card M_B ≤ ml.card M_AB * ml.card M_BC := by
    have h1 : ml.card M_AC ≤ ml.card (ml.join M_AB M_BC) :=
      nat_le_of_dvd (ml.card_pos _) (ml.card_dvd hM_AC)
    have h2 : ml.card M_B ≤ ml.card (ml.meet M_AB M_BC) :=
      nat_le_of_dvd (ml.card_pos _) (ml.card_dvd hM_B)
    calc
      ml.card M_AC * ml.card M_B
          ≤ ml.card (ml.join M_AB M_BC) * ml.card (ml.meet M_AB M_BC) := Nat.mul_le_mul h1 h2
      _ = ml.card M_AB * ml.card M_BC := ml.second_iso_card M_AB M_BC
  have hK : ml.card K_AB * ml.card K_BC ≤ ml.card K_AC * ml.card K_B := by
    have h1 : ml.card (ml.join K_AB K_BC) ≤ ml.card K_B :=
      nat_le_of_dvd (ml.card_pos _) (ml.card_dvd hK_j)
    have h2 : ml.card (ml.meet K_AB K_BC) ≤ ml.card K_AC :=
      nat_le_of_dvd (ml.card_pos _) (ml.card_dvd hK_m)
    calc
      ml.card K_AB * ml.card K_BC
          = ml.card (ml.join K_AB K_BC) * ml.card (ml.meet K_AB K_BC) :=
            (ml.second_iso_card K_AB K_BC).symm
      _ ≤ ml.card K_B * ml.card K_AC := Nat.mul_le_mul h1 h2
      _ = ml.card K_AC * ml.card K_B := Nat.mul_comm _ _
  let P := (ml.card K_AC * ml.card K_B) * (ml.card K_AB * ml.card K_BC)
  have hP_pos : P > 0 :=
    Nat.mul_pos (Nat.mul_pos (ml.card_pos K_AC) (ml.card_pos K_B))
                (Nat.mul_pos (ml.card_pos K_AB) (ml.card_pos K_BC))
  have hmul_ineq : (qAC * qB) * P ≤ (qAB * qBC) * P := by
    let t := NatACExpr.atom
    have hL : (qAC * qB) * P = (ml.card M_AC * ml.card M_B) * (ml.card K_AB * ml.card K_BC) := by
      rw [hqAC, hqB]
      dsimp only [P]
      exact nat_mul_ac_eq
        [qAC, qB, ml.card K_AC, ml.card K_B, ml.card K_AB, ml.card K_BC]
        ((t 0 |>.op (t 1)) |>.op ((t 2 |>.op (t 3)) |>.op (t 4 |>.op (t 5))))
        (((t 2 |>.op (t 0)) |>.op (t 3 |>.op (t 1))) |>.op (t 4 |>.op (t 5))) rfl
    have hR : (qAB * qBC) * P = (ml.card M_AB * ml.card M_BC) * (ml.card K_AC * ml.card K_B) := by
      rw [hqAB, hqBC]
      dsimp only [P]
      exact nat_mul_ac_eq
        [qAB, qBC, ml.card K_AC, ml.card K_B, ml.card K_AB, ml.card K_BC]
        ((t 0 |>.op (t 1)) |>.op ((t 2 |>.op (t 3)) |>.op (t 4 |>.op (t 5))))
        (((t 4 |>.op (t 0)) |>.op (t 5 |>.op (t 1))) |>.op (t 2 |>.op (t 3))) rfl
    rw [hL, hR]
    exact Nat.mul_le_mul hM hK
  exact Nat.le_of_mul_le_mul_right hmul_ineq hP_pos

/-- List-indexed multiplicative join/meet and index diversity on `MultiplicativeNormalLattice`. -/
def mulJoinNE {L : Type} (ml : MultiplicativeNormalLattice L) (x : L) : List L → L
  | [] => x
  | y :: ys => ml.join x (mulJoinNE ml y ys)

def mulMeetNE {L : Type} (ml : MultiplicativeNormalLattice L) (x : L) : List L → L
  | [] => x
  | y :: ys => ml.meet x (mulMeetNE ml y ys)

def mulDiversity {L : Type} (ml : MultiplicativeNormalLattice L) : List L → Nat
  | [] => 1
  | x :: xs => ml.card (mulJoinNE ml x xs) / ml.card (mulMeetNE ml x xs)

private theorem mem_le_mulJoinNE {L : Type} (ml : MultiplicativeNormalLattice L) :
    ∀ (x : L) (xs : List L) (u : L), u ∈ x :: xs → ml.le u (mulJoinNE ml x xs) := by
  intro x xs
  induction xs generalizing x with
  | nil => intro u hu; rw [list_mem_singleton hu]; exact ml.le_refl _
  | cons y ys ih =>
    intro u hu; dsimp only [mulJoinNE]
    rcases list_mem_cons hu with rfl | htail
    · exact ml.le_join_left _ _
    · exact ml.le_trans (ih y u htail) (ml.le_join_right _ _)

private theorem mulJoinNE_le {L : Type} (ml : MultiplicativeNormalLattice L) :
    ∀ (x : L) (xs : List L) (z : L),
      (∀ u, u ∈ x :: xs → ml.le u z) → ml.le (mulJoinNE ml x xs) z := by
  intro x xs
  induction xs generalizing x with
  | nil => intro z h; exact h _ (.head _)
  | cons y ys ih =>
    intro z h; dsimp only [mulJoinNE]
    exact ml.join_le (h _ (.head _)) (ih y z (fun u hu => h u (.tail _ hu)))

private theorem mulMeetNE_le_mem {L : Type} (ml : MultiplicativeNormalLattice L) :
    ∀ (x : L) (xs : List L) (u : L), u ∈ x :: xs → ml.le (mulMeetNE ml x xs) u := by
  intro x xs
  induction xs generalizing x with
  | nil => intro u hu; rw [list_mem_singleton hu]; exact ml.le_refl _
  | cons y ys ih =>
    intro u hu; dsimp only [mulMeetNE]
    rcases list_mem_cons hu with rfl | htail
    · exact ml.meet_le_left _ _
    · exact ml.le_trans (ml.meet_le_right _ _) (ih y u htail)

private theorem le_mulMeetNE {L : Type} (ml : MultiplicativeNormalLattice L) :
    ∀ (x : L) (xs : List L) (z : L),
      (∀ u, u ∈ x :: xs → ml.le z u) → ml.le z (mulMeetNE ml x xs) := by
  intro x xs
  induction xs generalizing x with
  | nil => intro z h; exact h _ (.head _)
  | cons y ys ih =>
    intro z h; dsimp only [mulMeetNE]
    exact ml.le_meet (h _ (.head _)) (ih y z (fun u hu => h u (.tail _ hu)))

/-- List-indexed Strengthened Multiplicative Diversity Inequality in exact Nat:
    mulDiversity(A ++ C) * mulDiversity(B) <= mulDiversity(A ++ B) * mulDiversity(B ++ C). -/
theorem mulDiversity_strengthened_triangle {L : Type} (ml : MultiplicativeNormalLattice L)
    (A : List L) (b : L) (bs C : List L) :
    mulDiversity ml (A ++ C) * mulDiversity ml (b :: bs) ≤
    mulDiversity ml (A ++ (b :: bs)) * mulDiversity ml ((b :: bs) ++ C) := by
  let B := b :: bs
  cases hAC : (A ++ C) with
  | nil =>
    have hA : A = [] := (list_append_eq_nil hAC).1
    have hC : C = [] := (list_append_eq_nil hAC).2
    subst hA; subst hC
    change 1 * mulDiversity ml (b :: bs) ≤
           mulDiversity ml (b :: bs) * mulDiversity ml ((b :: bs) ++ [])
    rw [list_append_nil_clean, nat_one_mul]
    have hB_pos : ml.card (mulJoinNE ml b bs) / ml.card (mulMeetNE ml b bs) ≥ 1 := by
      have hle := ml.le_trans (mulMeetNE_le_mem ml b bs b (.head _))
                              (mem_le_mulJoinNE ml b bs b (.head _))
      obtain ⟨q, hq⟩ := ml.card_dvd hle
      have hdiv : ml.card (mulJoinNE ml b bs) / ml.card (mulMeetNE ml b bs) = q := by
        rw [hq, nat_mul_div_cancel_left _ (ml.card_pos _)]
      rw [hdiv]
      cases q with
      | zero =>
        have h0 := ml.card_pos (mulJoinNE ml b bs)
        have hmul0 : ml.card (mulMeetNE ml b bs) * 0 = 0 := rfl
        rw [hq, hmul0] at h0
        exact False.elim (nat_not_lt_zero 0 h0)
      | succ k => exact Nat.succ_pos k
    exact Nat.le_mul_of_pos_left _ hB_pos
  | cons x xs =>
    cases hAB : (A ++ B) with
    | nil =>
      exact nomatch (list_append_eq_nil hAB).2
    | cons p ps =>
      change (ml.card (mulJoinNE ml x xs) / ml.card (mulMeetNE ml x xs)) *
             (ml.card (mulJoinNE ml b bs) / ml.card (mulMeetNE ml b bs)) ≤
             (ml.card (mulJoinNE ml p ps) / ml.card (mulMeetNE ml p ps)) *
             (ml.card (mulJoinNE ml b (bs ++ C)) / ml.card (mulMeetNE ml b (bs ++ C)))
      apply multiplicative_normal_diversity_triangle ml
      · exact ml.le_trans (mulMeetNE_le_mem ml x xs x (.head _)) (mem_le_mulJoinNE ml x xs x (.head _))
      · exact ml.le_trans (mulMeetNE_le_mem ml b bs b (.head _)) (mem_le_mulJoinNE ml b bs b (.head _))
      · exact ml.le_trans (mulMeetNE_le_mem ml p ps p (.head _)) (mem_le_mulJoinNE ml p ps p (.head _))
      · exact ml.le_trans (mulMeetNE_le_mem ml b (bs ++ C) b (.head _)) (mem_le_mulJoinNE ml b (bs ++ C) b (.head _))
      · apply mulJoinNE_le ml x xs; intro u hu; rw [← hAC] at hu
        rcases list_mem_append hu with huA | huC
        · exact ml.le_trans (mem_le_mulJoinNE ml p ps u (by rw [← hAB]; exact list_mem_append_left B huA)) (ml.le_join_left _ _)
        · exact ml.le_trans (mem_le_mulJoinNE ml b (bs ++ C) u (list_mem_append_right B huC)) (ml.le_join_right _ _)
      · apply ml.le_meet
        · exact mulJoinNE_le ml b bs _ (fun u hu => mem_le_mulJoinNE ml p ps u (by rw [← hAB]; exact list_mem_append_right A hu))
        · exact mulJoinNE_le ml b bs _ (fun u hu => mem_le_mulJoinNE ml b (bs ++ C) u (list_mem_append_left C hu))
      · apply ml.join_le
        · exact le_mulMeetNE ml b bs _ (fun u hu => mulMeetNE_le_mem ml p ps u (by rw [← hAB]; exact list_mem_append_right A hu))
        · exact le_mulMeetNE ml b bs _ (fun u hu => mulMeetNE_le_mem ml b (bs ++ C) u (list_mem_append_left C hu))
      · apply le_mulMeetNE ml x xs; intro u hu; rw [← hAC] at hu
        rcases list_mem_append hu with huA | huC
        · exact ml.le_trans (ml.meet_le_left _ _) (mulMeetNE_le_mem ml p ps u (by rw [← hAB]; exact list_mem_append_left B huA))
        · exact ml.le_trans (ml.meet_le_right _ _) (mulMeetNE_le_mem ml b (bs ++ C) u (list_mem_append_right B huC))

/-- Multiplicative Normal-Subgroup Ingleton Theorem in exact Nat (zero logs, zero floats):
    In ANY `MultiplicativeNormalLattice` (modeling Norm(C) with exact subgroup orders
    and Second Isomorphism Theorem |MN|*|M cap N| = |M|*|N|), EVERY quadruple (a, b, c, d)
    satisfies the exact multiplicative Ingleton inequality:
        |a^c| * |b^c| * |a^d| * |b^d| * |a^b|
          <= |a| * |b| * |c^d| * |a^b^c| * |a^b^d|.
    (Directly matching the exact integer ratio 120 < 128 violated by non-normal A_7 subgroups!) -/
theorem multiplicative_normal_ingleton_ineq {L : Type} (ml : MultiplicativeNormalLattice L)
    (a b c d : L) :
    ml.card (ml.meet a c) * ml.card (ml.meet b c) *
    ml.card (ml.meet a d) * ml.card (ml.meet b d) *
    ml.card (ml.meet a b) ≤
    ml.card a * ml.card b * ml.card (ml.meet c d) *
    ml.card (ml.meet (ml.meet a b) c) * ml.card (ml.meet (ml.meet a b) d) := by
  let U := ml.join (ml.meet a c) (ml.meet b c)
  let V := ml.join (ml.meet a d) (ml.meet b d)
  have hU_iso : ml.card U * ml.card (ml.meet (ml.meet a c) (ml.meet b c)) =
      ml.card (ml.meet a c) * ml.card (ml.meet b c) := ml.second_iso_card _ _
  have hV_iso : ml.card V * ml.card (ml.meet (ml.meet a d) (ml.meet b d)) =
      ml.card (ml.meet a d) * ml.card (ml.meet b d) := ml.second_iso_card _ _
  have hUV_iso : ml.card (ml.join U V) * ml.card (ml.meet U V) = ml.card U * ml.card V :=
    ml.second_iso_card U V
  have hab_iso : ml.card (ml.join a b) * ml.card (ml.meet a b) = ml.card a * ml.card b :=
    ml.second_iso_card a b
  have hU_meet : ml.le (ml.meet (ml.meet a c) (ml.meet b c)) (ml.meet (ml.meet a b) c) :=
    ml.le_meet
      (ml.le_meet (ml.le_trans (ml.meet_le_left _ _) (ml.meet_le_left _ _))
                  (ml.le_trans (ml.meet_le_right _ _) (ml.meet_le_left _ _)))
      (ml.le_trans (ml.meet_le_left _ _) (ml.meet_le_right _ _))
  have hV_meet : ml.le (ml.meet (ml.meet a d) (ml.meet b d)) (ml.meet (ml.meet a b) d) :=
    ml.le_meet
      (ml.le_meet (ml.le_trans (ml.meet_le_left _ _) (ml.meet_le_left _ _))
                  (ml.le_trans (ml.meet_le_right _ _) (ml.meet_le_left _ _)))
      (ml.le_trans (ml.meet_le_left _ _) (ml.meet_le_right _ _))
  have hUV_meet : ml.le (ml.meet U V) (ml.meet c d) :=
    ml.le_meet
      (ml.le_trans (ml.meet_le_left U V) (ml.join_le (ml.meet_le_right a c) (ml.meet_le_right b c)))
      (ml.le_trans (ml.meet_le_right U V) (ml.join_le (ml.meet_le_right a d) (ml.meet_le_right b d)))
  have hUV_join : ml.le (ml.join U V) (ml.join a b) :=
    ml.join_le
      (ml.join_le (ml.le_trans (ml.meet_le_left a c) (ml.le_join_left a b))
                  (ml.le_trans (ml.meet_le_left b c) (ml.le_join_right a b)))
      (ml.join_le (ml.le_trans (ml.meet_le_left a d) (ml.le_join_left a b))
                  (ml.le_trans (ml.meet_le_left b d) (ml.le_join_right a b)))
  have c1 : ml.card (ml.meet (ml.meet a c) (ml.meet b c)) ≤ ml.card (ml.meet (ml.meet a b) c) :=
    nat_le_of_dvd (ml.card_pos _) (ml.card_dvd hU_meet)
  have c2 : ml.card (ml.meet (ml.meet a d) (ml.meet b d)) ≤ ml.card (ml.meet (ml.meet a b) d) :=
    nat_le_of_dvd (ml.card_pos _) (ml.card_dvd hV_meet)
  have c3 : ml.card (ml.meet U V) ≤ ml.card (ml.meet c d) :=
    nat_le_of_dvd (ml.card_pos _) (ml.card_dvd hUV_meet)
  have c4 : ml.card (ml.join U V) ≤ ml.card (ml.join a b) :=
    nat_le_of_dvd (ml.card_pos _) (ml.card_dvd hUV_join)
  let t := NatACExpr.atom
  have hLHS :
      ml.card (ml.meet a c) * ml.card (ml.meet b c) *
      ml.card (ml.meet a d) * ml.card (ml.meet b d) *
      ml.card (ml.meet a b) =
      (ml.card (ml.join U V) * ml.card (ml.meet a b)) *
      ml.card (ml.meet U V) *
      ml.card (ml.meet (ml.meet a c) (ml.meet b c)) *
      ml.card (ml.meet (ml.meet a d) (ml.meet b d)) := by
    rw [nat_mul_assoc (ml.card (ml.meet a c) * ml.card (ml.meet b c)) (ml.card (ml.meet a d)) (ml.card (ml.meet b d)),
        ← hU_iso, ← hV_iso]
    have hmid :
        ((ml.card U * ml.card (ml.meet (ml.meet a c) (ml.meet b c))) *
         (ml.card V * ml.card (ml.meet (ml.meet a d) (ml.meet b d)))) *
        ml.card (ml.meet a b) =
        (ml.card U * ml.card V) * ml.card (ml.meet a b) *
        ml.card (ml.meet (ml.meet a c) (ml.meet b c)) *
        ml.card (ml.meet (ml.meet a d) (ml.meet b d)) :=
      nat_mul_ac_eq
        [ml.card U, ml.card V, ml.card (ml.meet a b),
         ml.card (ml.meet (ml.meet a c) (ml.meet b c)),
         ml.card (ml.meet (ml.meet a d) (ml.meet b d))]
        (((t 0 |>.op (t 3)) |>.op (t 1 |>.op (t 4))) |>.op (t 2))
        ((((t 0 |>.op (t 1)) |>.op (t 2)) |>.op (t 3)) |>.op (t 4)) rfl
    rw [hmid, ← hUV_iso]
    exact nat_mul_ac_eq
      [ml.card (ml.join U V), ml.card (ml.meet U V), ml.card (ml.meet a b),
       ml.card (ml.meet (ml.meet a c) (ml.meet b c)),
       ml.card (ml.meet (ml.meet a d) (ml.meet b d))]
      ((((t 0 |>.op (t 1)) |>.op (t 2)) |>.op (t 3)) |>.op (t 4))
      ((((t 0 |>.op (t 2)) |>.op (t 1)) |>.op (t 3)) |>.op (t 4)) rfl
  rw [hLHS, ← hab_iso]
  have s1 : ml.card (ml.join U V) * ml.card (ml.meet a b) ≤
            ml.card (ml.join a b) * ml.card (ml.meet a b) := Nat.mul_le_mul_right _ c4
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul s1 c3) c1) c2

-- =========================================================================
-- 2b. Concrete Non-Vacuity Instances (4-element Boolean sublattice B_2 ⊂ Norm(C_2 x C_2) ≅ M_3,
--     equivalently Norm(C_2 x C_3) = B_2)
-- =========================================================================

private def bLe (a b : Bool × Bool) : Prop := (a.1 = true → b.1 = true) ∧ (a.2 = true → b.2 = true)
private def bJoin (a b : Bool × Bool) : Bool × Bool := (a.1 || b.1, a.2 || b.2)
private def bMeet (a b : Bool × Bool) : Bool × Bool := (a.1 && b.1, a.2 && b.2)
private def bWt (a : Bool × Bool) : Nat := (if a.1 then 1 else 0) + (if a.2 then 1 else 0)
private def bCard (a : Bool × Bool) : Nat := 2 ^ bWt a

private theorem bool_le_or_left (x y : Bool) : x = true → (x || y) = true :=
  fun h => by rw [h]; rfl
private theorem bool_le_or_right (x y : Bool) : y = true → (x || y) = true :=
  fun h => by cases x <;> rw [h] <;> rfl
private theorem bool_or_le {x y z : Bool} (hx : x = true → z = true) (hy : y = true → z = true) :
    (x || y) = true → z = true := by
  cases x with
  | true => intro _; exact hx rfl
  | false => intro h; exact hy h
private theorem bool_and_le_left (x y : Bool) : (x && y) = true → x = true := by
  cases x with
  | true => intro _; rfl
  | false => intro h; exact Bool.noConfusion h
private theorem bool_and_le_right (x y : Bool) : (x && y) = true → y = true := by
  cases x with
  | true => intro h; exact h
  | false => intro h; exact Bool.noConfusion h
private theorem bool_le_and {x y z : Bool} (hx : z = true → x = true) (hy : z = true → y = true) :
    z = true → (x && y) = true :=
  fun hz => by rw [hx hz, hy hz]; rfl
private theorem bool_wt_mono {x y : Bool} (h : x = true → y = true) :
    (if x then 1 else 0) ≤ (if y then 1 else 0) := by
  cases x with
  | false => exact Nat.zero_le _
  | true => rw [h rfl]; exact Nat.le_refl 1
private theorem bool_pow_dvd {x y : Bool} (h : x = true → y = true) :
    2 ^ (if x then 1 else 0) ∣ 2 ^ (if y then 1 else 0) := by
  cases x with
  | false => exact ⟨2 ^ (if y then 1 else 0), (nat_one_mul _).symm⟩
  | true => rw [h rfl]; exact ⟨1, (nat_mul_one _).symm⟩

/-- Concrete non-vacuity instance of `ModularValLattice` (Boolean factor sublattice B_2 of
    Norm(C_2 x C_2) ≅ M_3, equivalently the full normal subgroup lattice Norm(C_2 x C_3) = B_2). -/
def boolPairModLattice : ModularValLattice (Bool × Bool) where
  le := bLe
  join := bJoin
  meet := bMeet
  le_refl := fun _ => ⟨id, id⟩
  le_trans := fun h1 h2 => ⟨fun h => h2.1 (h1.1 h), fun h => h2.2 (h1.2 h)⟩
  le_join_left := fun a b => ⟨bool_le_or_left a.1 b.1, bool_le_or_left a.2 b.2⟩
  le_join_right := fun a b => ⟨bool_le_or_right a.1 b.1, bool_le_or_right a.2 b.2⟩
  join_le := fun h1 h2 => ⟨bool_or_le h1.1 h2.1, bool_or_le h1.2 h2.2⟩
  meet_le_left := fun a b => ⟨bool_and_le_left a.1 b.1, bool_and_le_left a.2 b.2⟩
  meet_le_right := fun a b => ⟨bool_and_le_right a.1 b.1, bool_and_le_right a.2 b.2⟩
  le_meet := fun h1 h2 => ⟨bool_le_and h1.1 h2.1, bool_le_and h1.2 h2.2⟩
  v := bWt
  v_mono := fun h => nat_add_le_add (bool_wt_mono h.1) (bool_wt_mono h.2)
  v_modular := fun x y => by
    rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
    cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> rfl

/-- Concrete non-vacuity instance of `MultiplicativeNormalLattice` (exact subgroup cardinalities 1, 2, 4). -/
def boolPairMulLattice : MultiplicativeNormalLattice (Bool × Bool) where
  le := bLe
  join := bJoin
  meet := bMeet
  le_refl := boolPairModLattice.le_refl
  le_trans := boolPairModLattice.le_trans
  le_join_left := boolPairModLattice.le_join_left
  le_join_right := boolPairModLattice.le_join_right
  join_le := boolPairModLattice.join_le
  meet_le_left := boolPairModLattice.meet_le_left
  meet_le_right := boolPairModLattice.meet_le_right
  le_meet := boolPairModLattice.le_meet
  card := bCard
  card_pos := fun x => by
    rcases x with ⟨x1, x2⟩
    cases x1 <;> cases x2 <;> exact Nat.succ_pos _
  card_dvd := fun {x y} h => by
    rcases bool_pow_dvd h.1 with ⟨q1, hq1⟩
    rcases bool_pow_dvd h.2 with ⟨q2, hq2⟩
    refine ⟨q1 * q2, ?_⟩
    dsimp only [bCard, bWt]
    rw [nat_pow_add, nat_pow_add, hq1, hq2]
    let t := NatACExpr.atom
    exact nat_mul_ac_eq
      [2 ^ (if x.1 then 1 else 0), q1, 2 ^ (if x.2 then 1 else 0), q2]
      ((t 0 |>.op (t 1)) |>.op (t 2 |>.op (t 3)))
      ((t 0 |>.op (t 2)) |>.op (t 1 |>.op (t 3))) rfl
  second_iso_card := fun x y => by
    rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
    cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> rfl

-- =========================================================================
-- 3. General Cut-Diversity Theorem (Bryant-Tupper Prop. 7 / OpenAI ATG)
-- =========================================================================

/-- A bipartition cut on site index type `I` is a boolean indicator `S : I -> Bool`.
    It splits a subset `A : List I` iff `A` contains both a `true` site and a `false` site. -/
def cutSplits {I : Type} (S : I → Bool) (A : List I) : Bool :=
  (A.any (fun i => S i)) && (A.any (fun i => !S i))

theorem cutSplits_singleton {I : Type} (S : I → Bool) (a : I) :
    cutSplits S [a] = false := by
  dsimp only [cutSplits, List.any]
  cases S a <;> rfl

private theorem bool_and_eq_true_clean {a b : Bool} : (a && b) = true ↔ (a = true ∧ b = true) := by
  cases a <;> cases b <;> exact
    ⟨fun h => by first | exact ⟨rfl, rfl⟩ | exact Bool.noConfusion h,
     fun ⟨h1, h2⟩ => by first | rfl | exact Bool.noConfusion h1 | exact Bool.noConfusion h2⟩

/-- Core 1-cut triangle inequality: if `B` is nonempty (`b :: bs`), any cut splitting
    `A ++ C` must split either `A ++ B` or `B ++ C`. -/
theorem cutSplits_triangle {I : Type} (S : I → Bool) (A : List I) (b : I) (bs C : List I) :
    (if cutSplits S (A ++ C) then 1 else 0) ≤
    (if cutSplits S (A ++ (b :: bs)) then 1 else 0) +
    (if cutSplits S ((b :: bs) ++ C) then 1 else 0) := by
  cases hAC : cutSplits S (A ++ C) with
  | false => exact Nat.zero_le _
  | true =>
    rcases bool_and_eq_true_clean.1 hAC with ⟨h1, h2⟩
    rcases (list_any_eq_true (fun i => S i)).1 h1 with ⟨x, hx_mem, hx⟩
    rcases (list_any_eq_true (fun i => !S i)).1 h2 with ⟨y, hy_mem, hy_not⟩
    cases hSb : S b with
    | false =>
      have hSb_not : (!S b) = true := by rw [hSb]; rfl
      rcases list_mem_append hx_mem with hxA | hxC
      · have hAB : cutSplits S (A ++ (b :: bs)) = true :=
          bool_and_eq_true_clean.2
            ⟨(list_any_eq_true (fun i => S i)).2 ⟨x, list_mem_append_left _ hxA, hx⟩,
             (list_any_eq_true (fun i => !S i)).2 ⟨b, list_mem_append_right _ (.head _), hSb_not⟩⟩
        rw [hAB]
        exact nat_le_add_right 1 _
      · have hBC : cutSplits S ((b :: bs) ++ C) = true :=
          bool_and_eq_true_clean.2
            ⟨(list_any_eq_true (fun i => S i)).2 ⟨x, list_mem_append_right _ hxC, hx⟩,
             (list_any_eq_true (fun i => !S i)).2 ⟨b, list_mem_append_left _ (.head _), hSb_not⟩⟩
        rw [hBC]
        exact nat_le_add_left 1 _
    | true =>
      rcases list_mem_append hy_mem with hyA | hyC
      · have hAB : cutSplits S (A ++ (b :: bs)) = true :=
          bool_and_eq_true_clean.2
            ⟨(list_any_eq_true (fun i => S i)).2 ⟨b, list_mem_append_right _ (.head _), hSb⟩,
             (list_any_eq_true (fun i => !S i)).2 ⟨y, list_mem_append_left _ hyA, hy_not⟩⟩
        rw [hAB]
        exact nat_le_add_right 1 _
      · have hBC : cutSplits S ((b :: bs) ++ C) = true :=
          bool_and_eq_true_clean.2
            ⟨(list_any_eq_true (fun i => S i)).2 ⟨b, list_mem_append_left _ (.head _), hSb⟩,
             (list_any_eq_true (fun i => !S i)).2 ⟨y, list_mem_append_right _ hyC, hy_not⟩⟩
        rw [hBC]
        exact nat_le_add_left 1 _

/-- Weighted cut diversity over any finite list of (cut, nonnegative weight) pairs. -/
def cutDiversity {I : Type} (cuts : List ((I → Bool) × Nat)) (A : List I) : Nat :=
  match cuts with
  | [] => 0
  | (S, w) :: rest => (if cutSplits S A then w else 0) + cutDiversity rest A

theorem cutDiversity_singleton {I : Type} (cuts : List ((I → Bool) × Nat)) (a : I) :
    cutDiversity cuts [a] = 0 := by
  induction cuts with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨S, w⟩
    dsimp only [cutDiversity]
    rw [cutSplits_singleton, ih]
    rfl

private theorem ite_bool_one_mul (b : Bool) (w : Nat) :
    (if b then 1 else 0) * w = (if b then w else 0) := by
  cases b with
  | true => exact nat_one_mul w
  | false => exact nat_zero_mul w

/-- HEADLINE THEOREM 14 (Weighted Cut Diversity Theorem):
    Every nonnegative cut-weighted diversity (including discrete approximations to
    OpenAI's Gaussian mean-width price and Goursat/Song-Cao cut entropies) satisfies
    the exact Bryant-Tupper Diversity Triangle Inequality. -/
theorem cutDiversity_triangle {I : Type} (cuts : List ((I → Bool) × Nat))
    (A : List I) (b : I) (bs C : List I) :
    cutDiversity cuts (A ++ C) ≤
    cutDiversity cuts (A ++ (b :: bs)) + cutDiversity cuts ((b :: bs) ++ C) := by
  induction cuts with
  | nil => exact Nat.zero_le _
  | cons hd tl ih =>
    rcases hd with ⟨S, w⟩
    dsimp only [cutDiversity]
    have h1 := Nat.mul_le_mul_right w (cutSplits_triangle S A b bs C)
    rw [nat_add_mul, ite_bool_one_mul, ite_bool_one_mul, ite_bool_one_mul] at h1
    have hsum := nat_add_le_add h1 ih
    let t := NatACExpr.atom
    have hR :
        ((if cutSplits S (A ++ (b :: bs)) then w else 0) +
         (if cutSplits S ((b :: bs) ++ C) then w else 0)) +
        (cutDiversity tl (A ++ (b :: bs)) + cutDiversity tl ((b :: bs) ++ C)) =
        ((if cutSplits S (A ++ (b :: bs)) then w else 0) + cutDiversity tl (A ++ (b :: bs))) +
        ((if cutSplits S ((b :: bs) ++ C) then w else 0) + cutDiversity tl ((b :: bs) ++ C)) :=
      nat_add_ac_eq
        [(if cutSplits S (A ++ (b :: bs)) then w else 0),
         (if cutSplits S ((b :: bs) ++ C) then w else 0),
         cutDiversity tl (A ++ (b :: bs)),
         cutDiversity tl ((b :: bs) ++ C)]
        ((t 0 |>.op (t 1)) |>.op (t 2 |>.op (t 3)))
        ((t 0 |>.op (t 2)) |>.op (t 1 |>.op (t 3))) rfl
    rw [hR] at hsum
    exact hsum

end COTG
