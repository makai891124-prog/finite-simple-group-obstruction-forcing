import ZeroAxiomCore
import GroupCohomologyObstruction
import ModularLatticeDiversity
import BidirectionalForcingChisel

/-!
# Module 5: Concrete Central Extensions (D_8 & Q_8), Explicit 2x2 Pauli Matrix
# Projective Representation & Determinant Witness, Infinite-Family PSL(2, q)
# Quadratic-Reciprocity Polynomial Identities, End-to-End Lean-Kernel A_7 Ingleton
# Violation, and Finite Simple Group Spectral Certificates

Literal zero-axiom Lean 4.36.0 formalization (`does not depend on any axioms` —
zero `propext`, zero `Quot.sound`, zero `Classical.choice`, no Mathlib, no Std,
no `sorry`, no `native_decide`, no custom axioms).

Epistemic Layer Classification inside this Module:
  * TIER A (End-to-End Lean Kernel Proofs):
      1. Explicit `V_4 = Bool x Bool` with BOTH non-cohomologous `mu_2`-extensions:
         - `D_8` (real Pauli `X, Z` cover via `v4SympCocycle`), instantiated as a concrete
           `CentralExtension` (`d8CentralExt`), PLUS an explicit 2x2 integer matrix ring
           representation `pauliMat2 : Bool x Bool -> Mat2Z` (`pauliMat2_is_projective_rep`)
           whose actual 2x2 matrix determinants induce `pauliDerivedDetWitness` at `d = 2`
           (`det(I) = +1, det(X) = -1, det(Z) = -1, det(ZX) = +1`), and `NormalSubgroup`
           non-vacuity instance (`v4TrivialNormal`);
         - `Q_8` (quaternion cover via `v4Q8Cocycle`), proved non-coboundary via flux.
      2. Pushforward non-coboundary theorem (`v4_symp_forbids_dim_one_over_any_extension`):
         for EVERY injective homomorphism `phi : mu_2 -> B` (including `mu_2 -> C^*`),
         no 1-dimensional `B`-valued projective representation exists.
      3. End-to-end Lean-kernel `A_7` Finite Simple Group Ingleton Violation
         (`a7_subgroups_valid_even_and_closed` & `a7_ingleton_end_to_end_violation`):
         explicitly encodes all 42 permutations of `{0..6}` forming `(H1=S_3, H2=F_20,
         H3=D_8, H4=D_8)` inside `A_7`, proving inside the zero-axiom Lean kernel that
         every element is a valid even bijection, each list is duplicate-free, contains
         `id`, and is closed under composition and inverses, with exact intersection sizes
         giving `120 < 128` (ratio `15/16 < 1 => Ing = log_2(15/16) < 0`).
  * TIER A/C BRIDGE (Exact Polynomial Identities on Classical Frobenius-Schur Excess Lists):
      4. `psl2_mod1_*`, `psl2_mod3_*`, `psl2_quadratic_reciprocity_sign_flip`:
         proves unconditionally for all `k : Nat` exact Plancherel conservation and exact
         cubic/quartic spectral-moment shifts on the Frobenius-Schur excess degree lists.
  * TIER B/A ARITHMETIC CERTIFICATES (Checks on First-Principles Python-Computed Spectra):
      5. `cert_V4_central_type_collapse`, `cert_A5_forcing_and_leakage_free`,
         `cert_PSL2_7_refutes_naive_monotonicity`, `cert_6A6_four_gear_chisel`,
         `cert_PSL2_11_and_PSL2_13_sign_flip`.
-/

namespace COTG

private theorem nat_le_of_ble_clean : ∀ {a b : Nat}, Nat.ble a b = true → a ≤ b
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => Bool.noConfusion h
  | _ + 1, _ + 1, h => Nat.succ_le_succ (nat_le_of_ble_clean h)

-- =========================================================================
-- 1. Concrete Non-Abelian Central Extensions of V_4: D_8 (Pauli) & Q_8
-- =========================================================================

/-- Klein four-group V_4 = Bool x Bool under componentwise XOR. -/
def v4Group : GroupStruct (Bool × Bool) where
  mul := fun a b => (xor a.1 b.1, xor a.2 b.2)
  one := (false, false)
  inv := fun a => a
  mul_assoc := fun ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩ => by
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
  one_mul := fun ⟨a1, a2⟩ => by cases a1 <;> cases a2 <;> rfl
  mul_one := fun ⟨a1, a2⟩ => by cases a1 <;> cases a2 <;> rfl
  mul_left_inv := fun ⟨a1, a2⟩ => by cases a1 <;> cases a2 <;> rfl
  mul_right_inv := fun ⟨a1, a2⟩ => by cases a1 <;> cases a2 <;> rfl

/-- Phase group mu_2 = {+1, -1} encoded as Bool (false = +1, true = -1) under XOR. -/
def mu2Abelian : AbelianGroup Bool where
  mul := xor
  one := false
  inv := id
  mul_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  one_mul := fun a => by cases a <;> rfl
  mul_one := fun a => by cases a <;> rfl
  mul_left_inv := fun a => by cases a <;> rfl
  mul_right_inv := fun a => by cases a <;> rfl
  mul_comm := fun a b => by cases a <;> cases b <;> rfl

/-- Real Pauli / Dihedral D_8 2-cocycle on V_4:
    alpha_D8((a1, a2), (b1, b2)) = a1 && b2 (corresponding to X^2 = Z^2 = I, XZ = -ZX). -/
def v4SympCocycle : TwoCocycle v4Group mu2Abelian where
  val := fun a b => a.1 && b.2
  cocycle_law := fun ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩ => by
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
  norm_left := fun _ => rfl
  norm_right := fun ⟨g1, _⟩ => by cases g1 <;> rfl

/-- Quaternion Q_8 2-cocycle on V_4:
    alpha_Q8((a1, a2), (b1, b2)) = (a1 && b1) ^^ (a2 && b2) ^^ (a1 && b2). -/
def v4Q8Cocycle : TwoCocycle v4Group mu2Abelian where
  val := fun a b => xor (xor (a.1 && b.1) (a.2 && b.2)) (a.1 && b.2)
  cocycle_law := fun ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩ => by
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
  norm_left := fun ⟨g1, g2⟩ => by cases g1 <;> cases g2 <;> rfl
  norm_right := fun ⟨g1, g2⟩ => by cases g1 <;> cases g2 <;> rfl

/-- Explicit 8-element dihedral group D_8 = mu_2 x_{alpha_D8} V_4 on (Bool x (Bool x Bool)). -/
def d8Group : GroupStruct (Bool × (Bool × Bool)) where
  mul := fun x y => (xor (xor x.1 y.1) (v4SympCocycle.val x.2 y.2), v4Group.mul x.2 y.2)
  one := (false, (false, false))
  inv := fun x => (xor x.1 (v4SympCocycle.val x.2 x.2), x.2)
  mul_assoc := fun ⟨za, ⟨a1, a2⟩⟩ ⟨zb, ⟨b1, b2⟩⟩ ⟨zc, ⟨c1, c2⟩⟩ => by
    cases za <;> cases a1 <;> cases a2 <;> cases zb <;> cases b1 <;> cases b2 <;>
    cases zc <;> cases c1 <;> cases c2 <;> rfl
  one_mul := fun ⟨za, ⟨a1, a2⟩⟩ => by cases za <;> cases a1 <;> cases a2 <;> rfl
  mul_one := fun ⟨za, ⟨a1, a2⟩⟩ => by cases za <;> cases a1 <;> cases a2 <;> rfl
  mul_left_inv := fun ⟨za, ⟨a1, a2⟩⟩ => by cases za <;> cases a1 <;> cases a2 <;> rfl
  mul_right_inv := fun ⟨za, ⟨a1, a2⟩⟩ => by cases za <;> cases a1 <;> cases a2 <;> rfl

/-- Explicit 8-element quaternion group Q_8 = mu_2 x_{alpha_Q8} V_4 on (Bool x (Bool x Bool)). -/
def q8Group : GroupStruct (Bool × (Bool × Bool)) where
  mul := fun x y => (xor (xor x.1 y.1) (v4Q8Cocycle.val x.2 y.2), v4Group.mul x.2 y.2)
  one := (false, (false, false))
  inv := fun x => (xor x.1 (v4Q8Cocycle.val x.2 x.2), x.2)
  mul_assoc := fun ⟨za, ⟨a1, a2⟩⟩ ⟨zb, ⟨b1, b2⟩⟩ ⟨zc, ⟨c1, c2⟩⟩ => by
    cases za <;> cases a1 <;> cases a2 <;> cases zb <;> cases b1 <;> cases b2 <;>
    cases zc <;> cases c1 <;> cases c2 <;> rfl
  one_mul := fun ⟨za, ⟨a1, a2⟩⟩ => by cases za <;> cases a1 <;> cases a2 <;> rfl
  mul_one := fun ⟨za, ⟨a1, a2⟩⟩ => by cases za <;> cases a1 <;> cases a2 <;> rfl
  mul_left_inv := fun ⟨za, ⟨a1, a2⟩⟩ => by cases za <;> cases a1 <;> cases a2 <;> rfl
  mul_right_inv := fun ⟨za, ⟨a1, a2⟩⟩ => by cases za <;> cases a1 <;> cases a2 <;> rfl

/-- Concrete non-vacuity instance of `CentralExtension`: 1 -> mu_2 -> D_8 -> V_4 -> 1. -/
def d8CentralExt :
    CentralExtension (Bool × Bool) (Bool × (Bool × Bool)) Bool v4Group d8Group mu2Abelian where
  ι := fun z => (z, (false, false))
  π := fun e => e.2
  sec := fun g => (false, g)
  ι_inj := fun _ _ h => congrArg Prod.fst h
  ι_mul := fun z1 z2 => by cases z1 <;> cases z2 <;> rfl
  ι_one := rfl
  ι_central := fun z ⟨ze, ⟨e1, e2⟩⟩ => by
    cases z <;> cases ze <;> cases e1 <;> cases e2 <;> rfl
  π_mul := fun _ _ => rfl
  π_one := rfl
  π_sec := fun _ => rfl
  sec_one := rfl
  exact_ker := fun ⟨ze, _⟩ h => ⟨ze, by dsimp at h; rw [h]; rfl⟩
  cocycleVal := v4SympCocycle.val
  cocycle_spec := fun ⟨g1, g2⟩ ⟨h1, h2⟩ => by
    cases g1 <;> cases g2 <;> cases h1 <;> cases h2 <;> rfl

/-- Concrete non-vacuity instance of `CentralExtension`: 1 -> mu_2 -> Q_8 -> V_4 -> 1. -/
def q8CentralExt :
    CentralExtension (Bool × Bool) (Bool × (Bool × Bool)) Bool v4Group q8Group mu2Abelian where
  ι := fun z => (z, (false, false))
  π := fun e => e.2
  sec := fun g => (false, g)
  ι_inj := fun _ _ h => congrArg Prod.fst h
  ι_mul := fun z1 z2 => by cases z1 <;> cases z2 <;> rfl
  ι_one := rfl
  ι_central := fun z ⟨ze, ⟨e1, e2⟩⟩ => by
    cases z <;> cases ze <;> cases e1 <;> cases e2 <;> rfl
  π_mul := fun _ _ => rfl
  π_one := rfl
  π_sec := fun _ => rfl
  sec_one := rfl
  exact_ker := fun ⟨ze, _⟩ h => ⟨ze, by dsimp at h; rw [h]; rfl⟩
  cocycleVal := v4Q8Cocycle.val
  cocycle_spec := fun ⟨g1, g2⟩ ⟨h1, h2⟩ => by
    cases g1 <;> cases g2 <;> cases h1 <;> cases h2 <;> rfl

/-- Concrete non-vacuity instance of `ProjectiveDetWitness` at d = 2 (trivial detMap witness). -/
def v4SympDetWitness2 : ProjectiveDetWitness v4SympCocycle 2 where
  detMap := fun _ => false
  det_one := rfl
  det_law := fun ⟨g1, g2⟩ ⟨h1, h2⟩ => by
    cases g1 <;> cases g2 <;> cases h1 <;> cases h2 <;> rfl

/-- Explicit 2x2 Integer Matrix ring structure (`M_2(Z)`), upgrading `ProjectiveDetWitness`
    from an abstract homomorphism specification to a literal 2x2 matrix projective
    representation with actual matrix multiplication and determinant `a11*a22 - a12*a21`. -/
structure Mat2Z where
  a11 : Int
  a12 : Int
  a21 : Int
  a22 : Int

def Mat2Z.mul (A B : Mat2Z) : Mat2Z :=
  { a11 := A.a11 * B.a11 + A.a12 * B.a21
    a12 := A.a11 * B.a12 + A.a12 * B.a22
    a21 := A.a21 * B.a11 + A.a22 * B.a21
    a22 := A.a21 * B.a12 + A.a22 * B.a22 }

def Mat2Z.signScale (s : Bool) (A : Mat2Z) : Mat2Z :=
  match s with
  | false => A
  | true => { a11 := -A.a11, a12 := -A.a12, a21 := -A.a21, a22 := -A.a22 }

def Mat2Z.det (A : Mat2Z) : Int :=
  A.a11 * A.a22 - A.a12 * A.a21

/-- Literal 2x2 real Pauli projective representation of `V_4` matching `v4SympCocycle`:
    `(0,0) -> I`, `(1,0) -> X`, `(0,1) -> Z`, `(1,1) -> Z*X = -X*Z`. -/
def pauliMat2 (g : Bool × Bool) : Mat2Z :=
  match g.1 with
  | false =>
    match g.2 with
    | false => { a11 := 1, a12 := 0, a21 := 0, a22 := 1 }
    | true  => { a11 := 1, a12 := 0, a21 := 0, a22 := -1 }
  | true =>
    match g.2 with
    | false => { a11 := 0, a12 := 1, a21 := 1, a22 := 0 }
    | true  => { a11 := 0, a12 := 1, a21 := -1, a22 := 0 }

/-- Zero-axiom kernel proof that `pauliMat2` satisfies `rho(g) * rho(h) = alpha(g,h) * rho(gh)`
    in `M_2(Z)` for all `g, h in V_4`. -/
theorem pauliMat2_is_projective_rep (g h : Bool × Bool) :
    Mat2Z.mul (pauliMat2 g) (pauliMat2 h) =
    Mat2Z.signScale (v4SympCocycle.val g h) (pauliMat2 (v4Group.mul g h)) := by
  rcases g with ⟨g1, g2⟩; rcases h with ⟨h1, h2⟩
  cases g1 <;> cases g2 <;> cases h1 <;> cases h2 <;> rfl

def mu2SignToInt : Bool → Int
  | false => 1
  | true => -1

def pauliDetBool (g : Bool × Bool) : Bool := xor g.1 g.2

/-- Exact match between the 2x2 matrix determinant `(pauliMat2 g).det` in `Z` and
    `mu2SignToInt (pauliDetBool g)` (`det(I) = +1, det(X) = -1, det(Z) = -1, det(ZX) = +1`). -/
theorem pauliMat2_actual_det_eq_mu2 (g : Bool × Bool) :
    (pauliMat2 g).det = mu2SignToInt (pauliDetBool g) := by
  rcases g with ⟨g1, g2⟩
  cases g1 <;> cases g2 <;> rfl

/-- Genuine matrix-derived `ProjectiveDetWitness` at `d = 2` induced by `(pauliMat2 g).det`. -/
def pauliDerivedDetWitness : ProjectiveDetWitness v4SympCocycle 2 where
  detMap := pauliDetBool
  det_one := rfl
  det_law := fun ⟨g1, g2⟩ ⟨h1, h2⟩ => by
    cases g1 <;> cases g2 <;> cases h1 <;> cases h2 <;> rfl

/-- Concrete non-vacuity instance of `NormalSubgroup` on V_4. -/
def v4TrivialNormal : NormalSubgroup v4Group where
  mem := fun x => x = v4Group.one
  mem_one := rfl
  mem_mul := fun _ _ ha hb => by rw [ha, hb]; rfl
  mem_inv := fun _ ha => by rw [ha]; rfl
  mem_conj := fun ⟨x1, x2⟩ _ ha => by rw [ha]; cases x1 <;> cases x2 <;> rfl

/-- Klein four-group V_4 as an `AbelianGroup`, used to witness `InjectiveAbelianHom`. -/
def v4Abelian : AbelianGroup (Bool × Bool) where
  toGroupStruct := v4Group
  mul_comm := fun ⟨a1, a2⟩ ⟨b1, b2⟩ => by
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl

/-- Concrete non-vacuity instance of `InjectiveAbelianHom`: proper embedding mu_2 -> V_4, z |-> (z, false). -/
def mu2ToV4Hom : InjectiveAbelianHom mu2Abelian v4Abelian where
  fn := fun z => (z, false)
  map_mul := fun x y => by cases x <;> cases y <;> rfl
  map_one := rfl
  inj := fun _ _ h => congrArg Prod.fst h

theorem v4_symp_flux_nontrivial :
    commFlux v4SympCocycle (true, false) (false, true) = true := rfl

theorem v4_q8_flux_nontrivial :
    commFlux v4Q8Cocycle (true, false) (false, true) = true := rfl

theorem v4_symp_not_coboundary : ¬ IsCoboundary v4SympCocycle :=
  nontrivial_flux_forces_noncoboundary (g := (true, false)) (h := (false, true)) rfl
    (fun h => Bool.noConfusion h)

theorem v4_q8_not_coboundary : ¬ IsCoboundary v4Q8Cocycle :=
  nontrivial_flux_forces_noncoboundary (g := (true, false)) (h := (false, true)) rfl
    (fun h => Bool.noConfusion h)

/-- HEADLINE THEOREM 25b (Coefficient-Overgroup Strengthening, solving mu_2 -> C^*):
    For EVERY abelian group B and EVERY injective homomorphism phi : mu_2 -> B
    (in particular mu_2 -> C^*), the pushed-forward symplectic cocycle is NOT a
    coboundary in H^2(V_4, B) and forbids EVERY 1D B-valued projective representation! -/
theorem v4_symp_forbids_dim_one_over_any_extension {B : Type} {gB : AbelianGroup B}
    (φ : InjectiveAbelianHom mu2Abelian gB)
    (w : ProjectiveDetWitness (cocycleMap φ v4SympCocycle) 1) : False :=
  nontrivial_cocycle_forbids_dim_one
    (commFlux_pushforward_noncoboundary φ (g := (true, false)) (h := (false, true)) rfl
      (fun h => Bool.noConfusion h))
    w

-- =========================================================================
-- 2. INFINITE-FAMILY POLYNOMIAL IDENTITIES FOR PSL(2, q) (Frobenius-Schur Excess)
-- =========================================================================

theorem sumPow_append (xs ys : List Nat) (p : Nat) :
    sumPow (xs ++ ys) p = sumPow xs p + sumPow ys p := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons a as ih =>
    change a ^ p + sumPow (as ++ ys) p = (a ^ p + sumPow as p) + sumPow ys p
    rw [ih, Nat.add_assoc]

/-- Frobenius-Schur excess degree lists for q = 4k + 1 (simple for k >= 1, q >= 5). -/
def psl2_mod1_untwisted_excess (k : Nat) : List Nat := [1, 4 * k + 1, 2 * k + 1, 2 * k + 1]
def psl2_mod1_twisted_excess (k : Nat) : List Nat := [4 * k + 2, 2 * k, 2 * k]

/-- Frobenius-Schur excess degree lists for q = 4k + 3 (simple for k >= 1, q >= 7; k=0 gives q=3, A_4). -/
def psl2_mod3_untwisted_excess (k : Nat) : List Nat := [1, 4 * k + 3, 2 * k + 1, 2 * k + 1]
def psl2_mod3_twisted_excess (k : Nat) : List Nat := [4 * k + 2, 2 * k + 2, 2 * k + 2]

theorem psl2_mod1_plancherel_conserved (k : Nat) (common : List Nat) :
    sumSq (psl2_mod1_twisted_excess k ++ common) =
    sumSq (psl2_mod1_untwisted_excess k ++ common) := by
  dsimp only [sumSq]
  rw [sumPow_append, sumPow_append]
  refine congrArg (· + sumPow common 2) ?_
  dsimp only [psl2_mod1_twisted_excess, psl2_mod1_untwisted_excess, sumPow]
  exact nat_poly1_eq k
    (.add (.pow (.add (.mul (.const 4) .var) (.const 2)) 2)
      (.add (.pow (.mul (.const 2) .var) 2)
        (.add (.pow (.mul (.const 2) .var) 2) (.const 0))))
    (.add (.pow (.const 1) 2)
      (.add (.pow (.add (.mul (.const 4) .var) (.const 1)) 2)
        (.add (.pow (.add (.mul (.const 2) .var) (.const 1)) 2)
          (.add (.pow (.add (.mul (.const 2) .var) (.const 1)) 2) (.const 0))))) rfl

theorem psl2_mod3_plancherel_conserved (k : Nat) (common : List Nat) :
    sumSq (psl2_mod3_twisted_excess k ++ common) =
    sumSq (psl2_mod3_untwisted_excess k ++ common) := by
  dsimp only [sumSq]
  rw [sumPow_append, sumPow_append]
  refine congrArg (· + sumPow common 2) ?_
  dsimp only [psl2_mod3_twisted_excess, psl2_mod3_untwisted_excess, sumPow]
  exact nat_poly1_eq k
    (.add (.pow (.add (.mul (.const 4) .var) (.const 2)) 2)
      (.add (.pow (.add (.mul (.const 2) .var) (.const 2)) 2)
        (.add (.pow (.add (.mul (.const 2) .var) (.const 2)) 2) (.const 0))))
    (.add (.pow (.const 1) 2)
      (.add (.pow (.add (.mul (.const 4) .var) (.const 3)) 2)
        (.add (.pow (.add (.mul (.const 2) .var) (.const 1)) 2)
          (.add (.pow (.add (.mul (.const 2) .var) (.const 1)) 2) (.const 0))))) rfl

theorem psl2_mod1_cubic_exact_gain (k : Nat) (common : List Nat) :
    sumPow (psl2_mod1_twisted_excess k ++ common) 3 =
    sumPow (psl2_mod1_untwisted_excess k ++ common) 3 + (24 * k ^ 2 + 24 * k + 4) := by
  rw [sumPow_append, sumPow_append]
  have h : sumPow (psl2_mod1_twisted_excess k) 3 =
      sumPow (psl2_mod1_untwisted_excess k) 3 + (24 * k ^ 2 + 24 * k + 4) := by
    dsimp only [psl2_mod1_twisted_excess, psl2_mod1_untwisted_excess, sumPow]
    exact nat_poly1_eq k
      (.add (.pow (.add (.mul (.const 4) .var) (.const 2)) 3)
        (.add (.pow (.mul (.const 2) .var) 3)
          (.add (.pow (.mul (.const 2) .var) 3) (.const 0))))
      (.add
        (.add (.pow (.const 1) 3)
          (.add (.pow (.add (.mul (.const 4) .var) (.const 1)) 3)
            (.add (.pow (.add (.mul (.const 2) .var) (.const 1)) 3)
              (.add (.pow (.add (.mul (.const 2) .var) (.const 1)) 3) (.const 0)))))
        (.add (.add (.mul (.const 24) (.pow .var 2)) (.mul (.const 24) .var)) (.const 4))) rfl
  rw [h, Nat.add_assoc, Nat.add_comm (24 * k ^ 2 + 24 * k + 4) (sumPow common 3), ← Nat.add_assoc]

theorem psl2_mod3_cubic_exact_drop (k : Nat) (common : List Nat) :
    sumPow (psl2_mod3_untwisted_excess k ++ common) 3 =
    sumPow (psl2_mod3_twisted_excess k ++ common) 3 + (24 * k ^ 2 + 24 * k + 6) := by
  rw [sumPow_append, sumPow_append]
  have h : sumPow (psl2_mod3_untwisted_excess k) 3 =
      sumPow (psl2_mod3_twisted_excess k) 3 + (24 * k ^ 2 + 24 * k + 6) := by
    dsimp only [psl2_mod3_untwisted_excess, psl2_mod3_twisted_excess, sumPow]
    exact nat_poly1_eq k
      (.add (.pow (.const 1) 3)
        (.add (.pow (.add (.mul (.const 4) .var) (.const 3)) 3)
          (.add (.pow (.add (.mul (.const 2) .var) (.const 1)) 3)
            (.add (.pow (.add (.mul (.const 2) .var) (.const 1)) 3) (.const 0)))))
      (.add
        (.add (.pow (.add (.mul (.const 4) .var) (.const 2)) 3)
          (.add (.pow (.add (.mul (.const 2) .var) (.const 2)) 3)
            (.add (.pow (.add (.mul (.const 2) .var) (.const 2)) 3) (.const 0))))
        (.add (.add (.mul (.const 24) (.pow .var 2)) (.mul (.const 24) .var)) (.const 6))) rfl
  rw [h, Nat.add_assoc, Nat.add_comm (24 * k ^ 2 + 24 * k + 6) (sumPow common 3), ← Nat.add_assoc]

theorem psl2_mod1_quartic_exact_gain (k : Nat) (common : List Nat) :
    sumPow (psl2_mod1_twisted_excess k ++ common) 4 =
    sumPow (psl2_mod1_untwisted_excess k ++ common) 4 + 3 * (4 * k + 1) * (4 * k + 2) ^ 2 := by
  rw [sumPow_append, sumPow_append]
  have h : sumPow (psl2_mod1_twisted_excess k) 4 =
      sumPow (psl2_mod1_untwisted_excess k) 4 + 3 * (4 * k + 1) * (4 * k + 2) ^ 2 := by
    dsimp only [psl2_mod1_twisted_excess, psl2_mod1_untwisted_excess, sumPow]
    exact nat_poly1_eq k
      (.add (.pow (.add (.mul (.const 4) .var) (.const 2)) 4)
        (.add (.pow (.mul (.const 2) .var) 4)
          (.add (.pow (.mul (.const 2) .var) 4) (.const 0))))
      (.add
        (.add (.pow (.const 1) 4)
          (.add (.pow (.add (.mul (.const 4) .var) (.const 1)) 4)
            (.add (.pow (.add (.mul (.const 2) .var) (.const 1)) 4)
              (.add (.pow (.add (.mul (.const 2) .var) (.const 1)) 4) (.const 0)))))
        (.mul (.mul (.const 3) (.add (.mul (.const 4) .var) (.const 1)))
              (.pow (.add (.mul (.const 4) .var) (.const 2)) 2))) rfl
  rw [h, Nat.add_assoc, Nat.add_comm (3 * (4 * k + 1) * (4 * k + 2) ^ 2) (sumPow common 4),
      ← Nat.add_assoc]

theorem psl2_mod3_quartic_exact_drop (k : Nat) (common : List Nat) :
    sumPow (psl2_mod3_untwisted_excess k ++ common) 4 =
    sumPow (psl2_mod3_twisted_excess k ++ common) 4 + 3 * (4 * k + 3) * (4 * k + 2) ^ 2 := by
  rw [sumPow_append, sumPow_append]
  have h : sumPow (psl2_mod3_untwisted_excess k) 4 =
      sumPow (psl2_mod3_twisted_excess k) 4 + 3 * (4 * k + 3) * (4 * k + 2) ^ 2 := by
    dsimp only [psl2_mod3_untwisted_excess, psl2_mod3_twisted_excess, sumPow]
    exact nat_poly1_eq k
      (.add (.pow (.const 1) 4)
        (.add (.pow (.add (.mul (.const 4) .var) (.const 3)) 4)
          (.add (.pow (.add (.mul (.const 2) .var) (.const 1)) 4)
            (.add (.pow (.add (.mul (.const 2) .var) (.const 1)) 4) (.const 0)))))
      (.add
        (.add (.pow (.add (.mul (.const 4) .var) (.const 2)) 4)
          (.add (.pow (.add (.mul (.const 2) .var) (.const 2)) 4)
            (.add (.pow (.add (.mul (.const 2) .var) (.const 2)) 4) (.const 0))))
        (.mul (.mul (.const 3) (.add (.mul (.const 4) .var) (.const 3)))
              (.pow (.add (.mul (.const 4) .var) (.const 2)) 2))) rfl
  rw [h, Nat.add_assoc, Nat.add_comm (3 * (4 * k + 3) * (4 * k + 2) ^ 2) (sumPow common 4),
      ← Nat.add_assoc]

/-- Exact Strict Sign-Flip Corollary across ALL k : Nat for the Frobenius-Schur excess lists. -/
theorem psl2_quadratic_reciprocity_sign_flip (k : Nat) (c1 c3 : List Nat) :
    sumPow (psl2_mod1_untwisted_excess k ++ c1) 4 <
      sumPow (psl2_mod1_twisted_excess k ++ c1) 4 ∧
    sumPow (psl2_mod3_twisted_excess k ++ c3) 4 <
      sumPow (psl2_mod3_untwisted_excess k ++ c3) 4 := by
  have hsq_pos : (4 * k + 2) ^ 2 > 0 :=
    Nat.mul_pos (Nat.mul_pos (Nat.succ_pos 0) (Nat.succ_pos (4 * k + 1)))
                (Nat.succ_pos (4 * k + 1))
  constructor
  · rw [psl2_mod1_quartic_exact_gain]
    have hpos : 3 * (4 * k + 1) * (4 * k + 2) ^ 2 > 0 :=
      Nat.mul_pos (Nat.mul_pos (Nat.succ_pos 2) (Nat.succ_pos (4 * k))) hsq_pos
    exact nat_add_le_add_left hpos _
  · rw [psl2_mod3_quartic_exact_drop]
    have hpos : 3 * (4 * k + 3) * (4 * k + 2) ^ 2 > 0 :=
      Nat.mul_pos (Nat.mul_pos (Nat.succ_pos 2) (Nat.succ_pos (4 * k + 2))) hsq_pos
    exact nat_add_le_add_left hpos _

-- =========================================================================
-- 3. END-TO-END LEAN 4 KERNEL VERIFICATION OF A_7 INGLETON VIOLATION
--    (All 42 explicit even permutations of {0..6}, ZERO axioms & ZERO decide!)
-- =========================================================================

private def natEqB : Nat → Nat → Bool
  | 0, 0 => true
  | 0, _ + 1 => false
  | _ + 1, 0 => false
  | a + 1, b + 1 => natEqB a b

private def natGtB : Nat → Nat → Bool
  | 0, _ => false
  | _ + 1, 0 => true
  | a + 1, b + 1 => natGtB a b

private def listNatEqB : List Nat → List Nat → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | a :: as, b :: bs => natEqB a b && listNatEqB as bs

private def memNatB (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => natEqB x y || memNatB x ys

private def memPermB (p : List Nat) : List (List Nat) → Bool
  | [] => false
  | q :: qs => listNatEqB p q || memPermB p qs

private def allB {α : Type} (f : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => f x && allB f xs

private def isEvenNatB : Nat → Bool
  | 0 => true
  | 1 => false
  | n + 2 => isEvenNatB n

/-- Identity permutation on {0..6}. -/
def idPerm7 : List Nat := [0, 1, 2, 3, 4, 5, 6]

/-- Composition of two permutations of {0..6}: (p ∘ q)(i) = p[q[i]] via `listGetD`. -/
def compPerm7 (p q : List Nat) : List Nat :=
  q.map (fun idx => listGetD p idx 99)

/-- Check that `p` is a bijection on {0..6}. -/
def isPerm7 (p : List Nat) : Bool :=
  natEqB p.length 7 && allB (fun k => memNatB k p) [0, 1, 2, 3, 4, 5, 6]

/-- Count inversions of a list of natural numbers. -/
def countInversions : List Nat → Nat
  | [] => 0
  | x :: xs => (xs.filter (fun y => natGtB x y)).length + countInversions xs

/-- Check that `p` is an EVEN permutation (i.e., belongs to the finite simple group A_7). -/
def isEvenPerm7 (p : List Nat) : Bool :=
  isPerm7 p && isEvenNatB (countInversions p)

private def findTargetIdx (p : List Nat) (target : Nat) : List Nat → Nat
  | [] => 99
  | i :: is =>
    match natEqB (listGetD p i 99) target with
    | true => i
    | false => findTargetIdx p target is

/-- Explicit inverse of a permutation of {0..6}. -/
def invPerm7 (p : List Nat) : List Nat :=
  [0, 1, 2, 3, 4, 5, 6].map (fun target => findTargetIdx p target [0, 1, 2, 3, 4, 5, 6])

/-- Check that a list of permutations has no duplicate elements. -/
def isNodupPermB : List (List Nat) → Bool
  | [] => true
  | x :: xs => (!memPermB x xs) && isNodupPermB xs

/-- Exact finite subgroup predicate inside A_7:
    non-duplicated, all elements are valid even permutations in A_7, contains id,
    closed under composition and inverses. -/
def isFiniteSubgroupOfA7 (H : List (List Nat)) : Bool :=
  isNodupPermB H &&
  memPermB idPerm7 H &&
  allB isEvenPerm7 H &&
  allB (fun p => memPermB (invPerm7 p) H && listNatEqB (compPerm7 p (invPerm7 p)) idPerm7) H &&
  allB (fun p => allB (fun q => memPermB (compPerm7 p q) H) H) H

/-- Exact list intersection (preserves nodup whenever first argument is nodup). -/
def listInter (A B : List (List Nat)) : List (List Nat) :=
  A.filter (fun x => memPermB x B)

/-- Four explicit non-normal subgroups of the finite simple group A_7 (via S_5 -> A_7 parity lift):
    H1 ~= S_3 (order 6), H2 ~= F_20 (order 20), H3 ~= D_8 (order 8), H4 ~= D_8 (order 8). -/
def a7H1 : List (List Nat) := [
  [0, 1, 2, 3, 4, 5, 6],
  [0, 3, 4, 1, 2, 5, 6],
  [2, 1, 4, 3, 0, 5, 6],
  [2, 3, 0, 1, 4, 5, 6],
  [4, 1, 0, 3, 2, 5, 6],
  [4, 3, 2, 1, 0, 5, 6]
]

def a7H2 : List (List Nat) := [
  [0, 1, 2, 3, 4, 5, 6],
  [0, 2, 3, 4, 1, 6, 5],
  [0, 3, 4, 1, 2, 5, 6],
  [0, 4, 1, 2, 3, 6, 5],
  [1, 0, 3, 2, 4, 5, 6],
  [1, 2, 4, 0, 3, 5, 6],
  [1, 3, 2, 4, 0, 6, 5],
  [1, 4, 0, 3, 2, 6, 5],
  [2, 0, 4, 3, 1, 6, 5],
  [2, 1, 0, 4, 3, 5, 6],
  [2, 3, 1, 0, 4, 6, 5],
  [2, 4, 3, 1, 0, 5, 6],
  [3, 0, 1, 4, 2, 5, 6],
  [3, 1, 4, 2, 0, 6, 5],
  [3, 2, 0, 1, 4, 6, 5],
  [3, 4, 2, 0, 1, 5, 6],
  [4, 0, 2, 1, 3, 6, 5],
  [4, 1, 3, 0, 2, 6, 5],
  [4, 2, 1, 3, 0, 5, 6],
  [4, 3, 0, 2, 1, 5, 6]
]

def a7H3 : List (List Nat) := [
  [0, 1, 2, 3, 4, 5, 6],
  [0, 4, 2, 3, 1, 6, 5],
  [1, 0, 2, 4, 3, 5, 6],
  [1, 3, 2, 4, 0, 6, 5],
  [3, 1, 2, 0, 4, 6, 5],
  [3, 4, 2, 0, 1, 5, 6],
  [4, 0, 2, 1, 3, 6, 5],
  [4, 3, 2, 1, 0, 5, 6]
]

def a7H4 : List (List Nat) := [
  [0, 1, 2, 3, 4, 5, 6],
  [0, 1, 3, 2, 4, 6, 5],
  [1, 0, 2, 3, 4, 6, 5],
  [1, 0, 3, 2, 4, 5, 6],
  [2, 3, 0, 1, 4, 5, 6],
  [2, 3, 1, 0, 4, 6, 5],
  [3, 2, 0, 1, 4, 6, 5],
  [3, 2, 1, 0, 4, 5, 6]
]

/-- HEADLINE THEOREM 29 (End-to-End Zero-Axiom Lean-Kernel A_7 Subgroup Closure Verification):
    All four explicit lists a7H1, a7H2, a7H3, a7H4 are verified by pure kernel `rfl` reduction
    to be duplicate-free finite subgroups of A_7. -/
theorem a7_subgroups_valid_even_and_closed :
    isFiniteSubgroupOfA7 a7H1 = true ∧
    isFiniteSubgroupOfA7 a7H2 = true ∧
    isFiniteSubgroupOfA7 a7H3 = true ∧
    isFiniteSubgroupOfA7 a7H4 = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- HEADLINE THEOREM 30 (End-to-End Zero-Axiom Lean-Kernel A_7 Ingleton Violation):
    Computed directly from the four verified A_7 subgroups and their exact list
    intersections, the exact Ingleton inequality is STRICTLY VIOLATED (120 < 128). -/
theorem a7_ingleton_end_to_end_violation :
    a7H1.length = 6 ∧ a7H2.length = 20 ∧ a7H3.length = 8 ∧ a7H4.length = 8 ∧
    (listInter a7H1 a7H2).length = 2 ∧
    (listInter a7H1 a7H3).length = 2 ∧
    (listInter a7H1 a7H4).length = 2 ∧
    (listInter a7H2 a7H3).length = 4 ∧
    (listInter a7H2 a7H4).length = 4 ∧
    (listInter a7H3 a7H4).length = 1 ∧
    (listInter (listInter a7H1 a7H2) a7H3).length = 1 ∧
    (listInter (listInter a7H1 a7H2) a7H4).length = 1 ∧
    a7H1.length * a7H2.length * (listInter a7H3 a7H4).length *
      (listInter (listInter a7H1 a7H2) a7H3).length *
      (listInter (listInter a7H1 a7H2) a7H4).length <
    (listInter a7H1 a7H3).length * (listInter a7H2 a7H3).length *
      (listInter a7H1 a7H4).length * (listInter a7H2 a7H4).length *
      (listInter a7H1 a7H2).length :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   nat_le_of_ble_clean rfl⟩

-- =========================================================================
-- 4. Arithmetic Certificates on First-Principles Computed Simple Group Spectra
-- =========================================================================

/-- Arithmetic certificate on V_4 twisted degree spectrum [2] (r = 1 central-type collapse). -/
theorem cert_V4_central_type_collapse :
    sumSq [2] = 4 ∧ sumPow [2] 4 = (sumSq [2]) ^ 2 ∧
    sumPow [2] 4 = (sumSq [2] - 0 * 2 ^ 2) ^ 2 + 0 * 2 ^ 4 :=
  ⟨rfl, forcing_pinch_collapse_r_eq_1 2, rfl⟩

private theorem dvd_of_mul_witness (m q d : Nat) (h : d = m * q) : m ∣ d := ⟨q, h⟩

/-- Arithmetic certificate on A_5 = PSL(2, 5) spectra (m = 1, 2). -/
theorem cert_A5_forcing_and_leakage_free :
    sumSq [1, 3, 3, 4, 5] = 60 ∧
    sumSq [2, 2, 4, 6] = 60 ∧
    1 ∉ ([2, 2, 4, 6] : List Nat) ∧
    (sumSq [2, 2, 4, 6]) ^ 2 < ([2, 2, 4, 6] : List Nat).length * sumPow [2, 2, 4, 6] 4 ∧
    sumPow [1, 3, 3, 4, 5] 4 < sumPow [2, 2, 4, 6] 4 := by
  refine ⟨rfl, rfl, ?_, ?_, nat_le_of_ble_clean rfl⟩
  · refine chisel_forbids_one_dim_leakage [2, 2, 4, 6] 2 (nat_le_of_ble_clean rfl) ?_
    intro d hd
    rcases list_mem_cons hd with rfl | hd
    · exact ⟨1, rfl⟩
    · rcases list_mem_cons hd with rfl | hd
      · exact ⟨1, rfl⟩
      · rcases list_mem_cons hd with rfl | hd
        · exact ⟨2, rfl⟩
        · rw [list_mem_singleton hd]; exact ⟨3, rfl⟩
  · exact forcing_strict_gap_of_distinct_degs [2, 2, 4, 6] 2 6
      (.head _) (.tail _ (.tail _ (.tail _ (.head _))))
      (fun h => Bool.noConfusion (by change natEqB 2 6 = natEqB 6 6; rw [h]))

/-- Arithmetic certificate on PSL(2, 7) = Aut(Fano) spectra (refutes naive monotonicity). -/
theorem cert_PSL2_7_refutes_naive_monotonicity :
    sumSq [1, 3, 3, 6, 7, 8] = 168 ∧
    sumSq [4, 4, 6, 6, 8] = 168 ∧
    1 ∉ ([4, 4, 6, 6, 8] : List Nat) ∧
    sumPow [4, 4, 6, 6, 8] 3 < sumPow [1, 3, 3, 6, 7, 8] 3 ∧
    sumPow [4, 4, 6, 6, 8] 4 < sumPow [1, 3, 3, 6, 7, 8] 4 := by
  refine ⟨rfl, rfl, ?_, nat_le_of_ble_clean rfl, nat_le_of_ble_clean rfl⟩
  refine chisel_forbids_one_dim_leakage [4, 4, 6, 6, 8] 2 (nat_le_of_ble_clean rfl) ?_
  intro d hd
  rcases list_mem_cons hd with rfl | hd
  · exact ⟨2, rfl⟩
  · rcases list_mem_cons hd with rfl | hd
    · exact ⟨2, rfl⟩
    · rcases list_mem_cons hd with rfl | hd
      · exact ⟨3, rfl⟩
      · rcases list_mem_cons hd with rfl | hd
        · exact ⟨3, rfl⟩
        · rw [list_mem_singleton hd]; exact ⟨4, rfl⟩

/-- Arithmetic certificate on Universal Schur Cover 6.A_6 four-gear spectra (m = 1, 2, 3, 6). -/
theorem cert_6A6_four_gear_chisel :
    let d1 := [1, 5, 5, 8, 8, 9, 10]
    let d2 := [4, 4, 8, 8, 10, 10]
    let d3 := [3, 3, 6, 9, 15]
    let d6 := [6, 6, 12, 12]
    sumSq d1 = 360 ∧ sumSq d2 = 360 ∧ sumSq d3 = 360 ∧ sumSq d6 = 360 ∧
    d6.length < d3.length ∧ d3.length < d2.length ∧ d2.length < d1.length ∧
    (∀ d, d ∈ d2 → 2 ∣ d) ∧ (∀ d, d ∈ d3 → 3 ∣ d) ∧ (∀ d, d ∈ d6 → 6 ∣ d) ∧
    1 ∉ d2 ∧ 1 ∉ d3 ∧ 1 ∉ d6 ∧
    sumPow d6 4 < sumPow d3 4 := by
  have hd2 : ∀ d, d ∈ ([4, 4, 8, 8, 10, 10] : List Nat) → 2 ∣ d := by
    intro d hd
    rcases list_mem_cons hd with rfl | hd
    · exact ⟨2, rfl⟩
    · rcases list_mem_cons hd with rfl | hd
      · exact ⟨2, rfl⟩
      · rcases list_mem_cons hd with rfl | hd
        · exact ⟨4, rfl⟩
        · rcases list_mem_cons hd with rfl | hd
          · exact ⟨4, rfl⟩
          · rcases list_mem_cons hd with rfl | hd
            · exact ⟨5, rfl⟩
            · rw [list_mem_singleton hd]; exact ⟨5, rfl⟩
  have hd3 : ∀ d, d ∈ ([3, 3, 6, 9, 15] : List Nat) → 3 ∣ d := by
    intro d hd
    rcases list_mem_cons hd with rfl | hd
    · exact ⟨1, rfl⟩
    · rcases list_mem_cons hd with rfl | hd
      · exact ⟨1, rfl⟩
      · rcases list_mem_cons hd with rfl | hd
        · exact ⟨2, rfl⟩
        · rcases list_mem_cons hd with rfl | hd
          · exact ⟨3, rfl⟩
          · rw [list_mem_singleton hd]; exact ⟨5, rfl⟩
  have hd6 : ∀ d, d ∈ ([6, 6, 12, 12] : List Nat) → 6 ∣ d := by
    intro d hd
    rcases list_mem_cons hd with rfl | hd
    · exact ⟨1, rfl⟩
    · rcases list_mem_cons hd with rfl | hd
      · exact ⟨1, rfl⟩
      · rcases list_mem_cons hd with rfl | hd
        · exact ⟨2, rfl⟩
        · rw [list_mem_singleton hd]; exact ⟨2, rfl⟩
  exact ⟨rfl, rfl, rfl, rfl,
         nat_le_of_ble_clean rfl, nat_le_of_ble_clean rfl, nat_le_of_ble_clean rfl,
         hd2, hd3, hd6,
         chisel_forbids_one_dim_leakage _ 2 (nat_le_of_ble_clean rfl) hd2,
         chisel_forbids_one_dim_leakage _ 3 (nat_le_of_ble_clean rfl) hd3,
         chisel_forbids_one_dim_leakage _ 6 (nat_le_of_ble_clean rfl) hd6,
         nat_le_of_ble_clean rfl⟩

/-- Arithmetic certificate on PSL(2, 11) (q = 3 mod 4 drop) and PSL(2, 13) (q = 1 mod 4 gain). -/
theorem cert_PSL2_11_and_PSL2_13_sign_flip :
    let u11 := [1, 5, 5, 10, 10, 11, 12, 12]
    let t11 := [6, 6, 10, 10, 10, 12, 12]
    let u13 := [1, 7, 7, 12, 12, 12, 13, 14, 14]
    let t13 := [6, 6, 12, 12, 12, 14, 14, 14]
    sumSq u11 = 660 ∧ sumSq t11 = 660 ∧
    sumPow t11 4 + 3 * 11 * 10 ^ 2 = sumPow u11 4 ∧
    sumSq u13 = 1092 ∧ sumSq t13 = 1092 ∧
    sumPow t13 4 = sumPow u13 4 + 3 * 13 * 14 ^ 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end COTG
