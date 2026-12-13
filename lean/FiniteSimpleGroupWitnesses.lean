import GroupCohomologyObstruction
import ModularLatticeDiversity
import BidirectionalForcingChisel

/-!
# Module 5: Concrete Central Extensions (D_8 & Q_8), Infinite-Family PSL(2, q)
# Quadratic-Reciprocity Polynomial Identities, End-to-End Lean-Kernel A_7 Ingleton
# Violation, and Finite Simple Group Spectral Certificates

Zero-import Lean 4.36.0 formalization (no Mathlib, no Std, no sorry, no native_decide,
no custom axioms).

Epistemic Layer Classification inside this Module:
  * TIER A (End-to-End Lean Kernel Proofs):
      1. Explicit V_4 = Bool x Bool with BOTH non-cohomologous mu_2-extensions:
         - D_8 (real Pauli X, Z cover via `v4SympCocycle`), instantiated as a concrete
           `CentralExtension` (`d8CentralExt`), with `ProjectiveDetWitness` at d = 2,
           and `NormalSubgroup` non-vacuity instance (`v4TrivialNormal`);
         - Q_8 (quaternion cover via `v4Q8Cocycle`), proved non-coboundary via flux.
      2. Pushforward non-coboundary theorem (`v4_symp_forbids_dim_one_over_any_extension`):
         for EVERY injective homomorphism phi : mu_2 -> B (including mu_2 -> C^*),
         no 1-dimensional B-valued projective representation exists.
      3. End-to-end Lean-kernel A_7 Finite Simple Group Ingleton Violation
         (`a7_subgroups_valid_even_and_closed` & `a7_ingleton_end_to_end_violation`):
         explicitly encodes all 42 permutations of {0..6} forming (H1=S_3, H2=F_20,
         H3=D_8, H4=D_8) inside A_7, proving inside Lean (without `native_decide`) that
         every element is a valid even bijection, each list is duplicate-free, contains
         id, and is closed under composition and inverses, with exact intersection sizes
         giving 120 < 128 (ratio 15/16 < 1 => Ing = log_2(15/16) < 0).
  * TIER A/C BRIDGE (Exact Polynomial Identities on Classical Frobenius-Schur Excess Lists):
      4. `psl2_mod1_*`, `psl2_mod3_*`, `psl2_quadratic_reciprocity_sign_flip`:
         proves unconditionally for all k : Nat (with k >= 1 matching simple odd prime
         powers q = 4k+1 >= 5, q = 4k+3 >= 7; k = 0 in mod3 matches q = 3, PSL(2,3) ~= A_4)
         exact Plancherel conservation and exact cubic/quartic spectral-moment shifts
         (Frobenius-Schur character table of SL(2, q) is a classical external input).
  * TIER B/A ARITHMETIC CERTIFICATES (Checks on First-Principles Python-Computed Spectra):
      5. `cert_A5`, `cert_PSL2_7`, `cert_6A6`, `cert_PSL2_11`, `cert_PSL2_13`:
         exact kernel arithmetic checks on the projective degree multisets computed from
         first-principles matrix group multiplication tables in `python/`.
-/

namespace COTG

-- =========================================================================
-- 1. Concrete Non-Abelian Central Extensions of V_4: D_8 (Pauli) & Q_8
-- =========================================================================

/-- Klein four-group V_4 = Bool x Bool under componentwise XOR. -/
def v4Group : GroupStruct (Bool × Bool) where
  mul := fun a b => (xor a.1 b.1, xor a.2 b.2)
  one := (false, false)
  inv := fun a => a
  mul_assoc := by intro a b c; cases a; cases b; cases c; simp_all
  one_mul := by intro a; cases a; simp
  mul_one := by intro a; cases a; simp
  mul_left_inv := by intro a; cases a; simp
  mul_right_inv := by intro a; cases a; simp

/-- Phase group mu_2 = {+1, -1} encoded as Bool (false = +1, true = -1) under XOR. -/
def mu2Abelian : AbelianGroup Bool where
  mul := xor
  one := false
  inv := id
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  one_mul := by intro a; cases a <;> rfl
  mul_one := by intro a; cases a <;> rfl
  mul_left_inv := by intro a; cases a <;> rfl
  mul_right_inv := by intro a; cases a <;> rfl
  mul_comm := by intro a b; cases a <;> cases b <;> rfl

/-- Real Pauli / Dihedral D_8 2-cocycle on V_4:
    alpha_D8((a1, a2), (b1, b2)) = a1 && b2 (corresponding to X^2 = Z^2 = I, XZ = -ZX).
    Over mu_2 this defines the dihedral cover D_8 (2 elements of order 4); over C^* it
    becomes cohomologous to Q_8 via scaling the (1,0),(0,1) sections by i. -/
def v4SympCocycle : TwoCocycle v4Group mu2Abelian where
  val := fun a b => a.1 && b.2
  cocycle_law := by
    intro a b c
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; rcases c with ⟨c1, c2⟩
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
  norm_left := by intro g; rfl
  norm_right := by intro g; rcases g with ⟨g1, g2⟩; cases g1 <;> rfl

/-- Quaternion Q_8 2-cocycle on V_4:
    alpha_Q8((a1, a2), (b1, b2)) = (a1 && b1) ^^ (a2 && b2) ^^ (a1 && b2)
    (corresponding to i^2 = j^2 = k^2 = -1, ij = -ji; 6 elements of order 4). -/
def v4Q8Cocycle : TwoCocycle v4Group mu2Abelian where
  val := fun a b => xor (xor (a.1 && b.1) (a.2 && b.2)) (a.1 && b.2)
  cocycle_law := by
    intro a b c
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; rcases c with ⟨c1, c2⟩
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
  norm_left := by intro g; rcases g with ⟨g1, g2⟩; cases g1 <;> cases g2 <;> rfl
  norm_right := by intro g; rcases g with ⟨g1, g2⟩; cases g1 <;> cases g2 <;> rfl

/-- Explicit 8-element dihedral group D_8 = mu_2 x_{alpha_D8} V_4 on (Bool x (Bool x Bool)). -/
def d8Group : GroupStruct (Bool × (Bool × Bool)) where
  mul := fun x y => (xor (xor x.1 y.1) (v4SympCocycle.val x.2 y.2), v4Group.mul x.2 y.2)
  one := (false, (false, false))
  inv := fun x => (xor x.1 (v4SympCocycle.val x.2 x.2), x.2)
  mul_assoc := by
    intro a b c
    rcases a with ⟨za, ⟨a1, a2⟩⟩; rcases b with ⟨zb, ⟨b1, b2⟩⟩; rcases c with ⟨zc, ⟨c1, c2⟩⟩
    cases za <;> cases a1 <;> cases a2 <;> cases zb <;> cases b1 <;> cases b2 <;>
    cases zc <;> cases c1 <;> cases c2 <;> rfl
  one_mul := by
    intro a; rcases a with ⟨za, ⟨a1, a2⟩⟩
    cases za <;> cases a1 <;> cases a2 <;> rfl
  mul_one := by
    intro a; rcases a with ⟨za, ⟨a1, a2⟩⟩
    cases za <;> cases a1 <;> cases a2 <;> rfl
  mul_left_inv := by
    intro a; rcases a with ⟨za, ⟨a1, a2⟩⟩
    cases za <;> cases a1 <;> cases a2 <;> rfl
  mul_right_inv := by
    intro a; rcases a with ⟨za, ⟨a1, a2⟩⟩
    cases za <;> cases a1 <;> cases a2 <;> rfl

/-- Explicit 8-element quaternion group Q_8 = mu_2 x_{alpha_Q8} V_4 on (Bool x (Bool x Bool)). -/
def q8Group : GroupStruct (Bool × (Bool × Bool)) where
  mul := fun x y => (xor (xor x.1 y.1) (v4Q8Cocycle.val x.2 y.2), v4Group.mul x.2 y.2)
  one := (false, (false, false))
  inv := fun x => (xor x.1 (v4Q8Cocycle.val x.2 x.2), x.2)
  mul_assoc := by
    intro a b c
    rcases a with ⟨za, ⟨a1, a2⟩⟩; rcases b with ⟨zb, ⟨b1, b2⟩⟩; rcases c with ⟨zc, ⟨c1, c2⟩⟩
    cases za <;> cases a1 <;> cases a2 <;> cases zb <;> cases b1 <;> cases b2 <;>
    cases zc <;> cases c1 <;> cases c2 <;> rfl
  one_mul := by
    intro a; rcases a with ⟨za, ⟨a1, a2⟩⟩
    cases za <;> cases a1 <;> cases a2 <;> rfl
  mul_one := by
    intro a; rcases a with ⟨za, ⟨a1, a2⟩⟩
    cases za <;> cases a1 <;> cases a2 <;> rfl
  mul_left_inv := by
    intro a; rcases a with ⟨za, ⟨a1, a2⟩⟩
    cases za <;> cases a1 <;> cases a2 <;> rfl
  mul_right_inv := by
    intro a; rcases a with ⟨za, ⟨a1, a2⟩⟩
    cases za <;> cases a1 <;> cases a2 <;> rfl

/-- Concrete non-vacuity instance of `CentralExtension`: 1 -> mu_2 -> D_8 -> V_4 -> 1. -/
def d8CentralExt :
    CentralExtension (Bool × Bool) (Bool × (Bool × Bool)) Bool v4Group d8Group mu2Abelian where
  ι := fun z => (z, (false, false))
  π := fun e => e.2
  sec := fun g => (false, g)
  ι_inj := fun z1 z2 h => by cases z1 <;> cases z2 <;> simp_all
  ι_mul := fun z1 z2 => by cases z1 <;> cases z2 <;> rfl
  ι_one := rfl
  ι_central := fun z e => by
    rcases e with ⟨ze, ⟨e1, e2⟩⟩
    cases z <;> cases ze <;> cases e1 <;> cases e2 <;> rfl
  π_mul := fun _ _ => rfl
  π_one := rfl
  π_sec := fun _ => rfl
  sec_one := rfl
  exact_ker := fun e h => ⟨e.1, by rcases e with ⟨ze, g⟩; dsimp at h; rw [h]; rfl⟩
  cocycleVal := v4SympCocycle.val
  cocycle_spec := fun g h => by
    rcases g with ⟨g1, g2⟩; rcases h with ⟨h1, h2⟩
    cases g1 <;> cases g2 <;> cases h1 <;> cases h2 <;> rfl

/-- Concrete non-vacuity instance of `CentralExtension`: 1 -> mu_2 -> Q_8 -> V_4 -> 1. -/
def q8CentralExt :
    CentralExtension (Bool × Bool) (Bool × (Bool × Bool)) Bool v4Group q8Group mu2Abelian where
  ι := fun z => (z, (false, false))
  π := fun e => e.2
  sec := fun g => (false, g)
  ι_inj := fun z1 z2 h => by cases z1 <;> cases z2 <;> simp_all
  ι_mul := fun z1 z2 => by cases z1 <;> cases z2 <;> rfl
  ι_one := rfl
  ι_central := fun z e => by
    rcases e with ⟨ze, ⟨e1, e2⟩⟩
    cases z <;> cases ze <;> cases e1 <;> cases e2 <;> rfl
  π_mul := fun _ _ => rfl
  π_one := rfl
  π_sec := fun _ => rfl
  sec_one := rfl
  exact_ker := fun e h => ⟨e.1, by rcases e with ⟨ze, g⟩; dsimp at h; rw [h]; rfl⟩
  cocycleVal := v4Q8Cocycle.val
  cocycle_spec := fun g h => by
    rcases g with ⟨g1, g2⟩; rcases h with ⟨h1, h2⟩
    cases g1 <;> cases g2 <;> cases h1 <;> cases h2 <;> rfl

/-- Concrete non-vacuity instance of `ProjectiveDetWitness` at d = 2 (since alpha^2 = 1 in mu_2). -/
def v4SympDetWitness2 : ProjectiveDetWitness v4SympCocycle 2 where
  detMap := fun _ => false
  det_one := rfl
  det_law := fun g h => by
    rcases g with ⟨g1, g2⟩; rcases h with ⟨h1, h2⟩
    cases g1 <;> cases g2 <;> cases h1 <;> cases h2 <;> rfl

/-- Concrete non-vacuity instance of `NormalSubgroup` on V_4. -/
def v4TrivialNormal : NormalSubgroup v4Group where
  mem := fun x => x = v4Group.one
  mem_one := rfl
  mem_mul := fun a b ha hb => by rw [ha, hb]; rfl
  mem_inv := fun a ha => by rw [ha]; rfl
  mem_conj := fun x a ha => by rw [ha]; rcases x with ⟨x1, x2⟩; cases x1 <;> cases x2 <;> rfl

/-- Klein four-group V_4 as an `AbelianGroup`, used to witness `InjectiveAbelianHom`. -/
def v4Abelian : AbelianGroup (Bool × Bool) where
  toGroupStruct := v4Group
  mul_comm := by
    intro a b; rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl

/-- Concrete non-vacuity instance of `InjectiveAbelianHom`: proper embedding mu_2 -> V_4, z |-> (z, false). -/
def mu2ToV4Hom : InjectiveAbelianHom mu2Abelian v4Abelian where
  fn := fun z => (z, false)
  map_mul := fun x y => by cases x <;> cases y <;> rfl
  map_one := rfl
  inj := fun x y h => by cases x <;> cases y <;> simp_all

/-- Both D_8 and Q_8 cocycles have non-trivial commuting flux on ((1,0), (0,1)),
    hence neither is a coboundary over mu_2 OR over ANY over-group B (including C^*)! -/
theorem v4_symp_flux_nontrivial :
    commFlux v4SympCocycle (true, false) (false, true) = true := rfl

theorem v4_q8_flux_nontrivial :
    commFlux v4Q8Cocycle (true, false) (false, true) = true := rfl

theorem v4_symp_not_coboundary : ¬ IsCoboundary v4SympCocycle :=
  nontrivial_flux_forces_noncoboundary (g := (true, false)) (h := (false, true)) rfl (by decide)

theorem v4_q8_not_coboundary : ¬ IsCoboundary v4Q8Cocycle :=
  nontrivial_flux_forces_noncoboundary (g := (true, false)) (h := (false, true)) rfl (by decide)

/-- HEADLINE THEOREM 25b (Coefficient-Overgroup Strengthening, solving mu_2 -> C^*):
    For EVERY abelian group B and EVERY injective homomorphism phi : mu_2 -> B
    (in particular mu_2 -> C^*), the pushed-forward symplectic cocycle is NOT a
    coboundary in H^2(V_4, B) and forbids EVERY 1D B-valued projective representation! -/
theorem v4_symp_forbids_dim_one_over_any_extension {B : Type} {gB : AbelianGroup B}
    (φ : InjectiveAbelianHom mu2Abelian gB)
    (w : ProjectiveDetWitness (cocycleMap φ v4SympCocycle) 1) : False := by
  have hnc : ¬ IsCoboundary (cocycleMap φ v4SympCocycle) :=
    commFlux_pushforward_noncoboundary φ (g := (true, false)) (h := (false, true)) rfl (by decide)
  exact nontrivial_cocycle_forbids_dim_one hnc w

-- =========================================================================
-- 2. INFINITE-FAMILY POLYNOMIAL IDENTITIES FOR PSL(2, q) (Frobenius-Schur Excess)
-- =========================================================================

theorem sumPow_append (xs ys : List Nat) (p : Nat) :
    sumPow (xs ++ ys) p = sumPow xs p + sumPow ys p := by
  induction xs with
  | nil => simp [sumPow]
  | cons a as ih => simp [sumPow, ih, Nat.add_assoc]

/-- Frobenius-Schur excess degree lists for q = 4k + 1 (simple for k >= 1, q >= 5). -/
def psl2_mod1_untwisted_excess (k : Nat) : List Nat := [1, 4 * k + 1, 2 * k + 1, 2 * k + 1]
def psl2_mod1_twisted_excess (k : Nat) : List Nat := [4 * k + 2, 2 * k, 2 * k]

/-- Frobenius-Schur excess degree lists for q = 4k + 3 (simple for k >= 1, q >= 7; k=0 gives q=3, A_4). -/
def psl2_mod3_untwisted_excess (k : Nat) : List Nat := [1, 4 * k + 3, 2 * k + 1, 2 * k + 1]
def psl2_mod3_twisted_excess (k : Nat) : List Nat := [4 * k + 2, 2 * k + 2, 2 * k + 2]

private theorem pow2_linear (a b : Nat) :
    (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := nat_add_sq a b

private theorem pow3_add (a b : Nat) :
    (a + b) ^ 3 = a ^ 3 + 3 * a ^ 2 * b + 3 * a * b ^ 2 + b ^ 3 := by
  have h : (a + b) ^ 3 = (a + b) ^ 2 * (a + b) := rfl
  rw [h, nat_add_sq, Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  have t2 : 2 * a * b * a = 2 * (a * a * b) := by ac_rfl
  have t3 : 2 * a * b * b = 2 * (a * b * b) := by ac_rfl
  have t4 : b * b * a = a * b * b := by ac_rfl
  have t5 : 3 * (a * a) * b = 3 * (a * a * b) := by ac_rfl
  have t6 : 3 * a * (b * b) = 3 * (a * b * b) := by ac_rfl
  rw [t2, t3, t4, t5, t6]
  omega

private theorem pow4_add (a b : Nat) :
    (a + b) ^ 4 = a ^ 4 + 4 * a ^ 3 * b + 6 * a ^ 2 * b ^ 2 + 4 * a * b ^ 3 + b ^ 4 := by
  have h : (a + b) ^ 4 = (a + b) ^ 2 * (a + b) ^ 2 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
  rw [h, nat_add_sq, Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add,
      Nat.mul_add, Nat.mul_add, Nat.mul_add]
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  have e1 : a * a * (a * a) = a * a * a * a := by ac_rfl
  have e2 : a * a * (2 * a * b) = 2 * (a * a * a * b) := by ac_rfl
  have e3 : 2 * a * b * (a * a) = 2 * (a * a * a * b) := by ac_rfl
  have e4 : a * a * (b * b) = a * a * b * b := by ac_rfl
  have e5 : 2 * a * b * (2 * a * b) = 4 * (a * a * b * b) := by ac_rfl
  have e6 : b * b * (a * a) = a * a * b * b := by ac_rfl
  have e7 : 2 * a * b * (b * b) = 2 * (a * b * b * b) := by ac_rfl
  have e8 : b * b * (2 * a * b) = 2 * (a * b * b * b) := by ac_rfl
  have e9 : b * b * (b * b) = b * b * b * b := by ac_rfl
  have g1 : 4 * (a * a * a) * b = 4 * (a * a * a * b) := by ac_rfl
  have g2 : 6 * (a * a) * (b * b) = 6 * (a * a * b * b) := by ac_rfl
  have g3 : 4 * a * (b * b * b) = 4 * (a * b * b * b) := by ac_rfl
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, g1, g2, g3]
  omega

private theorem mul_pow_distrib (c x n : Nat) : (c * x) ^ n = c ^ n * x ^ n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, ih]
    ac_rfl

theorem psl2_mod1_plancherel_conserved (k : Nat) (common : List Nat) :
    sumSq (psl2_mod1_twisted_excess k ++ common) =
    sumSq (psl2_mod1_untwisted_excess k ++ common) := by
  simp only [sumSq, sumPow_append]
  congr 1
  simp only [psl2_mod1_twisted_excess, psl2_mod1_untwisted_excess, sumPow, Nat.add_zero]
  rw [pow2_linear (4 * k) 2, pow2_linear (4 * k) 1, pow2_linear (2 * k) 1]
  rw [mul_pow_distrib 4 k 2, mul_pow_distrib 2 k 2]
  omega

theorem psl2_mod3_plancherel_conserved (k : Nat) (common : List Nat) :
    sumSq (psl2_mod3_twisted_excess k ++ common) =
    sumSq (psl2_mod3_untwisted_excess k ++ common) := by
  simp only [sumSq, sumPow_append]
  congr 1
  simp only [psl2_mod3_twisted_excess, psl2_mod3_untwisted_excess, sumPow, Nat.add_zero]
  rw [pow2_linear (4 * k) 2, pow2_linear (2 * k) 2, pow2_linear (4 * k) 3, pow2_linear (2 * k) 1]
  rw [mul_pow_distrib 4 k 2, mul_pow_distrib 2 k 2]
  omega

theorem psl2_mod1_cubic_exact_gain (k : Nat) (common : List Nat) :
    sumPow (psl2_mod1_twisted_excess k ++ common) 3 =
    sumPow (psl2_mod1_untwisted_excess k ++ common) 3 + (24 * k ^ 2 + 24 * k + 4) := by
  simp only [sumPow_append]
  suffices h : sumPow (psl2_mod1_twisted_excess k) 3 =
      sumPow (psl2_mod1_untwisted_excess k) 3 + (24 * k ^ 2 + 24 * k + 4) by omega
  simp only [psl2_mod1_twisted_excess, psl2_mod1_untwisted_excess, sumPow, Nat.add_zero]
  rw [pow3_add (4 * k) 2, pow3_add (4 * k) 1, pow3_add (2 * k) 1]
  rw [mul_pow_distrib 4 k 3, mul_pow_distrib 4 k 2, mul_pow_distrib 2 k 3, mul_pow_distrib 2 k 2]
  have h43 : (4 : Nat) ^ 3 = 64 := rfl
  have h42 : (4 : Nat) ^ 2 = 16 := rfl
  have h23 : (2 : Nat) ^ 3 = 8 := rfl
  have h22 : (2 : Nat) ^ 2 = 4 := rfl
  rw [h43, h42, h23, h22]
  omega

theorem psl2_mod3_cubic_exact_drop (k : Nat) (common : List Nat) :
    sumPow (psl2_mod3_untwisted_excess k ++ common) 3 =
    sumPow (psl2_mod3_twisted_excess k ++ common) 3 + (24 * k ^ 2 + 24 * k + 6) := by
  simp only [sumPow_append]
  suffices h : sumPow (psl2_mod3_untwisted_excess k) 3 =
      sumPow (psl2_mod3_twisted_excess k) 3 + (24 * k ^ 2 + 24 * k + 6) by omega
  simp only [psl2_mod3_untwisted_excess, psl2_mod3_twisted_excess, sumPow, Nat.add_zero]
  rw [pow3_add (4 * k) 3, pow3_add (2 * k) 1, pow3_add (4 * k) 2, pow3_add (2 * k) 2]
  rw [mul_pow_distrib 4 k 3, mul_pow_distrib 4 k 2, mul_pow_distrib 2 k 3, mul_pow_distrib 2 k 2]
  have h43 : (4 : Nat) ^ 3 = 64 := rfl
  have h42 : (4 : Nat) ^ 2 = 16 := rfl
  have h23 : (2 : Nat) ^ 3 = 8 := rfl
  have h22 : (2 : Nat) ^ 2 = 4 := rfl
  rw [h43, h42, h23, h22]
  omega

theorem psl2_mod1_quartic_exact_gain (k : Nat) (common : List Nat) :
    sumPow (psl2_mod1_twisted_excess k ++ common) 4 =
    sumPow (psl2_mod1_untwisted_excess k ++ common) 4 + 3 * (4 * k + 1) * (4 * k + 2) ^ 2 := by
  simp only [sumPow_append]
  suffices h : sumPow (psl2_mod1_twisted_excess k) 4 =
      sumPow (psl2_mod1_untwisted_excess k) 4 + 3 * (4 * k + 1) * (4 * k + 2) ^ 2 by omega
  simp only [psl2_mod1_twisted_excess, psl2_mod1_untwisted_excess, sumPow, Nat.add_zero]
  rw [pow4_add (4 * k) 2, pow4_add (4 * k) 1, pow4_add (2 * k) 1, pow2_linear (4 * k) 2]
  rw [mul_pow_distrib 4 k 4, mul_pow_distrib 4 k 3, mul_pow_distrib 4 k 2,
      mul_pow_distrib 2 k 4, mul_pow_distrib 2 k 3, mul_pow_distrib 2 k 2]
  have h44 : (4 : Nat) ^ 4 = 256 := rfl
  have h43 : (4 : Nat) ^ 3 = 64 := rfl
  have h42 : (4 : Nat) ^ 2 = 16 := rfl
  have h23 : (2 : Nat) ^ 3 = 8 := rfl
  have h22 : (2 : Nat) ^ 2 = 4 := rfl
  rw [h44, h43, h42, h23, h22]
  have hrhs : 3 * (4 * k + 1) * (16 * k ^ 2 + 2 * (4 * k) * 2 + 2 ^ 2) =
      192 * k ^ 3 + 240 * k ^ 2 + 96 * k + 12 := by
    have hmul : (12 * k + 3) * (16 * k ^ 2 + 16 * k + 4) =
        192 * (k * k ^ 2) + 240 * (k * k) + 96 * k + 12 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
      have a1 : 12 * k * (16 * k ^ 2) = 192 * (k * k ^ 2) := by
        calc 12 * k * (16 * k ^ 2) = (12 * 16) * (k * k ^ 2) := by ac_rfl
        _ = 192 * (k * k ^ 2) := rfl
      have a2 : 12 * k * (16 * k) = 192 * (k * k) := by
        calc 12 * k * (16 * k) = (12 * 16) * (k * k) := by ac_rfl
        _ = 192 * (k * k) := rfl
      have a3 : 3 * (16 * k ^ 2) = 48 * (k * k) := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
        calc 3 * (16 * (k * k)) = (3 * 16) * (k * k) := by ac_rfl
        _ = 48 * (k * k) := rfl
      rw [a1, a2, a3]; omega
    have hk3 : k * k ^ 2 = k ^ 3 := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
    have hk2 : k * k = k ^ 2 := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    rw [hk3, hk2] at hmul
    have hpre : 3 * (4 * k + 1) = 12 * k + 3 := by omega
    have hmid : 16 * k ^ 2 + 2 * (4 * k) * 2 + 2 ^ 2 = 16 * k ^ 2 + 16 * k + 4 := by omega
    rw [hpre, hmid, hmul]
  rw [hrhs]
  omega

theorem psl2_mod3_quartic_exact_drop (k : Nat) (common : List Nat) :
    sumPow (psl2_mod3_untwisted_excess k ++ common) 4 =
    sumPow (psl2_mod3_twisted_excess k ++ common) 4 + 3 * (4 * k + 3) * (4 * k + 2) ^ 2 := by
  simp only [sumPow_append]
  suffices h : sumPow (psl2_mod3_untwisted_excess k) 4 =
      sumPow (psl2_mod3_twisted_excess k) 4 + 3 * (4 * k + 3) * (4 * k + 2) ^ 2 by omega
  simp only [psl2_mod3_untwisted_excess, psl2_mod3_twisted_excess, sumPow, Nat.add_zero]
  rw [pow4_add (4 * k) 3, pow4_add (2 * k) 1, pow4_add (4 * k) 2, pow4_add (2 * k) 2, pow2_linear (4 * k) 2]
  rw [mul_pow_distrib 4 k 4, mul_pow_distrib 4 k 3, mul_pow_distrib 4 k 2,
      mul_pow_distrib 2 k 4, mul_pow_distrib 2 k 3, mul_pow_distrib 2 k 2]
  have h44 : (4 : Nat) ^ 4 = 256 := rfl
  have h43 : (4 : Nat) ^ 3 = 64 := rfl
  have h42 : (4 : Nat) ^ 2 = 16 := rfl
  have h23 : (2 : Nat) ^ 3 = 8 := rfl
  have h22 : (2 : Nat) ^ 2 = 4 := rfl
  rw [h44, h43, h42, h23, h22]
  have hrhs : 3 * (4 * k + 3) * (16 * k ^ 2 + 2 * (4 * k) * 2 + 2 ^ 2) =
      192 * k ^ 3 + 336 * k ^ 2 + 192 * k + 36 := by
    have hmul : (12 * k + 9) * (16 * k ^ 2 + 16 * k + 4) =
        192 * (k * k ^ 2) + 336 * (k * k) + 192 * k + 36 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
      have a1 : 12 * k * (16 * k ^ 2) = 192 * (k * k ^ 2) := by
        calc 12 * k * (16 * k ^ 2) = (12 * 16) * (k * k ^ 2) := by ac_rfl
        _ = 192 * (k * k ^ 2) := rfl
      have a2 : 12 * k * (16 * k) = 192 * (k * k) := by
        calc 12 * k * (16 * k) = (12 * 16) * (k * k) := by ac_rfl
        _ = 192 * (k * k) := rfl
      have a3 : 9 * (16 * k ^ 2) = 144 * (k * k) := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
        calc 9 * (16 * (k * k)) = (9 * 16) * (k * k) := by ac_rfl
        _ = 144 * (k * k) := rfl
      rw [a1, a2, a3]; omega
    have hk3 : k * k ^ 2 = k ^ 3 := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
    have hk2 : k * k = k ^ 2 := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    rw [hk3, hk2] at hmul
    have hpre : 3 * (4 * k + 3) = 12 * k + 9 := by omega
    have hmid : 16 * k ^ 2 + 2 * (4 * k) * 2 + 2 ^ 2 = 16 * k ^ 2 + 16 * k + 4 := by omega
    rw [hpre, hmid, hmul]
  rw [hrhs]
  omega

/-- Exact Strict Sign-Flip Corollary across ALL k : Nat for the Frobenius-Schur excess lists. -/
theorem psl2_quadratic_reciprocity_sign_flip (k : Nat) (c1 c3 : List Nat) :
    sumPow (psl2_mod1_untwisted_excess k ++ c1) 4 <
      sumPow (psl2_mod1_twisted_excess k ++ c1) 4 ∧
    sumPow (psl2_mod3_twisted_excess k ++ c3) 4 <
      sumPow (psl2_mod3_untwisted_excess k ++ c3) 4 := by
  constructor
  · rw [psl2_mod1_quartic_exact_gain]
    have hpos : 3 * (4 * k + 1) * (4 * k + 2) ^ 2 > 0 := by
      have h1 : 4 * k + 1 > 0 := by omega
      have h2 : (4 * k + 2) ^ 2 > 0 := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
        exact Nat.mul_pos (by omega) (by omega)
      exact Nat.mul_pos (Nat.mul_pos (by omega) h1) h2
    omega
  · rw [psl2_mod3_quartic_exact_drop]
    have hpos : 3 * (4 * k + 3) * (4 * k + 2) ^ 2 > 0 := by
      have h1 : 4 * k + 3 > 0 := by omega
      have h2 : (4 * k + 2) ^ 2 > 0 := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
        exact Nat.mul_pos (by omega) (by omega)
      exact Nat.mul_pos (Nat.mul_pos (by omega) h1) h2
    omega

-- =========================================================================
-- 3. END-TO-END LEAN 4 KERNEL VERIFICATION OF A_7 INGLETON VIOLATION
--    (All 42 explicit even permutations of {0..6}, ZERO native_decide!)
-- =========================================================================

/-- Identity permutation on {0..6}. -/
def idPerm7 : List Nat := [0, 1, 2, 3, 4, 5, 6]

/-- Composition of two permutations of {0..6}: (p ∘ q)(i) = p[q[i]]. -/
def compPerm7 (p q : List Nat) : List Nat :=
  q.map (fun idx => p.getD idx 99)

/-- Check that `p` is a bijection on {0..6}. -/
def isPerm7 (p : List Nat) : Bool :=
  (p.length == 7) && ([0, 1, 2, 3, 4, 5, 6].all (fun k => p.contains k))

/-- Count inversions of a list of natural numbers. -/
def countInversions : List Nat → Nat
  | [] => 0
  | x :: xs => (xs.filter (fun y => x > y)).length + countInversions xs

/-- Check that `p` is an EVEN permutation (i.e., belongs to the finite simple group A_7). -/
def isEvenPerm7 (p : List Nat) : Bool :=
  isPerm7 p && (countInversions p % 2 == 0)

/-- Explicit inverse of a permutation of {0..6}. -/
def invPerm7 (p : List Nat) : List Nat :=
  [0, 1, 2, 3, 4, 5, 6].map (fun target =>
    match [0, 1, 2, 3, 4, 5, 6].find? (fun i => p.getD i 99 == target) with
    | some idx => idx
    | none => 99)

/-- Check that a list has no duplicate elements. -/
def isNodupBool {α : Type} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => (!xs.contains x) && isNodupBool xs

/-- Exact finite subgroup predicate inside A_7:
    non-duplicated, all elements are valid even permutations in A_7, contains id,
    closed under composition and inverses. -/
def isFiniteSubgroupOfA7 (H : List (List Nat)) : Bool :=
  isNodupBool H &&
  H.contains idPerm7 &&
  H.all isEvenPerm7 &&
  H.all (fun p => H.contains (invPerm7 p) && (compPerm7 p (invPerm7 p) == idPerm7)) &&
  H.all (fun p => H.all (fun q => H.contains (compPerm7 p q)))

/-- Exact list intersection (preserves nodup whenever first argument is nodup). -/
def listInter {α : Type} [BEq α] (A B : List α) : List α :=
  A.filter (fun x => B.contains x)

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

/-- HEADLINE THEOREM 29 (End-to-End Lean-Kernel A_7 Subgroup Closure Verification):
    All four explicit lists a7H1, a7H2, a7H3, a7H4 are verified directly inside the
    Lean 4 kernel (zero `native_decide`) to be duplicate-free finite subgroups of A_7
    (every element is an even bijection of {0..6}, closed under composition & inverses). -/
theorem a7_subgroups_valid_even_and_closed :
    isFiniteSubgroupOfA7 a7H1 = true ∧
    isFiniteSubgroupOfA7 a7H2 = true ∧
    isFiniteSubgroupOfA7 a7H3 = true ∧
    isFiniteSubgroupOfA7 a7H4 = true := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- HEADLINE THEOREM 30 (End-to-End Lean-Kernel A_7 Ingleton Violation):
    Computed directly from the four verified A_7 subgroups and their exact list
    intersections, the exact Ingleton inequality is STRICTLY VIOLATED (120 < 128,
    ratio 15/16 < 1 => Ing = log_2(15/16) < 0). Contrasts directly with
    `modular_lattice_ingleton_ineq` (Module 2), proving why non-normal subgroups are
    strictly required to leave the Ingleton cone! -/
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
      (listInter a7H1 a7H2).length := by
  decide

-- =========================================================================
-- 4. Arithmetic Certificates on First-Principles Computed Simple Group Spectra
-- =========================================================================

/-- Arithmetic certificate on V_4 twisted degree spectrum [2] (r = 1 central-type collapse). -/
theorem cert_V4_central_type_collapse :
    sumSq [2] = 4 ∧ sumPow [2] 4 = (sumSq [2]) ^ 2 ∧
    sumPow [2] 4 = (sumSq [2] - 0 * 2 ^ 2) ^ 2 + 0 * 2 ^ 4 :=
  ⟨rfl, forcing_pinch_collapse_r_eq_1 2, rfl⟩

/-- Arithmetic certificate on A_5 = PSL(2, 5) spectra (m = 1, 2). -/
theorem cert_A5_forcing_and_leakage_free :
    sumSq [1, 3, 3, 4, 5] = 60 ∧
    sumSq [2, 2, 4, 6] = 60 ∧
    1 ∉ ([2, 2, 4, 6] : List Nat) ∧
    (sumSq [2, 2, 4, 6]) ^ 2 < ([2, 2, 4, 6] : List Nat).length * sumPow [2, 2, 4, 6] 4 ∧
    sumPow [1, 3, 3, 4, 5] 4 < sumPow [2, 2, 4, 6] 4 := by
  refine ⟨rfl, rfl, ?_, ?_, by decide⟩
  · exact chisel_forbids_one_dim_leakage [2, 2, 4, 6] 2 (by omega) (by decide)
  · exact forcing_strict_gap_of_distinct_degs [2, 2, 4, 6] 2 6 (by decide) (by decide) (by omega)

/-- Arithmetic certificate on PSL(2, 7) = Aut(Fano) spectra (refutes naive monotonicity). -/
theorem cert_PSL2_7_refutes_naive_monotonicity :
    sumSq [1, 3, 3, 6, 7, 8] = 168 ∧
    sumSq [4, 4, 6, 6, 8] = 168 ∧
    1 ∉ ([4, 4, 6, 6, 8] : List Nat) ∧
    sumPow [4, 4, 6, 6, 8] 3 < sumPow [1, 3, 3, 6, 7, 8] 3 ∧
    sumPow [4, 4, 6, 6, 8] 4 < sumPow [1, 3, 3, 6, 7, 8] 4 := by
  refine ⟨rfl, rfl, ?_, by decide, by decide⟩
  exact chisel_forbids_one_dim_leakage [4, 4, 6, 6, 8] 2 (by omega) (by decide)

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
  refine ⟨rfl, rfl, rfl, rfl, by decide, by decide, by decide,
          by decide, by decide, by decide, ?_, ?_, ?_, by decide⟩
  · exact chisel_forbids_one_dim_leakage [4, 4, 8, 8, 10, 10] 2 (by omega) (by decide)
  · exact chisel_forbids_one_dim_leakage [3, 3, 6, 9, 15] 3 (by omega) (by decide)
  · exact chisel_forbids_one_dim_leakage [6, 6, 12, 12] 6 (by omega) (by decide)

/-- Arithmetic certificate on PSL(2, 11) (q = 3 mod 4 drop) and PSL(2, 13) (q = 1 mod 4 gain). -/
theorem cert_PSL2_11_and_PSL2_13_sign_flip :
    let u11 := [1, 5, 5, 10, 10, 11, 12, 12]
    let t11 := [6, 6, 10, 10, 10, 12, 12]
    let u13 := [1, 7, 7, 12, 12, 12, 13, 14, 14]
    let t13 := [6, 6, 12, 12, 12, 14, 14, 14]
    sumSq u11 = 660 ∧ sumSq t11 = 660 ∧
    sumPow t11 4 + 3 * 11 * 10 ^ 2 = sumPow u11 4 ∧
    sumSq u13 = 1092 ∧ sumSq t13 = 1092 ∧
    sumPow t13 4 = sumPow u13 4 + 3 * 13 * 14 ^ 2 := by
  decide

end COTG
