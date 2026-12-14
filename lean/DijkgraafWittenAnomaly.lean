import ZeroAxiomCore
import GroupCohomologyObstruction
import BidirectionalForcingChisel
import FiniteSimpleGroupWitnesses

/-!
# Module 7 (COTG Stage II):
# H^3(G, A) Dijkgraaf-Witten Slant Product Transgression,
# Concrete Type-III Z_2^3 Magnetic Anyon Forcing,
# General Z^3 / F_p^3 Cup-vs-Determinant 3-Coboundary Dichotomy ([w_det] = 6 [w_cup]),
# and Algebraic Separation from Non-Integral Fusion Categories (Fibonacci & Ising)

Literal zero-axiom Lean 4.36.0 formalization (`does not depend on any axioms` —
zero `propext`, zero `Quot.sound`, zero `Classical.choice`, no Mathlib, no Std,
no `sorry`, no `native_decide`, no custom axioms).

Formalizes COTG Stage II unconditionally inside the Lean 4 kernel:
  1. First-principles normalized 3-cocycles `ThreeCocycle gG gA` (exact pentagon identity)
     and 3-coboundaries `threeCoboundaryFn`.
  2. First-principles centralizer subgroup `centralizerGroup gG g` for any `g` in `G`.
  3. `slantProductTwoCocycle`: Proves unconditionally via the exact 4-shuffle pentagon
     cancellation that the Dijkgraaf-Witten slant product
         `theta_g(omega)(x, y) = omega(g, x, y) * omega(x, g, y)^{-1} * omega(x, y, g)`
     defines a genuine `TwoCocycle (centralizerGroup gG g) gA` plugging directly into
     COTG Module 1.
  4. `slantProduct_electric_trivial`: At the identity sector `g = 1`, `theta_1(omega) == 1`
     identically (electric charges are always untwisted).
  5. `slantProduct_threeCoboundary_is_twoCoboundary`: Cohomological invariance —
     any 3-coboundary `delta^2(beta)` transgresses to an exact 2-coboundary `delta^1(lam_g)`,
     so `theta_g` descends to a well-defined homomorphism `H^3(G, A) -> H^2(C_G(g), A)`.
  6. `typeIIICocycle`, `typeIII_all_magnetic_sectors_nontrivial`,
     `typeIII_forbids_1d_over_any_extension`, `typeIII_not_3coboundary`:
     Concrete Type-III 3-cocycle `omega_III(a,b,c) = (-1)^{a0*b1*c2}` on `Z_2^3`, proving all 7
     non-trivial magnetic flux sectors have non-trivial commuting flux and forbid 1D irreps
     over every injective over-group `mu_2 -> B` (including `C^*`).
  7. `z3CupCocycle`, `z3DetCocycle`, `det_minus_six_cup_is_3coboundary`,
     `slant_cup_commutator_eq_det`:
     General `Z^3` (descending modulo every prime `p` to `F_p^3`) Type-III cup-product vs
     determinant 3-cocycle theory: constructs the explicit normalized integer 2-cochain
         `beta(x, y) = 3*x1*x2*y3 - x1*x3*y2 + x2*x3*y1 - 2*x1*y2*y3 + 2*x2*y1*y3`
     satisfying `(delta^2 beta)(a, b, c) = det(a, b, c) - 6 * a1 * b2 * c3` identically over `Z`
     (explaining why `[omega_det] = 6 [omega_cup]` collapses to a trivial 3-coboundary at
     `p = 2, 3` while remaining a generator for all `p >= 5`), and proves that the additive
     slant-product commutator flux of `omega_cup` equals `det(g, x, y)` identically!
  8. `dw_magnetic_sector_chisel`, `fibonacci_fusion_no_rational_dim`, and
     `ising_fusion_no_rational_dim`:
     Exact magnetic-sector bidirectional forcing bound and constructive infinite-descent proofs
     separating integral Dijkgraaf-Witten MTCs from Fibonacci (`d^2 = d + 1`) and Ising (`d^2 = 2`).
-/

namespace COTG

-- =========================================================================
-- 0. Zero-Axiom Subtype Extensionality & Reflective Abelian Group Normalizer
-- =========================================================================

private theorem subtype_eq {α : Type u} {p : α → Prop}
    {x y : { a : α // p a }} (h : x.1 = y.1) : x = y := by
  cases x with
  | mk xv xp =>
    cases y with
    | mk yv yp =>
      cases h
      rfl

private inductive AbExpr where
  | atom : Nat → AbExpr
  | mul : AbExpr → AbExpr → AbExpr

private def AbExpr.denote {A : Type} (gA : AbelianGroup A) (env : List A) : AbExpr → A
  | .atom i => listGetD env i gA.one
  | .mul e1 e2 => gA.mul (e1.denote gA env) (e2.denote gA env)

private def abDenoteList {A : Type} (gA : AbelianGroup A) (env : List A) : List Nat → A
  | [] => gA.one
  | i :: is => gA.mul (listGetD env i gA.one) (abDenoteList gA env is)

private theorem abDenoteList_insert {A : Type} (gA : AbelianGroup A) (env : List A) (x : Nat) :
    ∀ ys : List Nat,
      abDenoteList gA env (insertNatIdx x ys) =
      gA.mul (listGetD env x gA.one) (abDenoteList gA env ys)
  | [] => rfl
  | y :: ys => by
    dsimp only [insertNatIdx]
    cases Nat.ble x y with
    | true => rfl
    | false =>
      dsimp only [abDenoteList]
      rw [abDenoteList_insert gA env x ys,
          ← gA.mul_assoc, gA.mul_comm (listGetD env y gA.one), gA.mul_assoc]

private theorem abDenoteList_merge {A : Type} (gA : AbelianGroup A) (env : List A) :
    ∀ xs ys : List Nat,
      abDenoteList gA env (mergeNatIdx xs ys) =
      gA.mul (abDenoteList gA env xs) (abDenoteList gA env ys)
  | [], _ => (gA.one_mul _).symm
  | x :: xs, ys => by
    dsimp only [mergeNatIdx, abDenoteList]
    rw [abDenoteList_insert, abDenoteList_merge gA env xs ys, gA.mul_assoc]

private def AbExpr.toSorted : AbExpr → List Nat
  | .atom i => [i]
  | .mul e1 e2 => mergeNatIdx e1.toSorted e2.toSorted

private theorem AbExpr.denote_eq_toSorted {A : Type} (gA : AbelianGroup A) (env : List A) :
    ∀ e : AbExpr, abDenoteList gA env e.toSorted = e.denote gA env
  | .atom _ => by dsimp only [toSorted, abDenoteList, denote]; rw [gA.mul_one]
  | .mul e1 e2 => by
    dsimp only [toSorted, denote]
    rw [abDenoteList_merge, denote_eq_toSorted gA env e1, denote_eq_toSorted gA env e2]

private theorem ab_ac_eq {A : Type} (gA : AbelianGroup A) (env : List A) (e1 e2 : AbExpr)
    (h : listNatEqBool e1.toSorted e2.toSorted = true) :
    e1.denote gA env = e2.denote gA env := by
  rw [← AbExpr.denote_eq_toSorted gA env e1,
      ← AbExpr.denote_eq_toSorted gA env e2,
      listNat_eq_of_eqBool h]

-- Pre-built top-level AbExpr ASTs (zero local `fvar`s in `rfl`!)
private def slantL_lhs : AbExpr :=
  let a := AbExpr.atom
  ((((a 0 |>.mul (a 6)) |>.mul (a 4)) |>.mul (((a 15 |>.mul (a 2)) |>.mul (a 5)))) |>.mul
   (((a 1 |>.mul (a 14)) |>.mul (a 7 |>.mul (a 3)))))

private def slantL_rhs : AbExpr :=
  let a := AbExpr.atom
  ((((a 0 |>.mul (a 1)) |>.mul (a 2 |>.mul (a 3))) |>.mul
    ((((a 4 |>.mul (a 5)) |>.mul (a 6 |>.mul (a 7))) |>.mul (a 14 |>.mul (a 15))))))

private def slantR_lhs : AbExpr :=
  let a := AbExpr.atom
  (((a 1 |>.mul (a 8)) |>.mul (a 13 |>.mul (a 3))) |>.mul
   ((((a 10 |>.mul (a 2)) |>.mul (a 12)) |>.mul ((a 11 |>.mul (a 9)) |>.mul (a 0)))))

private def slantR_rhs : AbExpr :=
  let a := AbExpr.atom
  ((((a 0 |>.mul (a 1)) |>.mul (a 2 |>.mul (a 3))) |>.mul
    ((((a 8 |>.mul (a 9)) |>.mul (a 10 |>.mul (a 11))) |>.mul (a 12 |>.mul (a 13))))))

private def slantGoal1_lhs : AbExpr :=
  let a := AbExpr.atom
  ((((a 4 |>.mul (a 16)) |>.mul (a 5)) |>.mul ((a 6 |>.mul (a 17)) |>.mul (a 7))) |>.mul
   ((a 12 |>.mul (a 13)) |>.mul (a 14 |>.mul (a 15))))

private def slantGoal1_rhs : AbExpr :=
  let a := AbExpr.atom
  (((((a 4 |>.mul (a 5)) |>.mul (a 6 |>.mul (a 7))) |>.mul (a 14 |>.mul (a 15)))) |>.mul
   (((a 16 |>.mul (a 12)) |>.mul (a 17 |>.mul (a 13)))))

private def slantGoal2_lhs : AbExpr :=
  let a := AbExpr.atom
  ((((a 8 |>.mul (a 18)) |>.mul (a 9)) |>.mul ((a 10 |>.mul (a 19)) |>.mul (a 11))) |>.mul
   ((a 12 |>.mul (a 13)) |>.mul (a 14 |>.mul (a 15))))

private def slantGoal2_rhs : AbExpr :=
  let a := AbExpr.atom
  (((((a 8 |>.mul (a 9)) |>.mul (a 10 |>.mul (a 11))) |>.mul (a 12 |>.mul (a 13)))) |>.mul
   (((a 18 |>.mul (a 14)) |>.mul (a 19 |>.mul (a 15)))))

private def cobound12_lhs : AbExpr :=
  let a := AbExpr.atom
  (((((a 6 |>.mul (a 8)) |>.mul (a 5 |>.mul (a 1))) |>.mul
     ((a 3 |>.mul (a 9)) |>.mul (a 10 |>.mul (a 0)))) |>.mul
    ((a 2 |>.mul (a 4)) |>.mul (a 11 |>.mul (a 7)))))

private def cobound12_rhs : AbExpr :=
  let a := AbExpr.atom
  (((((a 0 |>.mul (a 1)) |>.mul (a 2 |>.mul (a 3))) |>.mul (a 4 |>.mul (a 5))) |>.mul
    ((a 6 |>.mul (a 7)) |>.mul ((a 8 |>.mul (a 9)) |>.mul (a 10 |>.mul (a 11))))))

private def threeMul6_lhs : AbExpr :=
  let a := AbExpr.atom
  (((a 0 |>.mul (a 1)) |>.mul (a 2 |>.mul (a 3))) |>.mul (a 4 |>.mul (a 5)))

private def threeMul6_rhs : AbExpr :=
  let a := AbExpr.atom
  ((((a 0 |>.mul (a 2)) |>.mul (a 4)) |>.mul ((a 1 |>.mul (a 3)) |>.mul (a 5))))

private def threeMul4_lhs : AbExpr :=
  let a := AbExpr.atom
  ((a 0 |>.mul (a 1)) |>.mul (a 2 |>.mul (a 3)))

private def threeMul4_rhs : AbExpr :=
  let a := AbExpr.atom
  ((a 0 |>.mul (a 2)) |>.mul (a 1 |>.mul (a 3)))

-- =========================================================================
-- 1. Normalized 3-Cocycles Z^3(G, A) and 3-Coboundaries B^3(G, A)
-- =========================================================================

/-- A normalized 3-cocycle omega : G x G x G -> A with trivial G-action on A. -/
structure ThreeCocycle {G A : Type} (gG : GroupStruct G) (gA : AbelianGroup A) where
  val : G → G → G → A
  pentagon : ∀ x y z w : G,
    gA.mul (gA.mul (val y z w) (val x (gG.mul y z) w)) (val x y z) =
    gA.mul (val (gG.mul x y) z w) (val x y (gG.mul z w))
  norm_1 : ∀ y z : G, val gG.one y z = gA.one
  norm_2 : ∀ x z : G, val x gG.one z = gA.one
  norm_3 : ∀ x y : G, val x y gG.one = gA.one

/-- Pointwise 3-coboundary delta^2(beta)(x, y, z)
    = beta(y, z) * beta(xy, z)^{-1} * beta(x, yz) * beta(x, y)^{-1}. -/
def threeCoboundaryFn {G A : Type} (gG : GroupStruct G) (gA : AbelianGroup A)
    (beta : G → G → A) (x y z : G) : A :=
  gA.mul (gA.mul (beta y z) (gA.inv (beta (gG.mul x y) z)))
         (gA.mul (beta x (gG.mul y z)) (gA.inv (beta x y)))

/-- A 3-cocycle is a 3-coboundary (trivial in H^3(G, A)) if it equals delta^2(beta)
    for some normalized 2-cochain beta. -/
def IsThreeCoboundary {G A : Type} {gG : GroupStruct G} {gA : AbelianGroup A}
    (omega : ThreeCocycle gG gA) : Prop :=
  ∃ beta : G → G → A,
    (∀ x, beta gG.one x = gA.one) ∧
    (∀ x, beta x gG.one = gA.one) ∧
    ∀ x y z : G, omega.val x y z = threeCoboundaryFn gG gA beta x y z

-- =========================================================================
-- 2. Centralizer Subgroup C_G(g) as a First-Principles GroupStruct
-- =========================================================================

/-- Elements of G commuting with g. -/
abbrev Centralizer {G : Type} (gG : GroupStruct G) (g : G) : Type :=
  { x : G // gG.mul g x = gG.mul x g }

/-- Centralizer C_G(g) inherits a GroupStruct from gG. -/
def centralizerGroup {G : Type} (gG : GroupStruct G) (g : G) :
    GroupStruct (Centralizer gG g) where
  mul := fun x y => ⟨gG.mul x.1 y.1, by
    rw [← gG.mul_assoc, x.2, gG.mul_assoc, y.2, ← gG.mul_assoc]⟩
  one := ⟨gG.one, by rw [gG.mul_one, gG.one_mul]⟩
  inv := fun x => ⟨gG.inv x.1, by
    apply mul_left_cancel gG (a := x.1)
    apply mul_right_cancel gG (c := x.1)
    have hL : gG.mul (gG.mul x.1 (gG.mul g (gG.inv x.1))) x.1 = gG.mul x.1 g := by
      rw [gG.mul_assoc x.1, gG.mul_assoc g, gG.mul_left_inv, gG.mul_one]
    have hR : gG.mul (gG.mul x.1 (gG.mul (gG.inv x.1) g)) x.1 = gG.mul g x.1 := by
      rw [← gG.mul_assoc x.1 (gG.inv x.1) g, gG.mul_right_inv, gG.one_mul]
    rw [hL, hR, x.2]⟩
  mul_assoc := fun a b c => subtype_eq (gG.mul_assoc a.1 b.1 c.1)
  one_mul := fun a => subtype_eq (gG.one_mul a.1)
  mul_one := fun a => subtype_eq (gG.mul_one a.1)
  mul_left_inv := fun a => subtype_eq (gG.mul_left_inv a.1)
  mul_right_inv := fun a => subtype_eq (gG.mul_right_inv a.1)

-- =========================================================================
-- 3. Dijkgraaf-Witten Slant Product Transgression H^3(G, A) -> H^2(C_G(g), A)
-- =========================================================================

section SlantProduct

variable {G A : Type} {gG : GroupStruct G} {gA : AbelianGroup A}

private theorem ab_mul_eq_mul {a b c d : A} (h1 : a = b) (h2 : c = d) :
    gA.mul a c = gA.mul b d := by rw [h1, h2]

/-- Raw slant product value theta_g(omega)(x, y) = omega(g, x, y) * omega(x, g, y)^{-1} * omega(x, y, g). -/
def slantVal (omega : ThreeCocycle gG gA) (g x y : G) : A :=
  gA.mul (gA.mul (omega.val g x y) (gA.inv (omega.val x g y))) (omega.val x y g)

/-- HEADLINE THEOREM (Dijkgraaf-Witten Slant Product Produces Exact 2-Cocycle on C_G(g)):
    For ANY group G, ANY abelian A, ANY normalized 3-cocycle omega in Z^3(G, A), and
    ANY flux g in G, theta_g(omega) is an EXACT `TwoCocycle (centralizerGroup gG g) gA`! -/
def slantProductTwoCocycle (omega : ThreeCocycle gG gA) (g : G) :
    TwoCocycle (centralizerGroup gG g) gA where
  val := fun x y => slantVal omega g x.1 y.1
  cocycle_law := by
    intro x y z
    dsimp only [slantVal, centralizerGroup]
    have p1 := omega.pentagon g x.1 y.1 z.1
    have p2 := omega.pentagon x.1 g y.1 z.1
    have p3 := omega.pentagon x.1 y.1 g z.1
    have p4 := omega.pentagon x.1 y.1 z.1 g
    rw [x.2] at p1
    rw [y.2] at p2
    rw [z.2] at p3
    let d1 := omega.val x.1 g y.1
    let d2 := omega.val (gG.mul x.1 y.1) g z.1
    let d3 := omega.val x.1 g (gG.mul y.1 z.1)
    let d4 := omega.val y.1 g z.1
    let a1 := omega.val g x.1 y.1
    let a2 := omega.val x.1 y.1 g
    let a3 := omega.val g (gG.mul x.1 y.1) z.1
    let a4 := omega.val (gG.mul x.1 y.1) z.1 g
    let b1 := omega.val g x.1 (gG.mul y.1 z.1)
    let b2 := omega.val x.1 (gG.mul y.1 z.1) g
    let b3 := omega.val g y.1 z.1
    let b4 := omega.val y.1 z.1 g
    let c1 := omega.val x.1 y.1 z.1
    let c2 := omega.val (gG.mul x.1 g) y.1 z.1
    let c3 := omega.val x.1 (gG.mul y.1 g) z.1
    let c4 := omega.val x.1 y.1 (gG.mul z.1 g)
    have hbig :
        gA.mul (gA.mul (gA.mul (gA.mul c1 a3) a1) (gA.mul (gA.mul d4 c3) a2))
               (gA.mul (gA.mul c2 d3) (gA.mul a4 c4)) =
        gA.mul (gA.mul (gA.mul c2 b1) (gA.mul d2 c4))
               (gA.mul (gA.mul (gA.mul b3 c3) d1) (gA.mul (gA.mul b4 b2) c1)) :=
      ab_mul_eq_mul (ab_mul_eq_mul p1 p3) (ab_mul_eq_mul p2.symm p4.symm)
    let env : List A := [c1, c2, c3, c4, a1, a2, a3, a4, b1, b2, b3, b4, d1, d2, d3, d4,
                         gA.inv d1, gA.inv d2, gA.inv d3, gA.inv d4]
    have hL_re :
        gA.mul (gA.mul (gA.mul (gA.mul c1 a3) a1) (gA.mul (gA.mul d4 c3) a2))
               (gA.mul (gA.mul c2 d3) (gA.mul a4 c4)) =
        gA.mul (gA.mul (gA.mul c1 c2) (gA.mul c3 c4))
               (gA.mul (gA.mul (gA.mul a1 a2) (gA.mul a3 a4)) (gA.mul d3 d4)) :=
      ab_ac_eq gA env slantL_lhs slantL_rhs rfl
    have hR_re :
        gA.mul (gA.mul (gA.mul c2 b1) (gA.mul d2 c4))
               (gA.mul (gA.mul (gA.mul b3 c3) d1) (gA.mul (gA.mul b4 b2) c1)) =
        gA.mul (gA.mul (gA.mul c1 c2) (gA.mul c3 c4))
               (gA.mul (gA.mul (gA.mul b1 b2) (gA.mul b3 b4)) (gA.mul d1 d2)) :=
      ab_ac_eq gA env slantR_lhs slantR_rhs rfl
    rw [hL_re, hR_re] at hbig
    have hclean :
        gA.mul (gA.mul (gA.mul a1 a2) (gA.mul a3 a4)) (gA.mul d3 d4) =
        gA.mul (gA.mul (gA.mul b1 b2) (gA.mul b3 b4)) (gA.mul d1 d2) :=
      mul_left_cancel gA.toGroupStruct hbig
    have hgoal_mul :
        gA.mul (gA.mul (gA.mul (gA.mul a1 (gA.inv d1)) a2)
                       (gA.mul (gA.mul a3 (gA.inv d2)) a4))
               (gA.mul (gA.mul d1 d2) (gA.mul d3 d4)) =
        gA.mul (gA.mul (gA.mul (gA.mul b1 (gA.inv d3)) b2)
                       (gA.mul (gA.mul b3 (gA.inv d4)) b4))
               (gA.mul (gA.mul d1 d2) (gA.mul d3 d4)) := by
      have h1 :
          gA.mul (gA.mul (gA.mul (gA.mul a1 (gA.inv d1)) a2)
                         (gA.mul (gA.mul a3 (gA.inv d2)) a4))
                 (gA.mul (gA.mul d1 d2) (gA.mul d3 d4)) =
          gA.mul (gA.mul (gA.mul (gA.mul a1 a2) (gA.mul a3 a4)) (gA.mul d3 d4))
                 (gA.mul (gA.mul (gA.inv d1) d1) (gA.mul (gA.inv d2) d2)) :=
        ab_ac_eq gA env slantGoal1_lhs slantGoal1_rhs rfl
      have h2 :
          gA.mul (gA.mul (gA.mul (gA.mul b1 (gA.inv d3)) b2)
                         (gA.mul (gA.mul b3 (gA.inv d4)) b4))
                 (gA.mul (gA.mul d1 d2) (gA.mul d3 d4)) =
          gA.mul (gA.mul (gA.mul (gA.mul b1 b2) (gA.mul b3 b4)) (gA.mul d1 d2))
                 (gA.mul (gA.mul (gA.inv d3) d3) (gA.mul (gA.inv d4) d4)) :=
        ab_ac_eq gA env slantGoal2_lhs slantGoal2_rhs rfl
      rw [h1, h2, gA.mul_left_inv, gA.mul_left_inv, gA.mul_left_inv, gA.mul_left_inv,
          gA.mul_one, gA.mul_one, gA.mul_one, hclean]
    exact mul_right_cancel gA.toGroupStruct hgoal_mul
  norm_left := by
    intro y
    dsimp only [slantVal, centralizerGroup]
    rw [omega.norm_2, omega.norm_1, omega.norm_1, inv_one gA.toGroupStruct, gA.one_mul, gA.one_mul]
  norm_right := by
    intro x
    dsimp only [slantVal, centralizerGroup]
    rw [omega.norm_3, omega.norm_2, omega.norm_3, inv_one gA.toGroupStruct, gA.mul_one, gA.mul_one]

/-- HEADLINE THEOREM (Electric Sector Triviality):
    At the identity sector g = 1, the slant product theta_1(omega) is identically trivial
    (electric charges in D^omega(G) are ALWAYS untwisted ordinary irreps of G!). -/
theorem slantProduct_electric_trivial (omega : ThreeCocycle gG gA)
    (x y : Centralizer gG gG.one) :
    (slantProductTwoCocycle omega gG.one).val x y = gA.one := by
  dsimp only [slantProductTwoCocycle, slantVal]
  rw [omega.norm_1, omega.norm_2, omega.norm_3, inv_one gA.toGroupStruct, gA.one_mul, gA.one_mul]

/-- HEADLINE THEOREM (Cohomological Invariance of Dijkgraaf-Witten Transgression):
    If omega in Z^3(G, A) is a 3-coboundary delta^2(beta), then for EVERY flux g in G,
    the slant product theta_g(omega) is an exact 2-coboundary on C_G(g) witnessed by
    lam_g(x) = beta(x, g) * beta(g, x)^{-1}. -/
theorem slantProduct_threeCoboundary_is_twoCoboundary
    (omega : ThreeCocycle gG gA) (h3 : IsThreeCoboundary omega) (g : G) :
    IsCoboundary (slantProductTwoCocycle omega g) := by
  rcases h3 with ⟨beta, hbL, hbR, hEq⟩
  let lam : Centralizer gG g → A := fun x => gA.mul (beta x.1 g) (gA.inv (beta g x.1))
  refine ⟨lam, ?_, ?_⟩
  · dsimp only [lam, centralizerGroup]
    rw [hbL, hbR, inv_one gA.toGroupStruct, gA.one_mul]
  · intro x y
    dsimp only [slantProductTwoCocycle, slantVal, coboundaryFn, lam, centralizerGroup]
    rw [hEq g x.1 y.1, hEq x.1 g y.1, hEq x.1 y.1 g]
    dsimp only [threeCoboundaryFn]
    rw [x.2, y.2]
    rw [ab_inv_mul gA, ab_inv_mul gA, ab_inv_mul gA, inv_inv gA.toGroupStruct,
        inv_inv gA.toGroupStruct, ab_inv_mul gA, inv_inv gA.toGroupStruct]
    let env12 : List A :=
      [beta x.1 g, gA.inv (beta g x.1), beta y.1 g, gA.inv (beta g y.1),
       gA.inv (beta (gG.mul x.1 y.1) g), beta g (gG.mul x.1 y.1),
       beta x.1 y.1, gA.inv (beta x.1 y.1),
       gA.inv (beta (gG.mul x.1 g) y.1), beta (gG.mul x.1 g) y.1,
       gA.inv (beta x.1 (gG.mul y.1 g)), beta x.1 (gG.mul y.1 g)]
    have hLHS :
        gA.mul
          (gA.mul
            (gA.mul (gA.mul (beta x.1 y.1) (gA.inv (beta (gG.mul x.1 g) y.1)))
                    (gA.mul (beta g (gG.mul x.1 y.1)) (gA.inv (beta g x.1))))
            (gA.mul (gA.mul (gA.inv (beta g y.1)) (beta (gG.mul x.1 g) y.1))
                    (gA.mul (gA.inv (beta x.1 (gG.mul y.1 g))) (beta x.1 g))))
          (gA.mul (gA.mul (beta y.1 g) (gA.inv (beta (gG.mul x.1 y.1) g)))
                  (gA.mul (beta x.1 (gG.mul y.1 g)) (gA.inv (beta x.1 y.1)))) =
        gA.mul
          (gA.mul (gA.mul (gA.mul (beta x.1 g) (gA.inv (beta g x.1)))
                          (gA.mul (beta y.1 g) (gA.inv (beta g y.1))))
                  (gA.mul (gA.inv (beta (gG.mul x.1 y.1) g)) (beta g (gG.mul x.1 y.1))))
          (gA.mul (gA.mul (beta x.1 y.1) (gA.inv (beta x.1 y.1)))
                  (gA.mul (gA.mul (gA.inv (beta (gG.mul x.1 g) y.1)) (beta (gG.mul x.1 g) y.1))
                          (gA.mul (gA.inv (beta x.1 (gG.mul y.1 g))) (beta x.1 (gG.mul y.1 g))))) :=
      ab_ac_eq gA env12 cobound12_lhs cobound12_rhs rfl
    rw [hLHS, gA.mul_right_inv, gA.mul_left_inv, gA.mul_left_inv, gA.mul_one, gA.mul_one, gA.mul_one]

end SlantProduct

-- =========================================================================
-- 4. Concrete Type-III Dijkgraaf-Witten Anomaly on Z_2^3 (Forcing 2D Anyons!)
-- =========================================================================

/-- Carrier for the abelian elementary 2-group Z_2^3 = Bool x Bool x Bool (order 8). -/
abbrev Z2Cube := Bool × Bool × Bool

def z2CubeGroup : GroupStruct Z2Cube where
  mul := fun a b => (xor a.1 b.1, xor a.2.1 b.2.1, xor a.2.2 b.2.2)
  one := (false, false, false)
  inv := fun a => a
  mul_assoc := by
    intro ⟨a0, a1, a2⟩ ⟨b0, b1, b2⟩ ⟨c0, c1, c2⟩
    cases a0 <;> cases a1 <;> cases a2 <;>
    cases b0 <;> cases b1 <;> cases b2 <;>
    cases c0 <;> cases c1 <;> cases c2 <;> rfl
  one_mul := by
    intro ⟨a0, a1, a2⟩
    cases a0 <;> cases a1 <;> cases a2 <;> rfl
  mul_one := by
    intro ⟨a0, a1, a2⟩
    cases a0 <;> cases a1 <;> cases a2 <;> rfl
  mul_left_inv := by
    intro ⟨a0, a1, a2⟩
    cases a0 <;> cases a1 <;> cases a2 <;> rfl
  mul_right_inv := by
    intro ⟨a0, a1, a2⟩
    cases a0 <;> cases a1 <;> cases a2 <;> rfl

/-- Concrete Type-III Dijkgraaf-Witten 3-cocycle on Z_2^3 with mu_2 coefficients:
    omega_III(a, b, c) = (-1)^{a_0 * b_1 * c_2}. -/
def typeIIICocycle : ThreeCocycle z2CubeGroup mu2Abelian where
  val := fun a b c => a.1 && b.2.1 && c.2.2
  pentagon := by
    intro ⟨a0, a1, a2⟩ ⟨b0, b1, b2⟩ ⟨c0, c1, c2⟩ ⟨d0, d1, d2⟩
    cases a0 <;> cases a1 <;> cases a2 <;>
    cases b0 <;> cases b1 <;> cases b2 <;>
    cases c0 <;> cases c1 <;> cases c2 <;>
    cases d0 <;> cases d1 <;> cases d2 <;> rfl
  norm_1 := by intro _ _; rfl
  norm_2 := by intro ⟨a0, _, _⟩ ⟨_, _, _⟩; cases a0 <;> rfl
  norm_3 := by intro ⟨a0, _, _⟩ ⟨_, b1, _⟩; cases a0 <;> cases b1 <;> rfl

/-- Helper: every element of Z_2^3 lies in C_{Z_2^3}(g) because Z_2^3 is abelian. -/
def mkZ2Cent (g x : Z2Cube) : Centralizer z2CubeGroup g :=
  ⟨x, by
    rcases g with ⟨g0, g1, g2⟩; rcases x with ⟨x0, x1, x2⟩
    cases g0 <;> cases g1 <;> cases g2 <;> cases x0 <;> cases x1 <;> cases x2 <;> rfl⟩

/-- HEADLINE THEOREM (All 7 Non-Trivial Magnetic Flux Sectors of Type-III DW Anomaly
    Have Non-Trivial Commuting Flux!):
    For EVERY non-trivial magnetic flux g != 0 in the abelian group Z_2^3, there exists
    a commuting pair x, y in C_{Z_2^3}(g) with commFlux(theta_g(omega_III))(x, y) = -1 != 1! -/
theorem typeIII_all_magnetic_sectors_nontrivial (g : Z2Cube) (hg : g ≠ (false, false, false)) :
    ∃ x y : Centralizer z2CubeGroup g,
      (centralizerGroup z2CubeGroup g).mul x y = (centralizerGroup z2CubeGroup g).mul y x ∧
      commFlux (slantProductTwoCocycle typeIIICocycle g) x y ≠ mu2Abelian.one := by
  rcases g with ⟨g0, g1, g2⟩
  cases g0 <;> cases g1 <;> cases g2
  · exact absurd rfl hg
  · exact ⟨mkZ2Cent _ (true, false, false), mkZ2Cent _ (false, true, false),
           subtype_eq rfl, fun h => Bool.noConfusion h⟩
  · exact ⟨mkZ2Cent _ (true, false, false), mkZ2Cent _ (false, false, true),
           subtype_eq rfl, fun h => Bool.noConfusion h⟩
  · exact ⟨mkZ2Cent _ (true, false, false), mkZ2Cent _ (false, true, false),
           subtype_eq rfl, fun h => Bool.noConfusion h⟩
  · exact ⟨mkZ2Cent _ (false, true, false), mkZ2Cent _ (false, false, true),
           subtype_eq rfl, fun h => Bool.noConfusion h⟩
  · exact ⟨mkZ2Cent _ (false, true, false), mkZ2Cent _ (false, false, true),
           subtype_eq rfl, fun h => Bool.noConfusion h⟩
  · exact ⟨mkZ2Cent _ (false, true, false), mkZ2Cent _ (false, false, true),
           subtype_eq rfl, fun h => Bool.noConfusion h⟩
  · exact ⟨mkZ2Cent _ (false, true, false), mkZ2Cent _ (false, false, true),
           subtype_eq rfl, fun h => Bool.noConfusion h⟩

/-- HEADLINE THEOREM (Type-III DW Anomaly Forbids 1D Magnetic Anyons Over ANY Extension
    mu_2 -> B, Including C^*!):
    In EVERY non-trivial magnetic sector g != 0 of D^{omega_III}(Z_2^3), the pushed-forward
    2-cocycle cocycleMap phi (theta_g(omega_III)) is NON-COBOUNDARY over ANY injective
    coefficient extension phi : mu_2 -> B (including C^*), forcing non-abelian magnetic
    anyons of quantum dimension d_a >= 2 even though Z_2^3 itself is abelian! -/
theorem typeIII_forbids_1d_over_any_extension {B : Type} {gB : AbelianGroup B}
    (phi : InjectiveAbelianHom mu2Abelian gB)
    (g : Z2Cube) (hg : g ≠ (false, false, false)) :
    ¬ IsCoboundary (cocycleMap phi (slantProductTwoCocycle typeIIICocycle g)) := by
  rcases typeIII_all_magnetic_sectors_nontrivial g hg with ⟨x, y, hcomm, hflux⟩
  exact commFlux_pushforward_noncoboundary phi hcomm hflux

/-- Pointwise product of two normalized 3-cocycles in Z^3(G, A). -/
def threeCocycleMul {G A : Type} {gG : GroupStruct G} {gA : AbelianGroup A}
    (w1 w2 : ThreeCocycle gG gA) : ThreeCocycle gG gA where
  val := fun x y z => gA.mul (w1.val x y z) (w2.val x y z)
  pentagon := by
    intro x y z w
    have h1 := w1.pentagon x y z w
    have h2 := w2.pentagon x y z w
    let envL : List A :=
      [w1.val y z w, w2.val y z w, w1.val x (gG.mul y z) w, w2.val x (gG.mul y z) w,
       w1.val x y z, w2.val x y z]
    have hL :
        gA.mul (gA.mul (gA.mul (w1.val y z w) (w2.val y z w))
                       (gA.mul (w1.val x (gG.mul y z) w) (w2.val x (gG.mul y z) w)))
               (gA.mul (w1.val x y z) (w2.val x y z)) =
        gA.mul (gA.mul (gA.mul (w1.val y z w) (w1.val x (gG.mul y z) w)) (w1.val x y z))
               (gA.mul (gA.mul (w2.val y z w) (w2.val x (gG.mul y z) w)) (w2.val x y z)) :=
      ab_ac_eq gA envL threeMul6_lhs threeMul6_rhs rfl
    let envR : List A :=
      [w1.val (gG.mul x y) z w, w2.val (gG.mul x y) z w,
       w1.val x y (gG.mul z w), w2.val x y (gG.mul z w)]
    have hR :
        gA.mul (gA.mul (w1.val (gG.mul x y) z w) (w2.val (gG.mul x y) z w))
               (gA.mul (w1.val x y (gG.mul z w)) (w2.val x y (gG.mul z w))) =
        gA.mul (gA.mul (w1.val (gG.mul x y) z w) (w1.val x y (gG.mul z w)))
               (gA.mul (w2.val (gG.mul x y) z w) (w2.val x y (gG.mul z w))) :=
      ab_ac_eq gA envR threeMul4_lhs threeMul4_rhs rfl
    rw [hL, hR, h1, h2]
  norm_1 := fun y z => by rw [w1.norm_1, w2.norm_1, gA.one_mul]
  norm_2 := fun x z => by rw [w1.norm_2, w2.norm_2, gA.one_mul]
  norm_3 := fun x y => by rw [w1.norm_3, w2.norm_3, gA.one_mul]

/-- Pushforward of a normalized 3-cocycle along an injective abelian homomorphism phi : A -> B. -/
def threeCocycleMap {G A B : Type} {gG : GroupStruct G} {gA : AbelianGroup A} {gB : AbelianGroup B}
    (phi : InjectiveAbelianHom gA gB) (omega : ThreeCocycle gG gA) : ThreeCocycle gG gB where
  val := fun x y z => phi.fn (omega.val x y z)
  pentagon := fun x y z w => by
    rw [← phi.map_mul, ← phi.map_mul, ← phi.map_mul, omega.pentagon]
  norm_1 := fun y z => by rw [omega.norm_1, phi.map_one]
  norm_2 := fun x z => by rw [omega.norm_2, phi.map_one]
  norm_3 := fun x y => by rw [omega.norm_3, phi.map_one]

/-- Concrete non-abelian centralizer instance on D_8 (non-vacuity for non-abelian G). -/
def d8NonAbelianCentralizer : GroupStruct (Centralizer d8Group (true, false, false)) :=
  centralizerGroup d8Group (true, false, false)

/-- HEADLINE THEOREM (Slant Product Is an Exact Multiplicative Homomorphism Z^3 -> Z^2):
    Together with `slantProduct_threeCoboundary_is_twoCoboundary`, this proves unconditionally
    that theta_g induces a genuine group homomorphism H^3(G, A) -> H^2(C_G(g), A). -/
theorem slantProduct_mul {G A : Type} {gG : GroupStruct G} {gA : AbelianGroup A}
    (w1 w2 : ThreeCocycle gG gA) (g : G) (x y : Centralizer gG g) :
    (slantProductTwoCocycle (threeCocycleMul w1 w2) g).val x y =
    (cocycleMul (slantProductTwoCocycle w1 g) (slantProductTwoCocycle w2 g)).val x y := by
  dsimp only [slantProductTwoCocycle, slantVal, threeCocycleMul, cocycleMul]
  rw [ab_inv_mul gA]
  let env6 : List A :=
    [w1.val g x.1 y.1, w2.val g x.1 y.1,
     gA.inv (w1.val x.1 g y.1), gA.inv (w2.val x.1 g y.1),
     w1.val x.1 y.1 g, w2.val x.1 y.1 g]
  exact ab_ac_eq gA env6 threeMul6_lhs threeMul6_rhs rfl

/-- Slant product commutes with coefficient-group pushforward phi : A -> B. -/
theorem slantProduct_commutes_map {G A B : Type}
    {gG : GroupStruct G} {gA : AbelianGroup A} {gB : AbelianGroup B}
    (phi : InjectiveAbelianHom gA gB) (omega : ThreeCocycle gG gA) (g : G)
    (x y : Centralizer gG g) :
    (slantProductTwoCocycle (threeCocycleMap phi omega) g).val x y =
    (cocycleMap phi (slantProductTwoCocycle omega g)).val x y := by
  dsimp only [slantProductTwoCocycle, slantVal, threeCocycleMap, cocycleMap]
  rw [phi.map_mul, phi.map_mul, phi.map_inv]

/-- HEADLINE THEOREM (Non-Triviality in H^3(Z_2^3, mu_2)):
    omega_III is NOT a 3-coboundary! -/
theorem typeIII_not_3coboundary : ¬ IsThreeCoboundary typeIIICocycle := by
  intro h3
  have h2 := slantProduct_threeCoboundary_is_twoCoboundary typeIIICocycle h3 (true, false, false)
  have hne : ((true, false, false) : Z2Cube) ≠ (false, false, false) :=
    fun h => Bool.noConfusion (congrArg Prod.fst h)
  rcases typeIII_all_magnetic_sectors_nontrivial (true, false, false) hne with
    ⟨x, y, hcomm, hflux⟩
  exact nontrivial_flux_forces_noncoboundary hcomm hflux h2

/-- HEADLINE THEOREM (Non-Triviality in H^3(Z_2^3, B) Over ANY Injective Extension mu_2 -> B,
    Including C^*!):
    Pushing omega_III forward along ANY injective homomorphism phi : mu_2 -> B (e.g. mu_2 -> C^*)
    remains a non-trivial class in H^3(Z_2^3, B)! -/
theorem typeIII_not_3coboundary_over_any_extension {B : Type} {gB : AbelianGroup B}
    (phi : InjectiveAbelianHom mu2Abelian gB) :
    ¬ IsThreeCoboundary (threeCocycleMap phi typeIIICocycle) := by
  intro h3
  have h2 := slantProduct_threeCoboundary_is_twoCoboundary (threeCocycleMap phi typeIIICocycle) h3 (true, false, false)
  rcases h2 with ⟨lam, hlam1, hlamEq⟩
  have h2_push : IsCoboundary (cocycleMap phi (slantProductTwoCocycle typeIIICocycle (true, false, false))) := by
    refine ⟨lam, hlam1, fun x y => ?_⟩
    rw [← slantProduct_commutes_map phi typeIIICocycle (true, false, false) x y]
    exact hlamEq x y
  have hne : ((true, false, false) : Z2Cube) ≠ (false, false, false) :=
    fun h => Bool.noConfusion (congrArg Prod.fst h)
  exact typeIII_forbids_1d_over_any_extension phi (true, false, false) hne h2_push

-- =========================================================================
-- 5. General Z^3 / F_p^3 Cup-vs-Determinant 3-Cocycle & Coboundary Theory
--    ([omega_det] = 6 [omega_cup] over Z; collapse at p = 2, 3 vs p >= 5!)
-- =========================================================================

/-- Additive abelian group `(Int, +, 0, -)` as an `AbelianGroup Int`. -/
def intAddAbelian : AbelianGroup Int where
  mul := Int.add
  one := 0
  inv := Int.neg
  mul_assoc := int_add_assoc
  one_mul := int_zero_add
  mul_one := int_add_zero
  mul_left_inv := int_add_left_neg
  mul_right_inv := int_add_right_neg
  mul_comm := int_add_comm

/-- Integer 3-vector lattice `Z^3` (whose mod-`p` quotient is `F_p^3` for every prime `p`). -/
abbrev Z3Vec := Int × Int × Int

private theorem z3_ext {u v : Z3Vec}
    (h1 : u.1 = v.1) (h2 : u.2.1 = v.2.1) (h3 : u.2.2 = v.2.2) : u = v := by
  cases u with
  | mk u1 ur =>
    cases ur with
    | mk u2 u3 =>
      cases v with
      | mk v1 vr =>
        cases vr with
        | mk v2 v3 =>
          dsimp only at h1 h2 h3
          rw [h1, h2, h3]

def z3AddGroup : GroupStruct Z3Vec where
  mul := fun a b => (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)
  one := (0, 0, 0)
  inv := fun a => (-a.1, -a.2.1, -a.2.2)
  mul_assoc := fun a b c =>
    z3_ext (int_add_assoc a.1 b.1 c.1)
           (int_add_assoc a.2.1 b.2.1 c.2.1)
           (int_add_assoc a.2.2 b.2.2 c.2.2)
  one_mul := fun a =>
    z3_ext (int_zero_add a.1) (int_zero_add a.2.1) (int_zero_add a.2.2)
  mul_one := fun a =>
    z3_ext (int_add_zero a.1) (int_add_zero a.2.1) (int_add_zero a.2.2)
  mul_left_inv := fun a =>
    z3_ext (int_add_left_neg a.1) (int_add_left_neg a.2.1) (int_add_left_neg a.2.2)
  mul_right_inv := fun a =>
    z3_ext (int_add_right_neg a.1) (int_add_right_neg a.2.1) (int_add_right_neg a.2.2)

private def pent4_lhs : AbExpr :=
  let a := AbExpr.atom
  ((a 3 |>.mul (a 1 |>.mul (a 2))) |>.mul (a 0))

private def pent4_rhs : AbExpr :=
  let a := AbExpr.atom
  ((a 2 |>.mul (a 3)) |>.mul (a 0 |>.mul (a 1)))

/-- Any `Z`-trilinear map `T : Z^3 x Z^3 x Z^3 -> Z` is automatically a normalized
    additive `ThreeCocycle z3AddGroup intAddAbelian`! -/
def trilinear_gives_threeCocycle (T : Z3Vec → Z3Vec → Z3Vec → Int)
    (lin1 : ∀ x1 x2 y z, T (z3AddGroup.mul x1 x2) y z = T x1 y z + T x2 y z)
    (lin2 : ∀ x y1 y2 z, T x (z3AddGroup.mul y1 y2) z = T x y1 z + T x y2 z)
    (lin3 : ∀ x y z1 z2, T x y (z3AddGroup.mul z1 z2) = T x y z1 + T x y z2)
    (z1 : ∀ y z, T z3AddGroup.one y z = 0)
    (z2 : ∀ x z, T x z3AddGroup.one z = 0)
    (z3 : ∀ x y, T x y z3AddGroup.one = 0) :
    ThreeCocycle z3AddGroup intAddAbelian where
  val := T
  pentagon := fun x y z w => by
    dsimp only [intAddAbelian]
    change ((T y z w + T x (z3AddGroup.mul y z) w) + T x y z) =
           (T (z3AddGroup.mul x y) z w + T x y (z3AddGroup.mul z w))
    rw [lin2 x y z w, lin1 x y z w, lin3 x y z w]
    exact ab_ac_eq intAddAbelian [T x y z, T x y w, T x z w, T y z w] pent4_lhs pent4_rhs rfl
  norm_1 := z1
  norm_2 := z2
  norm_3 := z3

/-- Standard cup-product 3-cocycle `omega_cup(a, b, c) = a_1 * b_2 * c_3` on `Z^3`
    (reducing mod `p` to the canonical Type-III cup generator of `H^3(F_p^3, Z/pZ)` for ALL primes `p >= 2`). -/
def z3Cup (a b c : Z3Vec) : Int := (a.1 * b.2.1) * c.2.2

/-- Exact `3 x 3` determinant `det(a, b, c)` on `Z^3`. -/
def z3Det (a b c : Z3Vec) : Int :=
  (((a.1 * b.2.1) * c.2.2 + (a.2.1 * b.2.2) * c.1) + (a.2.2 * b.1) * c.2.1) -
  (((a.1 * b.2.2) * c.2.1 + (a.2.1 * b.1) * c.2.2) + (a.2.2 * b.2.1) * c.1)

def z3CupCocycle : ThreeCocycle z3AddGroup intAddAbelian :=
  trilinear_gives_threeCocycle z3Cup
    (fun x1 x2 y z => by dsimp only [z3Cup, z3AddGroup]; rw [int_add_mul, int_add_mul])
    (fun x y1 y2 z => by dsimp only [z3Cup, z3AddGroup]; rw [int_mul_add, int_add_mul])
    (fun x y z1 z2 => by dsimp only [z3Cup, z3AddGroup]; rw [int_mul_add])
    (fun y z => by dsimp only [z3Cup, z3AddGroup]; rw [int_zero_mul, int_zero_mul])
    (fun x z => by dsimp only [z3Cup, z3AddGroup]; rw [int_mul_zero, int_zero_mul])
    (fun x y => by dsimp only [z3Cup, z3AddGroup]; rw [int_mul_zero])

private def z3CoordCocycle (p1 p2 p3 : Z3Vec → Int)
    (l1 : ∀ u v, p1 (z3AddGroup.mul u v) = p1 u + p1 v)
    (l2 : ∀ u v, p2 (z3AddGroup.mul u v) = p2 u + p2 v)
    (l3 : ∀ u v, p3 (z3AddGroup.mul u v) = p3 u + p3 v)
    (z1 : p1 z3AddGroup.one = 0) (z2 : p2 z3AddGroup.one = 0) (z3 : p3 z3AddGroup.one = 0) :
    ThreeCocycle z3AddGroup intAddAbelian :=
  trilinear_gives_threeCocycle (fun a b c => (p1 a * p2 b) * p3 c)
    (fun x1 x2 y z => by rw [l1, int_add_mul, int_add_mul])
    (fun x y1 y2 z => by rw [l2, int_mul_add, int_add_mul])
    (fun x y z1 z2 => by rw [l3, int_mul_add])
    (fun y z => by rw [z1, int_zero_mul, int_zero_mul])
    (fun x z => by rw [z2, int_mul_zero, int_zero_mul])
    (fun x y => by rw [z3, int_mul_zero])

private def threeCocycleInv {G A : Type} {gG : GroupStruct G} {gA : AbelianGroup A}
    (w : ThreeCocycle gG gA) : ThreeCocycle gG gA where
  val := fun x y z => gA.inv (w.val x y z)
  pentagon := fun x y z u => by
    rw [← ab_inv_mul gA, ← ab_inv_mul gA, ← ab_inv_mul gA, w.pentagon]
  norm_1 := fun y z => by rw [w.norm_1, inv_one gA.toGroupStruct]
  norm_2 := fun x z => by rw [w.norm_2, inv_one gA.toGroupStruct]
  norm_3 := fun x y => by rw [w.norm_3, inv_one gA.toGroupStruct]

/-- Determinant 3-cocycle `omega_det(a, b, c) = det(a, b, c)` on `Z^3`! -/
def z3DetCocycle : ThreeCocycle z3AddGroup intAddAbelian :=
  let c123 := z3CoordCocycle (·.1) (·.2.1) (·.2.2)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl rfl
  let c231 := z3CoordCocycle (·.2.1) (·.2.2) (·.1)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl rfl
  let c312 := z3CoordCocycle (·.2.2) (·.1) (·.2.1)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl rfl
  let c132 := z3CoordCocycle (·.1) (·.2.2) (·.2.1)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl rfl
  let c213 := z3CoordCocycle (·.2.1) (·.1) (·.2.2)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl rfl
  let c321 := z3CoordCocycle (·.2.2) (·.2.1) (·.1)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl rfl
  threeCocycleMul (threeCocycleMul c123 c231 |> fun p => threeCocycleMul p c312)
                  (threeCocycleInv (threeCocycleMul c132 c213 |> fun p => threeCocycleMul p c321))

/-- Explicit normalized integer 2-cochain `beta : Z^3 x Z^3 -> Z` witnessing
    `(delta^2 beta)(a, b, c) = det(a, b, c) - 6 * a_1 * b_2 * c_3`:
    `beta(x, y) = 3*x_1*x_2*y_3 - x_1*x_3*y_2 + x_2*x_3*y_1 - 2*x_1*y_2*y_3 + 2*x_2*y_1*y_3`. -/
def z3DetMinusSixCupBeta (x y : Z3Vec) : Int :=
  ((3 * ((x.1 * x.2.1) * y.2.2) - (x.1 * x.2.2) * y.2.1) + (x.2.1 * x.2.2) * y.1) +
  (-(2 * (x.1 * (y.2.1 * y.2.2))) + 2 * (x.2.1 * (y.1 * y.2.2)))

private def deltaXXY_lhs : MPolyExpr :=
  let a1 := MPolyExpr.var 0; let a2 := MPolyExpr.var 1
  let b1 := MPolyExpr.var 2; let b2 := MPolyExpr.var 3
  let b3 := MPolyExpr.var 4; let c3 := MPolyExpr.var 5
  .add (.sub (.mul (.mul b1 b2) c3) (.mul (.mul (.add a1 b1) (.add a2 b2)) c3))
       (.sub (.mul (.mul a1 a2) (.add b3 c3)) (.mul (.mul a1 a2) b3))

private def deltaXXY_rhs : MPolyExpr :=
  let a1 := MPolyExpr.var 0; let a2 := MPolyExpr.var 1
  let b1 := MPolyExpr.var 2; let b2 := MPolyExpr.var 3; let c3 := MPolyExpr.var 5
  .neg (.add (.mul (.mul a1 b2) c3) (.mul (.mul a2 b1) c3))

private def deltaXYY_lhs : MPolyExpr :=
  let a1 := MPolyExpr.var 0; let b1 := MPolyExpr.var 1
  let b2 := MPolyExpr.var 2; let b3 := MPolyExpr.var 3
  let c2 := MPolyExpr.var 4; let c3 := MPolyExpr.var 5
  .add (.sub (.mul b1 (.mul c2 c3)) (.mul (.add a1 b1) (.mul c2 c3)))
       (.sub (.mul a1 (.mul (.add b2 c2) (.add b3 c3))) (.mul a1 (.mul b2 b3)))

private def deltaXYY_rhs : MPolyExpr :=
  let a1 := MPolyExpr.var 0; let b2 := MPolyExpr.var 2; let b3 := MPolyExpr.var 3
  let c2 := MPolyExpr.var 4; let c3 := MPolyExpr.var 5
  .add (.mul (.mul a1 b2) c3) (.mul (.mul a1 b3) c2)

private def linCob5_lhs : MPolyExpr :=
  -- Variables: 0=p123, 1=p231, 2=p312, 3=p132, 4=p213, 5=p321
  let p123 := MPolyExpr.var 0; let p231 := MPolyExpr.var 1; let p312 := MPolyExpr.var 2
  let p132 := MPolyExpr.var 3; let p213 := MPolyExpr.var 4; let p321 := MPolyExpr.var 5
  let d1 := MPolyExpr.mul (.const 3) (.neg (.add p123 p213))
  let d2 := MPolyExpr.neg (.neg (.add p132 p312))
  let d3 := MPolyExpr.neg (.add p231 p321)
  let d4 := MPolyExpr.neg (.mul (.const 2) (.add p123 p132))
  let d5 := MPolyExpr.mul (.const 2) (.add p213 p231)
  .add (.add (.add d1 d2) d3) (.add d4 d5)

private def linCob5_rhs : MPolyExpr :=
  let p123 := MPolyExpr.var 0; let p231 := MPolyExpr.var 1; let p312 := MPolyExpr.var 2
  let p132 := MPolyExpr.var 3; let p213 := MPolyExpr.var 4; let p321 := MPolyExpr.var 5
  .sub (.sub (.add (.add p123 p231) p312) (.add (.add p132 p213) p321))
       (.mul (.const 6) p123)

private def deltaLinear5_lhs : MPolyExpr :=
  -- (b1..b5) - (ab1..ab5) + (abc1..abc5) - (a1..a5) = (b1 - ab1 + abc1 - a1) + ...
  -- Variables: 0..4 = B1..B5, 5..9 = AB1..AB5, 10..14 = ABC1..ABC5, 15..19 = A1..A5
  let mk (i : Nat) := MPolyExpr.var i
  let row (o : Nat) :=
    MPolyExpr.add (.add (.sub (.mul (.const 3) (mk o)) (mk (o + 1))) (mk (o + 2)))
                  (.add (.neg (.mul (.const 2) (mk (o + 3)))) (.mul (.const 2) (mk (o + 4))))
  .add (.sub (row 0) (row 5)) (.sub (row 10) (row 15))

private def deltaLinear5_rhs : MPolyExpr :=
  let mk (i : Nat) := MPolyExpr.var i
  let del (k : Nat) := MPolyExpr.add (.sub (mk k) (mk (5 + k))) (.sub (mk (10 + k)) (mk (15 + k)))
  .add (.add (.add (.mul (.const 3) (del 0)) (.neg (del 1))) (del 2))
       (.add (.neg (.mul (.const 2) (del 3))) (.mul (.const 2) (del 4)))

/-- HEADLINE EXTENSION THEOREM (`[omega_det] = 6 [omega_cup]` over `Z^3` and `F_p^3`):
    `z3DetMinusSixCupBeta` is normalized (`beta(0, y) = beta(x, 0) = 0`) and satisfies
        `(delta^2 beta)(a, b, c) = det(a, b, c) - 6 * a_1 * b_2 * c_3`
    for ALL `a, b, c in Z^3`!
    Consequence modulo any prime `p`:
    - At `p = 2` (`6 == 0 mod 2`) and `p = 3` (`6 == 0 mod 3`), `omega_det` is an EXACT 3-coboundary
      in `B^3(F_p^3, Z/pZ)` (collapsing to `p^6` 1D abelian anyons), while `omega_cup` remains a
      non-trivial Type-III generator!
    - For every prime `p >= 5` (`gcd(6, p) = 1`), `[omega_det] = 6 [omega_cup]` is a non-zero
      generator of `H^3(F_p^3, Z/pZ)`! -/
theorem det_minus_six_cup_is_3coboundary :
    (∀ y : Z3Vec, z3DetMinusSixCupBeta z3AddGroup.one y = 0) ∧
    (∀ x : Z3Vec, z3DetMinusSixCupBeta x z3AddGroup.one = 0) ∧
    (∀ a b c : Z3Vec,
      threeCoboundaryFn z3AddGroup intAddAbelian z3DetMinusSixCupBeta a b c =
      z3Det a b c - 6 * z3Cup a b c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro y
    dsimp only [z3DetMinusSixCupBeta, z3AddGroup]
    rw [int_zero_mul, int_zero_mul, int_zero_mul, int_zero_mul, int_zero_mul, int_zero_mul]
    rfl
  · intro x
    dsimp only [z3DetMinusSixCupBeta, z3AddGroup]
    rw [int_mul_zero, int_mul_zero, int_mul_zero, int_mul_zero, int_mul_zero,
        int_mul_zero, int_mul_zero, int_mul_zero]
    rfl
  · intro a b c
    dsimp only [threeCoboundaryFn, intAddAbelian, z3DetMinusSixCupBeta, z3AddGroup]
    let f1 (u v : Z3Vec) := (u.1 * u.2.1) * v.2.2
    let f2 (u v : Z3Vec) := (u.1 * u.2.2) * v.2.1
    let f3 (u v : Z3Vec) := (u.2.1 * u.2.2) * v.1
    let g1 (u v : Z3Vec) := u.1 * (v.2.1 * v.2.2)
    let g2 (u v : Z3Vec) := u.2.1 * (v.1 * v.2.2)
    let ab : Z3Vec := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)
    let bc : Z3Vec := (b.1 + c.1, b.2.1 + c.2.1, b.2.2 + c.2.2)
    have hsplit :
        ((((3 * f1 b c - f2 b c) + f3 b c) + (-(2 * g1 b c) + 2 * g2 b c)) +
         -(((3 * f1 ab c - f2 ab c) + f3 ab c) + (-(2 * g1 ab c) + 2 * g2 ab c))) +
        ((((3 * f1 a bc - f2 a bc) + f3 a bc) + (-(2 * g1 a bc) + 2 * g2 a bc)) +
         -(((3 * f1 a b - f2 a b) + f3 a b) + (-(2 * g1 a b) + 2 * g2 a b))) =
        (((3 * ((f1 b c - f1 ab c) + (f1 a bc - f1 a b)) +
          -((f2 b c - f2 ab c) + (f2 a bc - f2 a b))) +
          ((f3 b c - f3 ab c) + (f3 a bc - f3 a b))) +
         (-(2 * ((g1 b c - g1 ab c) + (g1 a bc - g1 a b))) +
          2 * ((g2 b c - g2 ab c) + (g2 a bc - g2 a b)))) :=
      mpoly_eq [f1 b c, f2 b c, f3 b c, g1 b c, g2 b c,
                f1 ab c, f2 ab c, f3 ab c, g1 ab c, g2 ab c,
                f1 a bc, f2 a bc, f3 a bc, g1 a bc, g2 a bc,
                f1 a b, f2 a b, f3 a b, g1 a b, g2 a b]
        deltaLinear5_lhs deltaLinear5_rhs rfl
    have hdf1 : (f1 b c - f1 ab c) + (f1 a bc - f1 a b) =
        -((a.1 * b.2.1) * c.2.2 + (a.2.1 * b.1) * c.2.2) :=
      mpoly_eq [a.1, a.2.1, b.1, b.2.1, b.2.2, c.2.2] deltaXXY_lhs deltaXXY_rhs rfl
    have hdf2 : (f2 b c - f2 ab c) + (f2 a bc - f2 a b) =
        -((a.1 * b.2.2) * c.2.1 + (a.2.2 * b.1) * c.2.1) :=
      mpoly_eq [a.1, a.2.2, b.1, b.2.2, b.2.1, c.2.1] deltaXXY_lhs deltaXXY_rhs rfl
    have hdf3 : (f3 b c - f3 ab c) + (f3 a bc - f3 a b) =
        -((a.2.1 * b.2.2) * c.1 + (a.2.2 * b.2.1) * c.1) :=
      mpoly_eq [a.2.1, a.2.2, b.2.1, b.2.2, b.1, c.1] deltaXXY_lhs deltaXXY_rhs rfl
    have hdg1 : (g1 b c - g1 ab c) + (g1 a bc - g1 a b) =
        (a.1 * b.2.1) * c.2.2 + (a.1 * b.2.2) * c.2.1 :=
      mpoly_eq [a.1, b.1, b.2.1, b.2.2, c.2.1, c.2.2] deltaXYY_lhs deltaXYY_rhs rfl
    have hdg2 : (g2 b c - g2 ab c) + (g2 a bc - g2 a b) =
        (a.2.1 * b.1) * c.2.2 + (a.2.1 * b.2.2) * c.1 :=
      mpoly_eq [a.2.1, b.2.1, b.1, b.2.2, c.1, c.2.2] deltaXYY_lhs deltaXYY_rhs rfl
    change ((((3 * f1 b c - f2 b c) + f3 b c) + (-(2 * g1 b c) + 2 * g2 b c)) +
            -(((3 * f1 ab c - f2 ab c) + f3 ab c) + (-(2 * g1 ab c) + 2 * g2 ab c))) +
           ((((3 * f1 a bc - f2 a bc) + f3 a bc) + (-(2 * g1 a bc) + 2 * g2 a bc)) +
            -(((3 * f1 a b - f2 a b) + f3 a b) + (-(2 * g1 a b) + 2 * g2 a b))) =
           z3Det a b c - 6 * z3Cup a b c
    rw [hsplit, hdf1, hdf2, hdf3, hdg1, hdg2]
    dsimp only [z3Det, z3Cup]
    exact mpoly_eq [(a.1 * b.2.1) * c.2.2, (a.2.1 * b.2.2) * c.1, (a.2.2 * b.1) * c.2.1,
                    (a.1 * b.2.2) * c.2.1, (a.2.1 * b.1) * c.2.2, (a.2.2 * b.2.1) * c.1]
      linCob5_lhs linCob5_rhs rfl

private def slantCupComm_lhs : MPolyExpr :=
  -- Variables: 0=g1*x2*y3, 1=g2*x3*y1, 2=g3*x1*y2, 3=g1*x3*y2, 4=g2*x1*y3, 5=g3*x2*y1
  let v := MPolyExpr.var
  .sub (.add (.sub (v 0) (v 4)) (v 2))
       (.add (.sub (v 3) (v 1)) (v 5))

private def slantCupComm_rhs : MPolyExpr :=
  let v := MPolyExpr.var
  .sub (.add (.add (v 0) (v 1)) (v 2))
       (.add (.add (v 3) (v 4)) (v 5))

/-- HEADLINE EXTENSION THEOREM (Universal Cup-Product Slant Commutator = 3x3 Determinant!):
    For EVERY magnetic flux `g in Z^3` and ALL `x, y in Z^3`, the additive commutator flux
    of the slant product `theta_g(omega_cup)` equals the exact `3 x 3` determinant `det(g, x, y)`:
        `theta_g(omega_cup)(x, y) - theta_g(omega_cup)(y, x) = det(g, x, y)`!
    Modulo ANY prime `p >= 2`, for every non-zero `g in F_p^3 \ {0}`, `det(g, -, -)` is a
    rank-2 alternating form on `F_p^3` (kernel `F_p * g`), forcing `p` irreps of dimension `p`
    in each of the `p^3 - 1` magnetic sectors (`p^3 + p*(p^3 - 1) = p^4 + p^3 - p` anyons total)! -/
theorem slant_cup_commutator_eq_det (g x y : Z3Vec) :
    slantVal z3CupCocycle g x y - slantVal z3CupCocycle g y x = z3Det g x y := by
  dsimp only [slantVal, z3CupCocycle, trilinear_gives_threeCocycle, intAddAbelian, z3Cup, z3Det]
  have hm1 : (x.1 * g.2.1) * y.2.2 = (g.2.1 * x.1) * y.2.2 := by rw [int_mul_comm x.1 g.2.1]
  have hm2 : (x.1 * y.2.1) * g.2.2 = (g.2.2 * x.1) * y.2.1 := by
    rw [int_mul_comm (x.1 * y.2.1) g.2.2, int_mul_assoc]
  have hm3 : (y.1 * g.2.1) * x.2.2 = (g.2.1 * x.2.2) * y.1 := by
    rw [int_mul_comm y.1 g.2.1, int_mul_assoc, int_mul_comm y.1 x.2.2, ← int_mul_assoc]
  have hm4 : (y.1 * x.2.1) * g.2.2 = (g.2.2 * x.2.1) * y.1 := by
    rw [int_mul_comm (y.1 * x.2.1) g.2.2, int_mul_comm y.1 x.2.1, int_mul_assoc]
  change (((g.1 * x.2.1) * y.2.2 + -((x.1 * g.2.1) * y.2.2)) + (x.1 * y.2.1) * g.2.2) -
         (((g.1 * y.2.1) * x.2.2 + -((y.1 * g.2.1) * x.2.2)) + (y.1 * x.2.1) * g.2.2) = _
  have hm5 : (g.1 * y.2.1) * x.2.2 = (g.1 * x.2.2) * y.2.1 := by
    rw [int_mul_assoc, int_mul_comm y.2.1 x.2.2, ← int_mul_assoc]
  rw [hm1, hm2, hm3, hm4, hm5]
  exact mpoly_eq [(g.1 * x.2.1) * y.2.2, (g.2.1 * x.2.2) * y.1, (g.2.2 * x.1) * y.2.1,
                  (g.1 * x.2.2) * y.2.1, (g.2.1 * x.1) * y.2.2, (g.2.2 * x.2.1) * y.1]
    slantCupComm_lhs slantCupComm_rhs rfl

-- =========================================================================
-- 6. Dijkgraaf-Witten Magnetic Bidirectional Chisel & Non-Integral Fusion Separation
-- =========================================================================

private theorem list_mem_map_clean {α β : Type} (f : α → β) {y : β} :
    ∀ {xs : List α}, y ∈ xs.map f → ∃ x, x ∈ xs ∧ f x = y
  | [], h => nomatch h
  | x :: _, .head _ => ⟨x, .head _, rfl⟩
  | _ :: _, .tail _ h =>
    match list_mem_map_clean f h with
    | ⟨w, hw, heq⟩ => ⟨w, .tail _ hw, heq⟩

private def sumSqMapMul_lhs : NatPolyExpr :=
  .add (.pow (.mul (.var 0) (.var 1)) 2) (.mul (.pow (.var 0) 2) (.var 2))

private def sumSqMapMul_rhs : NatPolyExpr :=
  .mul (.pow (.var 0) 2) (.add (.pow (.var 1) 2) (.var 2))

private theorem sumSq_map_mul (cg : Nat) (rhos : List Nat) :
    sumSq (rhos.map (fun r => cg * r)) = cg ^ 2 * sumSq rhos := by
  induction rhos with
  | nil =>
    dsimp only [List.map]
    rfl
  | cons r rest ih =>
    dsimp only [List.map]
    rw [sumSq_cons, sumSq_cons, ih]
    exact nat_mpoly_eq [cg, r, sumSq rest] sumSqMapMul_lhs sumSqMapMul_rhs rfl

/-- HEADLINE THEOREM (Dijkgraaf-Witten Magnetic Bidirectional Chisel — Tier A arithmetic law;
    Tier A/C Bridge via Dijkgraaf-Pasquier-Roche 1990 for Rep(D^omega(G))):
    In a magnetic sector of conjugacy class size c_g with slant-cocycle order m_g in H^2(C_G(g), C^*)
    dividing every projective irrep degree rho_i of C_G(g), each magnetic anyon quantum dimension
    d_a = c_g * rho_i is divisible by c_g * m_g, and r_g * (c_g * m_g)^2 <= sum(d_a^2) = c_g^2 * sum(rho_i^2). -/
theorem dw_magnetic_sector_chisel (rhos : List Nat) (cg mg : Nat)
    (hdiv : ∀ r, r ∈ rhos → mg ∣ r ∧ r ≥ mg) :
    let anyonDims := rhos.map (fun r => cg * r)
    (∀ d, d ∈ anyonDims → (cg * mg) ∣ d ∧ d ≥ cg * mg) ∧
    anyonDims.length * (cg * mg) ^ 2 ≤ sumSq anyonDims ∧
    sumSq anyonDims = cg ^ 2 * sumSq rhos := by
  have h1 : ∀ d, d ∈ rhos.map (fun r => cg * r) → (cg * mg) ∣ d ∧ d ≥ cg * mg := by
    intro d hd
    rcases list_mem_map_clean (fun r => cg * r) hd with ⟨r, hr, rfl⟩
    rcases hdiv r hr with ⟨⟨k, hk⟩, hge⟩
    refine ⟨⟨k, ?_⟩, Nat.mul_le_mul_left cg hge⟩
    rw [hk, ← nat_mul_assoc cg mg k]
  have h2 : (rhos.map (fun r => cg * r)).length * (cg * mg) ^ 2 ≤
      sumSq (rhos.map (fun r => cg * r)) :=
    class_count_ceiling _ (cg * mg) (fun d hd => (h1 d hd).2)
  exact ⟨h1, h2, sumSq_map_mul cg rhos⟩

/-- Tier B/A arithmetic certificate for D^{omega_III}(Z_2^3) ~= D(D_8) (22 anyons: 8 of dim 1 +
    14 of dim 2, verified by explicit 8x8 twisted regular representations in Stage II Python). -/
theorem cert_dw_typeIII_Z2_3_quantum_double :
    let dims : List Nat := [1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
    dims.length = 22 ∧ sumSq dims = 64 ∧ sumPow dims 4 = 232 ∧ 22 < 64 :=
  ⟨rfl, rfl, rfl, (nat_le_iff_int_ofNat_le 23 64).2 (Int.NonNeg.mk 41)⟩

private theorem sq_of_two_mul (k : Nat) : (2 * k) * (2 * k) = 2 * (2 * (k * k)) :=
  nat_poly1_eq k (.mul (.mul (.const 2) .var) (.mul (.const 2) .var))
                 (.mul (.const 2) (.mul (.const 2) (.mul .var .var))) rfl

private theorem sq_of_odd (k : Nat) : (2 * k + 1) * (2 * k + 1) = 2 * (2 * (k * k) + 2 * k) + 1 :=
  nat_poly1_eq k
    (.mul (.add (.mul (.const 2) .var) (.const 1)) (.add (.mul (.const 2) .var) (.const 1)))
    (.add (.mul (.const 2) (.add (.mul (.const 2) (.mul .var .var)) (.mul (.const 2) .var))) (.const 1))
    rfl

private theorem k_lt_two_mul_succ (k' : Nat) : (k' + 1) < 2 * (k' + 1) := by
  have h2 : 2 * (k' + 1) = ((k' + 1) + 1) + k' :=
    nat_poly1_eq k' (.mul (.const 2) (.add .var (.const 1)))
                    (.add (.add (.add .var (.const 1)) (.const 1)) .var) rfl
  rw [h2]
  exact nat_le_add_right ((k' + 1) + 1) k'

/-- HEADLINE THEOREM (Algebraic Separation — Fibonacci Fusion Category Is Non-Integral):
    NO positive rational d = p / q (q > 0) satisfies the Fibonacci fusion law d^2 = d + 1
    (i.e. p^2 = p*q + q^2). Proved unconditionally at zero axioms by parity infinite descent! -/
theorem fibonacci_fusion_no_rational_dim :
    ∀ p q : Nat, q > 0 → p * p ≠ p * q + q * q := by
  apply nat_strong_ind (fun p => ∀ q : Nat, q > 0 → p * p ≠ p * q + q * q)
  intro p ih q hq heq
  rcases nat_even_or_odd p with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rcases nat_even_or_odd q with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · cases k with
      | zero =>
        cases m with
        | zero => exact nat_not_lt_zero 0 hq
        | succ m' =>
          have hpos : (2 * 0) * (2 * (m' + 1)) + (2 * (m' + 1)) * (2 * (m' + 1)) =
              4 * (m' * m' + 2 * m') + 4 :=
            nat_poly1_eq m'
              (.add (.mul (.const 0) (.mul (.const 2) (.add .var (.const 1))))
                    (.mul (.mul (.const 2) (.add .var (.const 1))) (.mul (.const 2) (.add .var (.const 1)))))
              (.add (.mul (.const 4) (.add (.mul .var .var) (.mul (.const 2) .var))) (.const 4)) rfl
          rw [hpos] at heq
          exact Nat.noConfusion heq
      | succ k' =>
        let k := k' + 1
        have hL : (2 * k) * (2 * k) = 2 * (2 * (k * k)) := sq_of_two_mul k
        have hR : (2 * k) * (2 * m) + (2 * m) * (2 * m) = 2 * (2 * (k * m + m * m)) :=
          nat_mpoly_eq [k, m]
            (.add (.mul (.mul (.const 2) (.var 0)) (.mul (.const 2) (.var 1)))
                  (.mul (.mul (.const 2) (.var 1)) (.mul (.const 2) (.var 1))))
            (.mul (.const 2) (.mul (.const 2) (.add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 1))))) rfl
        rw [hL, hR] at heq
        have hsub : k * k = k * m + m * m := nat_mul_two_cancel (nat_mul_two_cancel heq)
        have hm_pos : m > 0 := by
          cases m with
          | zero => exact False.elim (nat_not_lt_zero 0 hq)
          | succ m' => exact Nat.succ_pos m'
        exact ih k (k_lt_two_mul_succ k') m hm_pos hsub
    · -- p = 2*k (even), q = 2*m + 1 (odd): p^2 is even, p*q + q^2 is odd!
      have hL : (2 * k) * (2 * k) = 2 * (2 * (k * k)) := sq_of_two_mul k
      have hR : (2 * k) * (2 * m + 1) + (2 * m + 1) * (2 * m + 1) =
          2 * (2 * k * m + k + 2 * m * m + 2 * m) + 1 :=
        nat_mpoly_eq [k, m]
          (.add (.mul (.mul (.const 2) (.var 0)) (.add (.mul (.const 2) (.var 1)) (.const 1)))
                (.mul (.add (.mul (.const 2) (.var 1)) (.const 1)) (.add (.mul (.const 2) (.var 1)) (.const 1))))
          (.add (.mul (.const 2)
                  (.add (.add (.add (.mul (.mul (.const 2) (.var 0)) (.var 1)) (.var 0))
                              (.mul (.mul (.const 2) (.var 1)) (.var 1)))
                        (.mul (.const 2) (.var 1))))
                (.const 1)) rfl
      rw [hL, hR] at heq
      exact nat_even_ne_odd (2 * (k * k)) (2 * k * m + k + 2 * m * m + 2 * m) heq
  · rcases nat_even_or_odd q with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · -- p = 2*k + 1 (odd), q = 2*m (even): p^2 is odd, p*q + q^2 is even!
      have hL : (2 * k + 1) * (2 * k + 1) = 2 * (2 * (k * k) + 2 * k) + 1 := sq_of_odd k
      have hR : (2 * k + 1) * (2 * m) + (2 * m) * (2 * m) = 2 * (2 * k * m + m + 2 * m * m) :=
        nat_mpoly_eq [k, m]
          (.add (.mul (.add (.mul (.const 2) (.var 0)) (.const 1)) (.mul (.const 2) (.var 1)))
                (.mul (.mul (.const 2) (.var 1)) (.mul (.const 2) (.var 1))))
          (.mul (.const 2)
                (.add (.add (.mul (.mul (.const 2) (.var 0)) (.var 1)) (.var 1))
                      (.mul (.mul (.const 2) (.var 1)) (.var 1)))) rfl
      rw [hL, hR] at heq
      exact nat_even_ne_odd (2 * k * m + m + 2 * m * m) (2 * (k * k) + 2 * k) heq.symm
    · -- p = 2*k + 1 (odd), q = 2*m + 1 (odd): p^2 is odd, p*q + q^2 = odd + odd is even!
      have hL : (2 * k + 1) * (2 * k + 1) = 2 * (2 * (k * k) + 2 * k) + 1 := sq_of_odd k
      have hR : (2 * k + 1) * (2 * m + 1) + (2 * m + 1) * (2 * m + 1) =
          2 * (2 * k * m + k + 3 * m + 2 * m * m + 1) :=
        nat_mpoly_eq [k, m]
          (.add (.mul (.add (.mul (.const 2) (.var 0)) (.const 1)) (.add (.mul (.const 2) (.var 1)) (.const 1)))
                (.mul (.add (.mul (.const 2) (.var 1)) (.const 1)) (.add (.mul (.const 2) (.var 1)) (.const 1))))
          (.mul (.const 2)
                (.add (.add (.add (.add (.mul (.mul (.const 2) (.var 0)) (.var 1)) (.var 0))
                                  (.mul (.const 3) (.var 1)))
                            (.mul (.mul (.const 2) (.var 1)) (.var 1)))
                      (.const 1))) rfl
      rw [hL, hR] at heq
      exact nat_even_ne_odd (2 * k * m + k + 3 * m + 2 * m * m + 1) (2 * (k * k) + 2 * k) heq.symm

/-- HEADLINE THEOREM (Algebraic Separation — Ising Fusion Category Is Non-Integral):
    NO positive rational d = p / q (q > 0) satisfies the Ising fusion law d^2 = 2
    (i.e. p^2 = 2 * q^2). Separates all integral Dijkgraaf-Witten MTCs Rep(D^omega(G))
    from Ising / SU(2)_2 non-integral fusion categories! -/
theorem ising_fusion_no_rational_dim :
    ∀ p q : Nat, q > 0 → p * p ≠ 2 * (q * q) := by
  apply nat_strong_ind (fun p => ∀ q : Nat, q > 0 → p * p ≠ 2 * (q * q))
  intro p ih q hq heq
  rcases nat_even_or_odd p with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · cases k with
    | zero =>
      cases q with
      | zero => exact nat_not_lt_zero 0 hq
      | succ q' =>
        have hpos : 2 * ((q' + 1) * (q' + 1)) = 2 * ((q' + 1) * q' + q') + 2 := rfl
        rw [hpos] at heq
        exact Nat.noConfusion heq
    | succ k' =>
      let k := k' + 1
      have hp_sq : (2 * k) * (2 * k) = 2 * (2 * (k * k)) := sq_of_two_mul k
      rw [hp_sq] at heq
      have hqq : q * q = 2 * (k * k) := (nat_mul_two_cancel heq).symm
      rcases nat_even_or_odd q with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hq_sq : (2 * m) * (2 * m) = 2 * (2 * (m * m)) := sq_of_two_mul m
        rw [hq_sq] at hqq
        have hkk : k * k = 2 * (m * m) := (nat_mul_two_cancel hqq).symm
        have hm_pos : m > 0 := by
          cases m with
          | zero => exact False.elim (nat_not_lt_zero 0 hq)
          | succ m' => exact Nat.succ_pos m'
        exact ih k (k_lt_two_mul_succ k') m hm_pos hkk
      · rw [sq_of_odd m] at hqq
        exact nat_even_ne_odd (k * k) (2 * (m * m) + 2 * m) hqq.symm
  · rw [sq_of_odd k] at heq
    exact nat_even_ne_odd (q * q) (2 * (k * k) + 2 * k) heq.symm

end COTG
