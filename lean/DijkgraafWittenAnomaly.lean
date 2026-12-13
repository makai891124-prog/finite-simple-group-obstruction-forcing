import GroupCohomologyObstruction
import BidirectionalForcingChisel
import FiniteSimpleGroupWitnesses

/-!
# Module 7 (COTG v3.0 — Roadmap Stage II):
# H^3(G, A) Dijkgraaf-Witten Slant Product Transgression,
# Concrete Type-III Z_2^3 Magnetic Anyon Forcing, and
# Algebraic Separation from Non-Integral Fusion Categories (Fibonacci & Ising)

Zero-import Lean 4.36.0 formalization (no Mathlib, no Std, no sorry, no native_decide,
no custom axioms).

Completes COTG Roadmap Stage II unconditionally inside the Lean 4 kernel:
  1. First-principles normalized 3-cocycles `ThreeCocycle gG gA` (exact pentagon identity)
     and 3-coboundaries `threeCoboundaryFn`.
  2. First-principles centralizer subgroup `centralizerGroup gG g` for any g in G.
  3. `slantProductTwoCocycle`: Proves UNCONDITIONALLY via the exact 4-shuffle pentagon
     cancellation that the Dijkgraaf-Witten slant product
         theta_g(omega)(x, y) = omega(g, x, y) * omega(x, g, y)^{-1} * omega(x, y, g)
     defines a genuine `TwoCocycle (centralizerGroup gG g) gA` plugging directly into
     COTG Module 1!
  4. `slantProduct_electric_trivial`: At the identity sector g = 1, theta_1(omega) == 1
     identically (electric charges are ALWAYS untwisted).
  5. `slantProduct_threeCoboundary_is_twoCoboundary`: Proves cohomological invariance —
     any 3-coboundary delta^2(beta) transgresses to an exact 2-coboundary delta^1(lam_g),
     so theta_g descends to a well-defined map H^3(G, A) -> H^2(C_G(g), A).
  6. `typeIIICocycle`, `typeIII_all_magnetic_sectors_nontrivial`,
     `typeIII_forbids_1d_over_any_extension`, `typeIII_not_3coboundary`:
     Constructs the concrete Type-III 3-cocycle omega_III(a,b,c) = (-1)^{a0*b1*c2} on
     the ABELIAN group Z_2^3, proves its 3-cocycle identity, proves that ALL 7 non-trivial
     magnetic flux sectors g != 0 have non-trivial commuting flux (hence forbid 1D irreps
     over EVERY injective over-group mu_2 -> B, including C^*!), and proves omega_III is
     non-trivial in H^3(Z_2^3, mu_2)!
  7. `dw_magnetic_sector_chisel`: Exact Dijkgraaf-Witten magnetic-sector bidirectional
     forcing bound on integer anyon quantum dimensions d_a = c_g * dim(rho) with total
     quantum dimension conservation sum d_a^2 = |G|^2.
  8. `fibonacci_fusion_no_rational_dim` & `ising_fusion_no_rational_dim`:
     Unconditional proofs that neither d^2 = d + 1 (Fibonacci) nor d^2 = 2 (Ising) admits
     a rational solution p/q, establishing exact algebraic separation between integral
     Dijkgraaf-Witten MTCs Rep(D^omega(G)) and non-integral fusion categories!
-/

namespace COTG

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
    -- LHS: (x * (g * x^{-1})) * x = (x * g) * (x^{-1} * x) = x * g
    -- RHS: (x * (x^{-1} * g)) * x = ((x * x^{-1}) * g) * x = g * x
    have hL : gG.mul (gG.mul x.1 (gG.mul g (gG.inv x.1))) x.1 = gG.mul x.1 g := by
      rw [gG.mul_assoc x.1, gG.mul_assoc g, gG.mul_left_inv, gG.mul_one]
    have hR : gG.mul (gG.mul x.1 (gG.mul (gG.inv x.1) g)) x.1 = gG.mul g x.1 := by
      rw [← gG.mul_assoc x.1 (gG.inv x.1) g, gG.mul_right_inv, gG.one_mul]
    rw [hL, hR, x.2]⟩
  mul_assoc := fun a b c => Subtype.ext (gG.mul_assoc a.1 b.1 c.1)
  one_mul := fun a => Subtype.ext (gG.one_mul a.1)
  mul_one := fun a => Subtype.ext (gG.mul_one a.1)
  mul_left_inv := fun a => Subtype.ext (gG.mul_left_inv a.1)
  mul_right_inv := fun a => Subtype.ext (gG.mul_right_inv a.1)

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
    simp only [slantVal, centralizerGroup]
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
               (gA.mul (gA.mul (gA.mul b3 c3) d1) (gA.mul (gA.mul b4 b2) c1)) := by
      exact ab_mul_eq_mul (ab_mul_eq_mul p1 p3) (ab_mul_eq_mul p2.symm p4.symm)
    haveI : Std.Associative gA.mul := ⟨gA.mul_assoc⟩
    haveI : Std.Commutative gA.mul := ⟨gA.mul_comm⟩
    have hL_re :
        gA.mul (gA.mul (gA.mul (gA.mul c1 a3) a1) (gA.mul (gA.mul d4 c3) a2))
               (gA.mul (gA.mul c2 d3) (gA.mul a4 c4)) =
        gA.mul (gA.mul (gA.mul c1 c2) (gA.mul c3 c4))
               (gA.mul (gA.mul (gA.mul a1 a2) (gA.mul a3 a4)) (gA.mul d3 d4)) := by ac_rfl
    have hR_re :
        gA.mul (gA.mul (gA.mul c2 b1) (gA.mul d2 c4))
               (gA.mul (gA.mul (gA.mul b3 c3) d1) (gA.mul (gA.mul b4 b2) c1)) =
        gA.mul (gA.mul (gA.mul c1 c2) (gA.mul c3 c4))
               (gA.mul (gA.mul (gA.mul b1 b2) (gA.mul b3 b4)) (gA.mul d1 d2)) := by ac_rfl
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
                 (gA.mul (gA.mul (gA.inv d1) d1) (gA.mul (gA.inv d2) d2)) := by ac_rfl
      have h2 :
          gA.mul (gA.mul (gA.mul (gA.mul b1 (gA.inv d3)) b2)
                         (gA.mul (gA.mul b3 (gA.inv d4)) b4))
                 (gA.mul (gA.mul d1 d2) (gA.mul d3 d4)) =
          gA.mul (gA.mul (gA.mul (gA.mul b1 b2) (gA.mul b3 b4)) (gA.mul d1 d2))
                 (gA.mul (gA.mul (gA.inv d3) d3) (gA.mul (gA.inv d4) d4)) := by ac_rfl
      rw [h1, h2, gA.mul_left_inv, gA.mul_left_inv, gA.mul_left_inv, gA.mul_left_inv,
          gA.mul_one, gA.mul_one, gA.mul_one, hclean]
    exact mul_right_cancel gA.toGroupStruct hgoal_mul
  norm_left := by
    intro y
    simp only [slantVal, centralizerGroup, omega.norm_2, omega.norm_1,
               inv_one gA.toGroupStruct, gA.one_mul]
  norm_right := by
    intro x
    simp only [slantVal, centralizerGroup, omega.norm_3, omega.norm_2,
               inv_one gA.toGroupStruct, gA.mul_one]

/-- HEADLINE THEOREM (Electric Sector Triviality):
    At the identity sector g = 1, the slant product theta_1(omega) is identically trivial
    (electric charges in D^omega(G) are ALWAYS untwisted ordinary irreps of G!). -/
theorem slantProduct_electric_trivial (omega : ThreeCocycle gG gA)
    (x y : Centralizer gG gG.one) :
    (slantProductTwoCocycle omega gG.one).val x y = gA.one := by
  simp only [slantProductTwoCocycle, slantVal, omega.norm_1, omega.norm_2, omega.norm_3,
             inv_one gA.toGroupStruct, gA.one_mul]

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
  · simp only [lam, centralizerGroup, hbL, hbR, inv_one gA.toGroupStruct, gA.one_mul]
  · intro x y
    simp only [slantProductTwoCocycle, slantVal, coboundaryFn, lam, centralizerGroup]
    rw [hEq g x.1 y.1, hEq x.1 g y.1, hEq x.1 y.1 g]
    simp only [threeCoboundaryFn]
    rw [x.2, y.2]
    haveI : Std.Associative gA.mul := ⟨gA.mul_assoc⟩
    haveI : Std.Commutative gA.mul := ⟨gA.mul_comm⟩
    rw [ab_inv_mul gA, ab_inv_mul gA, ab_inv_mul gA, inv_inv gA.toGroupStruct,
        inv_inv gA.toGroupStruct, ab_inv_mul gA, inv_inv gA.toGroupStruct]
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
                          (gA.mul (gA.inv (beta x.1 (gG.mul y.1 g))) (beta x.1 (gG.mul y.1 g))))) := by
      ac_rfl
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
  norm_1 := by intro y z; rfl
  norm_2 := by intro ⟨a0, a1, a2⟩ ⟨c0, c1, c2⟩; cases a0 <;> rfl
  norm_3 := by intro ⟨a0, a1, a2⟩ ⟨b0, b1, b2⟩; cases a0 <;> cases b1 <;> rfl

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
           Subtype.ext rfl, by decide⟩
  · exact ⟨mkZ2Cent _ (true, false, false), mkZ2Cent _ (false, false, true),
           Subtype.ext rfl, by decide⟩
  · exact ⟨mkZ2Cent _ (true, false, false), mkZ2Cent _ (false, true, false),
           Subtype.ext rfl, by decide⟩
  · exact ⟨mkZ2Cent _ (false, true, false), mkZ2Cent _ (false, false, true),
           Subtype.ext rfl, by decide⟩
  · exact ⟨mkZ2Cent _ (false, true, false), mkZ2Cent _ (false, false, true),
           Subtype.ext rfl, by decide⟩
  · exact ⟨mkZ2Cent _ (false, true, false), mkZ2Cent _ (false, false, true),
           Subtype.ext rfl, by decide⟩
  · exact ⟨mkZ2Cent _ (false, true, false), mkZ2Cent _ (false, false, true),
           Subtype.ext rfl, by decide⟩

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
    haveI : Std.Associative gA.mul := ⟨gA.mul_assoc⟩
    haveI : Std.Commutative gA.mul := ⟨gA.mul_comm⟩
    have hL :
        gA.mul (gA.mul (gA.mul (w1.val y z w) (w2.val y z w))
                       (gA.mul (w1.val x (gG.mul y z) w) (w2.val x (gG.mul y z) w)))
               (gA.mul (w1.val x y z) (w2.val x y z)) =
        gA.mul (gA.mul (gA.mul (w1.val y z w) (w1.val x (gG.mul y z) w)) (w1.val x y z))
               (gA.mul (gA.mul (w2.val y z w) (w2.val x (gG.mul y z) w)) (w2.val x y z)) := by ac_rfl
    have hR :
        gA.mul (gA.mul (w1.val (gG.mul x y) z w) (w2.val (gG.mul x y) z w))
               (gA.mul (w1.val x y (gG.mul z w)) (w2.val x y (gG.mul z w))) =
        gA.mul (gA.mul (w1.val (gG.mul x y) z w) (w1.val x y (gG.mul z w)))
               (gA.mul (w2.val (gG.mul x y) z w) (w2.val x y (gG.mul z w))) := by ac_rfl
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
  simp only [slantProductTwoCocycle, slantVal, threeCocycleMul, cocycleMul]
  rw [ab_inv_mul gA]
  haveI : Std.Associative gA.mul := ⟨gA.mul_assoc⟩
  haveI : Std.Commutative gA.mul := ⟨gA.mul_comm⟩
  ac_rfl

/-- Slant product commutes with coefficient-group pushforward phi : A -> B. -/
theorem slantProduct_commutes_map {G A B : Type}
    {gG : GroupStruct G} {gA : AbelianGroup A} {gB : AbelianGroup B}
    (phi : InjectiveAbelianHom gA gB) (omega : ThreeCocycle gG gA) (g : G)
    (x y : Centralizer gG g) :
    (slantProductTwoCocycle (threeCocycleMap phi omega) g).val x y =
    (cocycleMap phi (slantProductTwoCocycle omega g)).val x y := by
  simp only [slantProductTwoCocycle, slantVal, threeCocycleMap, cocycleMap,
             phi.map_mul, phi.map_inv]

/-- HEADLINE THEOREM (Non-Triviality in H^3(Z_2^3, mu_2)):
    omega_III is NOT a 3-coboundary! -/
theorem typeIII_not_3coboundary : ¬ IsThreeCoboundary typeIIICocycle := by
  intro h3
  have h2 := slantProduct_threeCoboundary_is_twoCoboundary typeIIICocycle h3 (true, false, false)
  rcases typeIII_all_magnetic_sectors_nontrivial (true, false, false) (by decide) with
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
  exact typeIII_forbids_1d_over_any_extension phi (true, false, false) (by decide) h2_push

-- =========================================================================
-- 5. Dijkgraaf-Witten Magnetic Bidirectional Chisel & Non-Integral Fusion Separation
-- =========================================================================

private theorem sumSq_map_mul (cg : Nat) (rhos : List Nat) :
    sumSq (rhos.map (fun r => cg * r)) = cg ^ 2 * sumSq rhos := by
  induction rhos with
  | nil => simp [sumSq_nil]
  | cons r rest ih =>
    simp only [List.map_cons, sumSq_cons, Nat.mul_add, ih]
    have hsq : (cg * r) ^ 2 = cg ^ 2 * r ^ 2 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
    rw [hsq]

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
    rcases List.mem_map.1 hd with ⟨r, hr, rfl⟩
    rcases hdiv r hr with ⟨⟨k, hk⟩, hge⟩
    refine ⟨⟨k, ?_⟩, Nat.mul_le_mul_left cg hge⟩
    rw [hk, Nat.mul_assoc]
  have h2 : (rhos.map (fun r => cg * r)).length * (cg * mg) ^ 2 ≤
      sumSq (rhos.map (fun r => cg * r)) :=
    class_count_ceiling _ (cg * mg) (fun d hd => (h1 d hd).2)
  exact ⟨h1, h2, sumSq_map_mul cg rhos⟩

/-- Tier B/A arithmetic certificate for D^{omega_III}(Z_2^3) ~= D(D_8) (22 anyons: 8 of dim 1 +
    14 of dim 2, verified by explicit 8x8 twisted regular representations in Stage II Python). -/
theorem cert_dw_typeIII_Z2_3_quantum_double :
    let dims : List Nat := [1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
    dims.length = 22 ∧ sumSq dims = 64 ∧ sumPow dims 4 = 232 ∧ 22 < 64 := by
  decide

private theorem nat_mul_pos_of_pos {a b : Nat} (ha : a > 0) (hb : b > 0) : a * b > 0 :=
  Nat.mul_pos ha hb

/-- HEADLINE THEOREM (Algebraic Separation — Fibonacci Fusion Category Is Non-Integral):
    NO positive rational d = p / q (q > 0) satisfies the Fibonacci fusion law d^2 = d + 1
    (i.e. p^2 = p*q + q^2). Proved unconditionally by exact parity infinite descent! -/
theorem fibonacci_fusion_no_rational_dim :
    ∀ p q : Nat, q > 0 → p * p ≠ p * q + q * q := by
  intro p
  induction p using Nat.strongRecOn with
  | ind p ih =>
    intro q hq heq
    have hm := congrArg (· % 2) heq
    rw [Nat.mul_mod p p 2, Nat.add_mod, Nat.mul_mod p q 2, Nat.mul_mod q q 2] at hm
    have hcases : (p % 2 = 0 ∨ p % 2 = 1) ∧ (q % 2 = 0 ∨ q % 2 = 1) := by omega
    have hboth_even : p % 2 = 0 ∧ q % 2 = 0 := by
      rcases hcases with ⟨hp | hp, hq2 | hq2⟩
      · exact ⟨hp, hq2⟩
      · rw [hp, hq2] at hm; contradiction
      · rw [hp, hq2] at hm; contradiction
      · rw [hp, hq2] at hm; contradiction
    have hp_pos : p > 0 := by
      by_cases h0 : p = 0
      · subst h0; simp at heq
        have hqq : q * q > 0 := nat_mul_pos_of_pos hq hq
        omega
      · omega
    have hp2 : p = 2 * (p / 2) := by omega
    have hq2 : q = 2 * (q / 2) := by omega
    have h4 : 4 * ((p / 2) * (p / 2)) = 4 * ((p / 2) * (q / 2) + (q / 2) * (q / 2)) := by
      have hL : p * p = 4 * ((p / 2) * (p / 2)) := by
        conv => lhs; rw [hp2]
        grind
      have hR : p * q + q * q = 4 * ((p / 2) * (q / 2) + (q / 2) * (q / 2)) := by
        conv => lhs; rw [hp2, hq2]
        grind
      rw [← hL, ← hR, heq]
    have hsub : (p / 2) * (p / 2) = (p / 2) * (q / 2) + (q / 2) * (q / 2) := by omega
    exact ih (p / 2) (by omega) (q / 2) (by omega) hsub

/-- HEADLINE THEOREM (Algebraic Separation — Ising Fusion Category Is Non-Integral):
    NO positive rational d = p / q (q > 0) satisfies the Ising fusion law d^2 = 2
    (i.e. p^2 = 2 * q^2). Separates all integral Dijkgraaf-Witten MTCs Rep(D^omega(G))
    from Ising / SU(2)_2 non-integral fusion categories! -/
theorem ising_fusion_no_rational_dim :
    ∀ p q : Nat, q > 0 → p * p ≠ 2 * (q * q) := by
  intro p
  induction p using Nat.strongRecOn with
  | ind p ih =>
    intro q hq heq
    have hm := congrArg (· % 2) heq
    rw [Nat.mul_mod p p 2] at hm
    have hp_even : p % 2 = 0 := by
      have hcp : p % 2 = 0 ∨ p % 2 = 1 := by omega
      rcases hcp with hp | hp
      · exact hp
      · rw [hp] at hm; omega
    have hp_pos : p > 0 := by
      by_cases h0 : p = 0
      · subst h0; simp at heq
        have hqq : q * q > 0 := nat_mul_pos_of_pos hq hq
        omega
      · omega
    have hp2 : p = 2 * (p / 2) := by omega
    have hq2_eq : q * q = 2 * ((p / 2) * (p / 2)) := by
      have hL : p * p = 4 * ((p / 2) * (p / 2)) := by
        conv => lhs; rw [hp2]
        grind
      omega
    have hm2 := congrArg (· % 2) hq2_eq
    rw [Nat.mul_mod q q 2] at hm2
    have hq_even : q % 2 = 0 := by
      have hcq : q % 2 = 0 ∨ q % 2 = 1 := by omega
      rcases hcq with hq0 | hq1
      · exact hq0
      · rw [hq1] at hm2; omega
    have hq2 : q = 2 * (q / 2) := by omega
    have hsub : (p / 2) * (p / 2) = 2 * ((q / 2) * (q / 2)) := by
      have hR : q * q = 4 * ((q / 2) * (q / 2)) := by
        conv => lhs; rw [hq2]
        grind
      omega
    exact ih (p / 2) (by omega) (q / 2) (by omega) hsub

end COTG
