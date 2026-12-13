/-!
# Module 1: Group Cohomology Obstructions, Gauge-Invariant Commutator Flux,
# Schur-Cover Central Extensions, and Projective Degree Divisibility

Zero-import Lean 4.36.0 formalization (no Mathlib, no Std, no sorry, no custom axioms).
Establishes the local obstruction jaw of Bidirectional Forcing for finite groups and
finite simple groups:
  1. Exact 2-cocycle cohomology H^2(G, A) via coboundaries and cohomologous equivalence.
  2. Gauge-invariance of commuting-pair topological flux omega_alpha(g, h) = alpha(g,h)/alpha(h,g).
  3. Local flux obstruction theorem: any non-trivial commuting flux forces [alpha] != 1.
  4. Schur-cover / central-extension realization: section cocycle satisfies the 2-cocycle
     identity, gauge changes match section shifts (`extensionCocycle_section_shift`), and
     commuting flux equals the exact lifted commutator `[s(g), s(h)]` in the Schur cover.
  5. Coefficient-group pushforward: any injective homomorphism phi : A -> B (e.g.,
     mu_2 -> C^*) preserves non-trivial commuting flux, ruling out 1D B-valued reps even
     for non-perfect groups like V_4.
  6. Determinant coboundary theorem: given an abstract `ProjectiveDetWitness` (modeling
     det : GL_d(F) -> F^* with A = F^*, or A = mu_m when G is perfect so
     H^2(G, mu_m) -> H^2(G, C^*) is injective), alpha^d is a coboundary, forcing
     ord([alpha]) | d and forbidding d = 1 whenever [alpha] != 1.
  7. Simple-group faithfulness forcing: over a non-trivial simple group G, any non-trivial
     2-cocycle forces any normal subgroup on which alpha restricts to a coboundary to be {1}.
-/

namespace COTG

/-- A group structure on a carrier type `G`. -/
structure GroupStruct (G : Type) where
  mul : G → G → G
  one : G
  inv : G → G
  mul_assoc : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : G, mul one a = a
  mul_one : ∀ a : G, mul a one = a
  mul_left_inv : ∀ a : G, mul (inv a) a = one
  mul_right_inv : ∀ a : G, mul a (inv a) = one

/-- An abelian (commutative) group structure on a coefficient type `A` (e.g. C^* or mu_m). -/
structure AbelianGroup (A : Type) extends GroupStruct A where
  mul_comm : ∀ a b : A, mul a b = mul b a

section BasicGroupLemmas

variable {G : Type} (gG : GroupStruct G)

theorem mul_left_cancel {a b c : G} (h : gG.mul a b = gG.mul a c) : b = c := by
  have h1 := congrArg (gG.mul (gG.inv a)) h
  rw [← gG.mul_assoc, ← gG.mul_assoc, gG.mul_left_inv, gG.one_mul, gG.one_mul] at h1
  exact h1

theorem mul_right_cancel {a b c : G} (h : gG.mul a c = gG.mul b c) : a = b := by
  have h1 := congrArg (fun x => gG.mul x (gG.inv c)) h
  rw [gG.mul_assoc, gG.mul_assoc, gG.mul_right_inv, gG.mul_one, gG.mul_one] at h1
  exact h1

theorem inv_one : gG.inv gG.one = gG.one := by
  apply mul_left_cancel gG (a := gG.one)
  rw [gG.mul_right_inv, gG.mul_one]

theorem inv_inv (a : G) : gG.inv (gG.inv a) = a := by
  apply mul_left_cancel gG (a := gG.inv a)
  rw [gG.mul_right_inv, gG.mul_left_inv]

theorem inv_mul_rev (a b : G) : gG.inv (gG.mul a b) = gG.mul (gG.inv b) (gG.inv a) := by
  apply mul_left_cancel gG (a := gG.mul a b)
  rw [gG.mul_right_inv, gG.mul_assoc, ← gG.mul_assoc b (gG.inv b), gG.mul_right_inv,
      gG.one_mul, gG.mul_right_inv]

theorem eq_mul_inv_iff {a b c : G} : a = gG.mul b (gG.inv c) ↔ gG.mul a c = b := by
  constructor
  · intro h
    rw [h, gG.mul_assoc, gG.mul_left_inv, gG.mul_one]
  · intro h
    rw [← h, gG.mul_assoc, gG.mul_right_inv, gG.mul_one]

theorem inv_eq_of_mul_eq_one {a b : G} (h : gG.mul a b = gG.one) : gG.inv a = b := by
  apply mul_left_cancel gG (a := a)
  rw [gG.mul_right_inv, h]

/-- Power a^n in an arbitrary group (using Nat exponent). -/
def gpow (a : G) : Nat → G
  | 0 => gG.one
  | n + 1 => gG.mul a (gpow a n)

theorem gpow_zero (a : G) : gpow gG a 0 = gG.one := rfl

theorem gpow_one (a : G) : gpow gG a 1 = a := gG.mul_one a

theorem gpow_add (a : G) (m n : Nat) :
    gpow gG a (m + n) = gG.mul (gpow gG a m) (gpow gG a n) := by
  induction m with
  | zero => simp [gpow, gG.one_mul]
  | succ k ih =>
    rw [Nat.succ_add, gpow, gpow, ih, gG.mul_assoc]

theorem gpow_mul (a : G) (m n : Nat) :
    gpow gG a (m * n) = gpow gG (gpow gG a m) n := by
  induction n with
  | zero => simp [gpow]
  | succ k ih =>
    rw [Nat.mul_succ, gpow_add, gpow, ← ih]
    have hcomm : ∀ r s : Nat, gG.mul (gpow gG a r) (gpow gG a s) = gG.mul (gpow gG a s) (gpow gG a r) := by
      intro r s
      rw [← gpow_add, ← gpow_add, Nat.add_comm]
    exact hcomm (m * k) m

end BasicGroupLemmas

section AbelianGroupLemmas

variable {A : Type} (gA : AbelianGroup A)

theorem ab_inv_mul (a b : A) :
    gA.inv (gA.mul a b) = gA.mul (gA.inv a) (gA.inv b) := by
  rw [inv_mul_rev gA.toGroupStruct, gA.mul_comm]

theorem ab_gpow_mul (a b : A) (n : Nat) :
    gpow gA.toGroupStruct (gA.mul a b) n =
      gA.mul (gpow gA.toGroupStruct a n) (gpow gA.toGroupStruct b n) := by
  induction n with
  | zero => simp [gpow, gA.one_mul]
  | succ k ih =>
    simp only [gpow, ih]
    rw [gA.mul_assoc, ← gA.mul_assoc b, gA.mul_comm b (gpow gA.toGroupStruct a k),
        gA.mul_assoc, ← gA.mul_assoc]

theorem ab_gpow_inv (a : A) (n : Nat) :
    gpow gA.toGroupStruct (gA.inv a) n = gA.inv (gpow gA.toGroupStruct a n) := by
  induction n with
  | zero => simp [gpow, inv_one gA.toGroupStruct]
  | succ k ih =>
    simp only [gpow, ih]
    rw [ab_inv_mul gA]

theorem ab_gpow_one_base (n : Nat) :
    gpow gA.toGroupStruct gA.one n = gA.one := by
  induction n with
  | zero => rfl
  | succ k ih => simp [gpow, ih, gA.one_mul]

/-- Cancellation helper in an abelian group: (x * y) * (x * z)⁻¹ = y * z⁻¹. -/
theorem ab_cancel_common_left (x y z : A) :
    gA.mul (gA.mul x y) (gA.inv (gA.mul x z)) = gA.mul y (gA.inv z) := by
  rw [ab_inv_mul gA]
  rw [gA.mul_assoc x y, gA.mul_comm y (gA.mul (gA.inv x) (gA.inv z)),
      ← gA.mul_assoc x, ← gA.mul_assoc x (gA.inv x), gA.mul_right_inv,
      gA.one_mul, gA.mul_comm]

end AbelianGroupLemmas

-- =========================================================================
-- 1. Normalized 2-Cocycles, Coboundaries, and Cohomology H^2(G, A)
-- =========================================================================

/-- A normalized 2-cocycle alpha : G x G -> A with trivial G-action on A. -/
structure TwoCocycle {G A : Type} (gG : GroupStruct G) (gA : AbelianGroup A) where
  val : G → G → A
  cocycle_law : ∀ g h k : G,
    gA.mul (val g h) (val (gG.mul g h) k) =
    gA.mul (val g (gG.mul h k)) (val h k)
  norm_left : ∀ g : G, val gG.one g = gA.one
  norm_right : ∀ g : G, val g gG.one = gA.one

section Cohomology

variable {G A : Type} {gG : GroupStruct G} {gA : AbelianGroup A}

/-- The trivial 2-cocycle constantly equal to 1. -/
def trivialCocycle (gG : GroupStruct G) (gA : AbelianGroup A) : TwoCocycle gG gA where
  val := fun _ _ => gA.one
  cocycle_law := fun _ _ _ => rfl
  norm_left := fun _ => rfl
  norm_right := fun _ => rfl

/-- Pointwise coboundary delta(lambda)(g, h) = lambda(g) * lambda(h) * lambda(g*h)^{-1}. -/
def coboundaryFn (gG : GroupStruct G) (gA : AbelianGroup A) (lam : G → A) (g h : G) : A :=
  gA.mul (gA.mul (lam g) (lam h)) (gA.inv (lam (gG.mul g h)))

/-- Every normalized 1-cochain lambda (with lambda(1) = 1) induces a valid 2-cocycle. -/
def coboundaryCocycle (lam : G → A) (h1 : lam gG.one = gA.one) : TwoCocycle gG gA where
  val := coboundaryFn gG gA lam
  cocycle_law := by
    intro g h k
    simp only [coboundaryFn]
    -- LHS: (lam g * lam h * (lam(gh))⁻¹) * (lam(gh) * lam k * (lam((gh)k))⁻¹)
    -- Simplify LHS to lam g * lam h * lam k * (lam((gh)k))⁻¹
    have hL : gA.mul
        (gA.mul (gA.mul (lam g) (lam h)) (gA.inv (lam (gG.mul g h))))
        (gA.mul (gA.mul (lam (gG.mul g h)) (lam k)) (gA.inv (lam (gG.mul (gG.mul g h) k)))) =
        gA.mul (gA.mul (gA.mul (lam g) (lam h)) (lam k)) (gA.inv (lam (gG.mul (gG.mul g h) k))) := by
      rw [gA.mul_assoc (gA.mul (lam g) (lam h)) (gA.inv (lam (gG.mul g h))),
          ← gA.mul_assoc (gA.inv (lam (gG.mul g h))) (gA.mul (lam (gG.mul g h)) (lam k)),
          ← gA.mul_assoc (gA.inv (lam (gG.mul g h))) (lam (gG.mul g h)) (lam k),
          gA.mul_left_inv, gA.one_mul, ← gA.mul_assoc (gA.mul (lam g) (lam h)) (lam k)]
    have hR : gA.mul
        (gA.mul (gA.mul (lam g) (lam (gG.mul h k))) (gA.inv (lam (gG.mul g (gG.mul h k)))))
        (gA.mul (gA.mul (lam h) (lam k)) (gA.inv (lam (gG.mul h k)))) =
        gA.mul (gA.mul (gA.mul (lam g) (lam h)) (lam k)) (gA.inv (lam (gG.mul g (gG.mul h k)))) := by
      -- Rearrange to cancel lam(hk) with (lam(hk))⁻¹
      rw [gA.mul_comm (gA.mul (lam h) (lam k)) (gA.inv (lam (gG.mul h k)))]
      rw [gA.mul_assoc (gA.mul (lam g) (lam (gG.mul h k))) (gA.inv (lam (gG.mul g (gG.mul h k))))]
      rw [gA.mul_comm (gA.inv (lam (gG.mul g (gG.mul h k)))) (gA.mul (gA.inv (lam (gG.mul h k))) (gA.mul (lam h) (lam k)))]
      rw [← gA.mul_assoc (gA.mul (lam g) (lam (gG.mul h k)))]
      rw [← gA.mul_assoc (gA.mul (lam g) (lam (gG.mul h k))) (gA.inv (lam (gG.mul h k)))]
      rw [gA.mul_assoc (lam g) (lam (gG.mul h k)) (gA.inv (lam (gG.mul h k)))]
      rw [gA.mul_right_inv, gA.mul_one, gA.mul_assoc (lam g) (lam h) (lam k)]
    rw [hL, hR, gG.mul_assoc]
  norm_left := by
    intro g
    simp only [coboundaryFn, h1, gA.one_mul, gG.one_mul, gA.mul_right_inv]
  norm_right := by
    intro g
    simp only [coboundaryFn, h1, gA.mul_one, gG.mul_one, gA.mul_right_inv]

/-- Pointwise product of two 2-cocycles. -/
def cocycleMul (alpha beta : TwoCocycle gG gA) : TwoCocycle gG gA where
  val := fun g h => gA.mul (alpha.val g h) (beta.val g h)
  cocycle_law := by
    intro g h k
    have ha := alpha.cocycle_law g h k
    have hb := beta.cocycle_law g h k
    calc
      gA.mul (gA.mul (alpha.val g h) (beta.val g h))
             (gA.mul (alpha.val (gG.mul g h) k) (beta.val (gG.mul g h) k))
          = gA.mul (gA.mul (alpha.val g h) (alpha.val (gG.mul g h) k))
                   (gA.mul (beta.val g h) (beta.val (gG.mul g h) k)) := by
            rw [gA.mul_assoc, ← gA.mul_assoc (beta.val g h),
                gA.mul_comm (beta.val g h) (alpha.val (gG.mul g h) k),
                gA.mul_assoc (alpha.val (gG.mul g h) k), ← gA.mul_assoc]
      _ = gA.mul (gA.mul (alpha.val g (gG.mul h k)) (alpha.val h k))
                 (gA.mul (beta.val g (gG.mul h k)) (beta.val h k)) := by rw [ha, hb]
      _ = gA.mul (gA.mul (alpha.val g (gG.mul h k)) (beta.val g (gG.mul h k)))
                 (gA.mul (alpha.val h k) (beta.val h k)) := by
            rw [gA.mul_assoc, ← gA.mul_assoc (alpha.val h k),
                gA.mul_comm (alpha.val h k) (beta.val g (gG.mul h k)),
                gA.mul_assoc (beta.val g (gG.mul h k)), ← gA.mul_assoc]
  norm_left := fun g => by rw [alpha.norm_left, beta.norm_left, gA.one_mul]
  norm_right := fun g => by rw [alpha.norm_right, beta.norm_right, gA.one_mul]

/-- Pointwise n-th power of a 2-cocycle alpha^n. -/
def cocyclePow (alpha : TwoCocycle gG gA) (n : Nat) : TwoCocycle gG gA where
  val := fun g h => gpow gA.toGroupStruct (alpha.val g h) n
  cocycle_law := by
    intro g h k
    rw [← ab_gpow_mul gA, ← ab_gpow_mul gA, alpha.cocycle_law]
  norm_left := fun g => by rw [alpha.norm_left, ab_gpow_one_base gA]
  norm_right := fun g => by rw [alpha.norm_right, ab_gpow_one_base gA]

/-- Two 2-cocycles are cohomologous if they differ by a normalized coboundary. -/
def Cohomologous (alpha beta : TwoCocycle gG gA) : Prop :=
  ∃ lam : G → A, lam gG.one = gA.one ∧
    ∀ g h : G, beta.val g h = gA.mul (alpha.val g h) (coboundaryFn gG gA lam g h)

/-- A 2-cocycle is a coboundary (trivial in H^2(G, A)) if it is cohomologous to 1. -/
def IsCoboundary (alpha : TwoCocycle gG gA) : Prop :=
  ∃ lam : G → A, lam gG.one = gA.one ∧
    ∀ g h : G, alpha.val g h = coboundaryFn gG gA lam g h

theorem cohomologous_refl (alpha : TwoCocycle gG gA) : Cohomologous alpha alpha := by
  refine ⟨fun _ => gA.one, rfl, fun g h => ?_⟩
  simp only [coboundaryFn, gA.one_mul, inv_one gA.toGroupStruct, gA.mul_one]

theorem cohomologous_symm {alpha beta : TwoCocycle gG gA}
    (h : Cohomologous alpha beta) : Cohomologous beta alpha := by
  rcases h with ⟨lam, h1, hval⟩
  refine ⟨fun x => gA.inv (lam x), by dsimp only; rw [h1, inv_one gA.toGroupStruct], fun g h' => ?_⟩
  rw [hval g h']
  simp only [coboundaryFn]
  rw [inv_inv gA.toGroupStruct]
  have hcancel :
      gA.mul
        (gA.mul (gA.mul (lam g) (lam h')) (gA.inv (lam (gG.mul g h'))))
        (gA.mul (gA.mul (gA.inv (lam g)) (gA.inv (lam h'))) (lam (gG.mul g h'))) = gA.one := by
    rw [gA.mul_assoc (gA.mul (lam g) (lam h')) (gA.inv (lam (gG.mul g h'))),
        gA.mul_comm (gA.mul (gA.inv (lam g)) (gA.inv (lam h'))) (lam (gG.mul g h')),
        ← gA.mul_assoc (gA.inv (lam (gG.mul g h'))) (lam (gG.mul g h')),
        gA.mul_left_inv, gA.one_mul,
        ← ab_inv_mul gA, gA.mul_right_inv]
  rw [gA.mul_assoc, hcancel, gA.mul_one]

theorem cohomologous_trans {alpha beta gamma : TwoCocycle gG gA}
    (h1 : Cohomologous alpha beta) (h2 : Cohomologous beta gamma) :
    Cohomologous alpha gamma := by
  rcases h1 with ⟨l1, hl1, hv1⟩
  rcases h2 with ⟨l2, hl2, hv2⟩
  refine ⟨fun x => gA.mul (l1 x) (l2 x), by dsimp only; rw [hl1, hl2, gA.one_mul], fun g h => ?_⟩
  rw [hv2 g h, hv1 g h, gA.mul_assoc]
  congr 1
  simp only [coboundaryFn]
  rw [ab_inv_mul gA]
  -- ((l1 g * l1 h) * (l1 gh)⁻¹) * ((l2 g * l2 h) * (l2 gh)⁻¹)
  -- = ((l1 g * l2 g) * (l1 h * l2 h)) * ((l1 gh)⁻¹ * (l2 gh)⁻¹)
  have hre : gA.mul (gA.mul (l1 g) (l1 h)) (gA.mul (l2 g) (l2 h)) =
      gA.mul (gA.mul (l1 g) (l2 g)) (gA.mul (l1 h) (l2 h)) := by
    rw [gA.mul_assoc (l1 g), ← gA.mul_assoc (l1 h), gA.mul_comm (l1 h) (l2 g),
        gA.mul_assoc (l2 g), ← gA.mul_assoc]
  calc
    gA.mul (gA.mul (gA.mul (l1 g) (l1 h)) (gA.inv (l1 (gG.mul g h))))
           (gA.mul (gA.mul (l2 g) (l2 h)) (gA.inv (l2 (gG.mul g h))))
        = gA.mul (gA.mul (gA.mul (l1 g) (l1 h)) (gA.mul (l2 g) (l2 h)))
                 (gA.mul (gA.inv (l1 (gG.mul g h))) (gA.inv (l2 (gG.mul g h)))) := by
          rw [gA.mul_assoc, ← gA.mul_assoc (gA.inv (l1 (gG.mul g h))),
              gA.mul_comm (gA.inv (l1 (gG.mul g h))) (gA.mul (l2 g) (l2 h)),
              gA.mul_assoc (gA.mul (l2 g) (l2 h)), ← gA.mul_assoc]
    _ = gA.mul (gA.mul (gA.mul (l1 g) (l2 g)) (gA.mul (l1 h) (l2 h)))
               (gA.mul (gA.inv (l1 (gG.mul g h))) (gA.inv (l2 (gG.mul g h)))) := by
          rw [hre]

-- =========================================================================
-- 2. Gauge-Invariant Commuting-Pair Topological Flux (Holonomy Obstruction)
-- =========================================================================

/-- Antisymmetric commuting-pair flux omega_alpha(g, h) = alpha(g, h) * alpha(h, g)^{-1}. -/
def commFlux (alpha : TwoCocycle gG gA) (g h : G) : A :=
  gA.mul (alpha.val g h) (gA.inv (alpha.val h g))

theorem commFlux_self_one (alpha : TwoCocycle gG gA) (g : G) :
    commFlux alpha g g = gA.one := by
  simp only [commFlux, gA.mul_right_inv]

theorem commFlux_antisymmetric (alpha : TwoCocycle gG gA) (g h : G) :
    commFlux alpha h g = gA.inv (commFlux alpha g h) := by
  simp only [commFlux]
  rw [ab_inv_mul gA, inv_inv gA.toGroupStruct, gA.mul_comm]

/-- A coboundary is symmetric on every commuting pair g*h = h*g. -/
theorem coboundaryFn_comm_symm (lam : G → A) {g h : G} (hcomm : gG.mul g h = gG.mul h g) :
    coboundaryFn gG gA lam g h = coboundaryFn gG gA lam h g := by
  simp only [coboundaryFn, hcomm, gA.mul_comm (lam g) (lam h)]

/-- HEADLINE THEOREM 1: Gauge Invariance of Commuting-Pair Topological Flux.
    Cohomologous 2-cocycles yield identical flux on all commuting pairs (g, h). -/
theorem commFlux_gauge_invariant {alpha beta : TwoCocycle gG gA}
    (hcoh : Cohomologous alpha beta) {g h : G} (hcomm : gG.mul g h = gG.mul h g) :
    commFlux beta g h = commFlux alpha g h := by
  rcases hcoh with ⟨lam, _, hval⟩
  simp only [commFlux]
  rw [hval g h, hval h g, coboundaryFn_comm_symm lam hcomm]
  rw [gA.mul_comm (alpha.val g h), gA.mul_comm (alpha.val h g)]
  exact ab_cancel_common_left gA (coboundaryFn gG gA lam h g) (alpha.val g h) (alpha.val h g)

/-- HEADLINE THEOREM 2: Every coboundary has trivial flux on all commuting pairs. -/
theorem commFlux_trivial_of_coboundary {alpha : TwoCocycle gG gA}
    (hcob : IsCoboundary alpha) {g h : G} (hcomm : gG.mul g h = gG.mul h g) :
    commFlux alpha g h = gA.one := by
  rcases hcob with ⟨lam, _, hval⟩
  simp only [commFlux]
  rw [hval g h, hval h g, coboundaryFn_comm_symm lam hcomm, gA.mul_right_inv]

/-- HEADLINE THEOREM 3: Local Obstruction Witness Theorem.
    Any single commuting pair (g, h) with non-trivial flux omega_alpha(g, h) != 1
    proves alpha is NOT a coboundary (i.e., [alpha] != 1 in H^2(G, A)). -/
theorem nontrivial_flux_forces_noncoboundary {alpha : TwoCocycle gG gA}
    {g h : G} (hcomm : gG.mul g h = gG.mul h g)
    (hflux : commFlux alpha g h ≠ gA.one) :
    ¬ IsCoboundary alpha := by
  intro hcob
  exact hflux (commFlux_trivial_of_coboundary hcob hcomm)

/-- An injective homomorphism between abelian coefficient groups (e.g. mu_m -> C^*). -/
structure InjectiveAbelianHom {A B : Type} (gA : AbelianGroup A) (gB : AbelianGroup B) where
  fn : A → B
  map_mul : ∀ x y : A, fn (gA.mul x y) = gB.mul (fn x) (fn y)
  map_one : fn gA.one = gB.one
  inj : ∀ x y : A, fn x = fn y → x = y

theorem InjectiveAbelianHom.map_inv {A B : Type} {gA : AbelianGroup A} {gB : AbelianGroup B}
    (φ : InjectiveAbelianHom gA gB) (x : A) :
    φ.fn (gA.inv x) = gB.inv (φ.fn x) := by
  exact (inv_eq_of_mul_eq_one gB.toGroupStruct
    (by rw [← φ.map_mul, gA.mul_right_inv, φ.map_one])).symm

/-- Pushforward of a 2-cocycle along an abelian homomorphism phi : A -> B. -/
def cocycleMap {G A B : Type} {gG : GroupStruct G} {gA : AbelianGroup A} {gB : AbelianGroup B}
    (φ : InjectiveAbelianHom gA gB) (alpha : TwoCocycle gG gA) : TwoCocycle gG gB where
  val := fun g h => φ.fn (alpha.val g h)
  cocycle_law := fun g h k => by
    rw [← φ.map_mul, ← φ.map_mul, alpha.cocycle_law]
  norm_left := fun g => by rw [alpha.norm_left, φ.map_one]
  norm_right := fun g => by rw [alpha.norm_right, φ.map_one]

/-- Pushforward preserves commuting-pair flux, so non-trivial flux in A forces
    non-coboundary in H^2(G, B) for EVERY over-group B (e.g. mu_2 -> C^*). -/
theorem commFlux_pushforward_noncoboundary {G A B : Type}
    {gG : GroupStruct G} {gA : AbelianGroup A} {gB : AbelianGroup B}
    (φ : InjectiveAbelianHom gA gB)
    {alpha : TwoCocycle gG gA} {g h : G}
    (hcomm : gG.mul g h = gG.mul h g)
    (hflux : commFlux alpha g h ≠ gA.one) :
    ¬ IsCoboundary (cocycleMap φ alpha) := by
  apply nontrivial_flux_forces_noncoboundary hcomm
  intro heq
  apply hflux
  apply φ.inj
  rw [φ.map_one]
  simp only [commFlux, cocycleMap] at heq ⊢
  rw [φ.map_mul, φ.map_inv]
  exact heq

-- =========================================================================
-- 3. Determinant Coboundary & Projective Dimension Divisibility Floor
-- =========================================================================

/-- Abstract determinant witness of a d-dimensional alpha-projective representation:
    taking det of rho(g) rho(h) = alpha(g,h) rho(gh) gives
    det(rho(g)) det(rho(h)) = alpha(g,h)^d det(rho(gh)) with det(rho(1)) = 1. -/
structure ProjectiveDetWitness {G A : Type} {gG : GroupStruct G} {gA : AbelianGroup A}
    (alpha : TwoCocycle gG gA) (d : Nat) where
  detMap : G → A
  det_one : detMap gG.one = gA.one
  det_law : ∀ g h : G,
    gA.mul (detMap g) (detMap h) =
    gA.mul (gpow gA.toGroupStruct (alpha.val g h) d) (detMap (gG.mul g h))

/-- HEADLINE THEOREM 4 (Determinant Coboundary Theorem):
    If G admits a d-dimensional alpha-projective representation, then alpha^d
    is a coboundary in H^2(G, A). -/
theorem projective_det_forces_pow_coboundary {alpha : TwoCocycle gG gA} {d : Nat}
    (w : ProjectiveDetWitness alpha d) :
    IsCoboundary (cocyclePow alpha d) := by
  refine ⟨w.detMap, w.det_one, fun g h => ?_⟩
  simp only [cocyclePow, coboundaryFn]
  apply (eq_mul_inv_iff gA.toGroupStruct).2
  exact (w.det_law g h).symm

/-- Exact cohomology order specification: m >= 1 is the order of [alpha] in H^2(G, A)
    iff alpha^k is a coboundary precisely when m divides k. -/
def HasCohomologyOrder (alpha : TwoCocycle gG gA) (m : Nat) : Prop :=
  m ≥ 1 ∧ ∀ k : Nat, IsCoboundary (cocyclePow alpha k) ↔ m ∣ k

/-- HEADLINE THEOREM 5 (Cohomological Obstruction Divisibility Floor):
    If [alpha] has cohomology order m in H^2(G, A), then m divides the dimension d
    of EVERY alpha-projective representation of G; in particular d >= 1 => d >= m. -/
theorem cocycle_order_divides_dim {alpha : TwoCocycle gG gA} {m d : Nat}
    (hord : HasCohomologyOrder alpha m)
    (w : ProjectiveDetWitness alpha d) :
    m ∣ d :=
  (hord.2 d).1 (projective_det_forces_pow_coboundary w)

theorem cocycle_order_lower_bounds_dim {alpha : TwoCocycle gG gA} {m d : Nat}
    (hord : HasCohomologyOrder alpha m)
    (hd : d ≥ 1)
    (w : ProjectiveDetWitness alpha d) :
    d ≥ m := by
  have hdiv : m ∣ d := cocycle_order_divides_dim hord w
  exact Nat.le_of_dvd (Nat.lt_of_lt_of_le Nat.zero_lt_one hd) hdiv

/-- HEADLINE THEOREM 6 (Classical 1D Collapse Forbidden):
    Whenever [alpha] is non-trivial (not a coboundary), NO 1-dimensional
    alpha-projective representation can exist (every positive dimension has d >= 2). -/
theorem nontrivial_cocycle_forbids_dim_one {alpha : TwoCocycle gG gA}
    (hnontriv : ¬ IsCoboundary alpha)
    (w : ProjectiveDetWitness alpha 1) : False := by
  have hcob1 : IsCoboundary (cocyclePow alpha 1) := projective_det_forces_pow_coboundary w
  rcases hcob1 with ⟨lam, h1, hval⟩
  apply hnontriv
  refine ⟨lam, h1, fun g h => ?_⟩
  have hv := hval g h
  simp only [cocyclePow, gpow_one gA.toGroupStruct] at hv
  exact hv

-- =========================================================================
-- 4. Central Extension / Schur Cover Realization & Exact Lifted Commutator
-- =========================================================================

/-- A central extension 1 -> Z -> E -pi-> G -> 1 with a normalized section s : G -> E. -/
structure CentralExtension (G E Z : Type)
    (gG : GroupStruct G) (gE : GroupStruct E) (gZ : AbelianGroup Z) where
  ι : Z → E
  π : E → G
  sec : G → E
  ι_inj : ∀ z1 z2 : Z, ι z1 = ι z2 → z1 = z2
  ι_mul : ∀ z1 z2 : Z, ι (gZ.mul z1 z2) = gE.mul (ι z1) (ι z2)
  ι_one : ι gZ.one = gE.one
  ι_central : ∀ (z : Z) (e : E), gE.mul (ι z) e = gE.mul e (ι z)
  π_mul : ∀ e1 e2 : E, π (gE.mul e1 e2) = gG.mul (π e1) (π e2)
  π_one : π gE.one = gG.one
  π_sec : ∀ g : G, π (sec g) = g
  sec_one : sec gG.one = gE.one
  exact_ker : ∀ e : E, π e = gG.one → ∃ z : Z, ι z = e
  -- Explicit retraction onto the central fiber for elements in ker(π)
  cocycleVal : G → G → Z
  cocycle_spec : ∀ g h : G,
    gE.mul (sec g) (sec h) = gE.mul (ι (cocycleVal g h)) (sec (gG.mul g h))

/-- HEADLINE THEOREM 7 (Schur Cover Section Cocycle Theorem):
    The factor set alpha_s(g, h) = s(g) s(h) s(gh)^{-1} in Z of any central extension
    is automatically a normalized 2-cocycle in Z^2(G, Z). -/
def extensionCocycle {G E Z : Type}
    {gG : GroupStruct G} {gE : GroupStruct E} {gZ : AbelianGroup Z}
    (ext : CentralExtension G E Z gG gE gZ) : TwoCocycle gG gZ where
  val := ext.cocycleVal
  cocycle_law := by
    intro g h k
    apply ext.ι_inj
    rw [ext.ι_mul, ext.ι_mul]
    apply mul_right_cancel gE (c := ext.sec (gG.mul (gG.mul g h) k))
    have hL :
        gE.mul (gE.mul (ext.ι (ext.cocycleVal g h)) (ext.ι (ext.cocycleVal (gG.mul g h) k)))
               (ext.sec (gG.mul (gG.mul g h) k)) =
        gE.mul (gE.mul (ext.sec g) (ext.sec h)) (ext.sec k) := by
      rw [gE.mul_assoc, ← ext.cocycle_spec (gG.mul g h) k, ← gE.mul_assoc, ← ext.cocycle_spec g h]
    have hR :
        gE.mul (gE.mul (ext.ι (ext.cocycleVal g (gG.mul h k))) (ext.ι (ext.cocycleVal h k)))
               (ext.sec (gG.mul (gG.mul g h) k)) =
        gE.mul (ext.sec g) (gE.mul (ext.sec h) (ext.sec k)) := by
      rw [gG.mul_assoc, gE.mul_assoc, ext.ι_central (ext.cocycleVal h k),
          ← gE.mul_assoc, ← ext.cocycle_spec g (gG.mul h k),
          gE.mul_assoc, ← ext.ι_central (ext.cocycleVal h k), ← ext.cocycle_spec h k]
    rw [hL, hR, gE.mul_assoc]
  norm_left := by
    intro g
    apply ext.ι_inj
    rw [ext.ι_one]
    apply mul_right_cancel gE (c := ext.sec (gG.mul gG.one g))
    rw [← ext.cocycle_spec gG.one g, ext.sec_one, gE.one_mul, gE.one_mul, gG.one_mul]
  norm_right := by
    intro g
    apply ext.ι_inj
    rw [ext.ι_one]
    apply mul_right_cancel gE (c := ext.sec (gG.mul g gG.one))
    rw [← ext.cocycle_spec g gG.one, ext.sec_one, gE.mul_one, gE.one_mul, gG.mul_one]

/-- HEADLINE THEOREM 8 (Commuting Flux = Lifted Schur-Cover Commutator):
    For any commuting pair g*h = h*g in G, the topological flux omega_alpha(g, h)
    maps under ι : Z -> E to the exact group commutator [s(g), s(h)] in E. -/
theorem commFlux_eq_lifted_commutator {G E Z : Type}
    {gG : GroupStruct G} {gE : GroupStruct E} {gZ : AbelianGroup Z}
    (ext : CentralExtension G E Z gG gE gZ)
    {g h : G} (hcomm : gG.mul g h = gG.mul h g) :
    ext.ι (commFlux (extensionCocycle ext) g h) =
    gE.mul (gE.mul (ext.sec g) (ext.sec h))
           (gE.inv (gE.mul (ext.sec h) (ext.sec g))) := by
  have hι_inv : ∀ z : Z, ext.ι (gZ.inv z) = gE.inv (ext.ι z) := by
    intro z
    exact (inv_eq_of_mul_eq_one gE (by rw [← ext.ι_mul, gZ.mul_right_inv, ext.ι_one])).symm
  simp only [commFlux, extensionCocycle]
  rw [ext.ι_mul, hι_inv]
  apply (eq_mul_inv_iff gE).2
  -- Show (ι(a(g,h)) * ι(a(h,g))⁻¹) * (s(h) * s(g)) = s(g) * s(h)
  rw [ext.cocycle_spec h g, ext.cocycle_spec g h, hcomm]
  rw [gE.mul_assoc, ← gE.mul_assoc (gE.inv (ext.ι (ext.cocycleVal h g))) (ext.ι (ext.cocycleVal h g)),
      gE.mul_left_inv, gE.one_mul]

/-- HEADLINE THEOREM 8b (Section Shift = Gauge / Cohomology Equivalence):
    Shifting a normalized section s(g) to s'(g) = ι(lam g) * s(g) (with lam 1 = 1)
    produces a new section 2-cocycle alpha' that is COHOMOLOGOUS to alpha_s via lam. -/
theorem extensionCocycle_section_shift {G E Z : Type}
    {gG : GroupStruct G} {gE : GroupStruct E} {gZ : AbelianGroup Z}
    (ext1 ext2 : CentralExtension G E Z gG gE gZ)
    (lam : G → Z) (hlam1 : lam gG.one = gZ.one)
    (hshift : ∀ g : G, ext2.sec g = gE.mul (ext1.ι (lam g)) (ext1.sec g))
    (hι_eq : ∀ z : Z, ext2.ι z = ext1.ι z) :
    Cohomologous (extensionCocycle ext1) (extensionCocycle ext2) := by
  refine ⟨lam, hlam1, fun g h => ?_⟩
  apply ext1.ι_inj
  have hι_inv : ∀ z : Z, ext1.ι (gZ.inv z) = gE.inv (ext1.ι z) := fun z =>
    (inv_eq_of_mul_eq_one gE (by rw [← ext1.ι_mul, gZ.mul_right_inv, ext1.ι_one])).symm
  simp only [extensionCocycle]
  rw [← hι_eq]
  apply mul_right_cancel gE (c := ext2.sec (gG.mul g h))
  rw [← ext2.cocycle_spec g h, hshift g, hshift h, hshift (gG.mul g h)]
  -- LHS = (ι(lam g) * s1 g) * (ι(lam h) * s1 h)
  --     = ι(lam g) * ι(lam h) * ι(a1(g,h)) * s1(gh)
  have hL :
      gE.mul (gE.mul (ext1.ι (lam g)) (ext1.sec g)) (gE.mul (ext1.ι (lam h)) (ext1.sec h)) =
      gE.mul (gE.mul (ext1.ι (lam g)) (gE.mul (ext1.ι (lam h)) (ext1.ι (ext1.cocycleVal g h))))
             (ext1.sec (gG.mul g h)) := by
    rw [gE.mul_assoc (ext1.ι (lam g)),
        ← gE.mul_assoc (ext1.sec g) (ext1.ι (lam h)),
        ← ext1.ι_central (lam h) (ext1.sec g),
        gE.mul_assoc (ext1.ι (lam h)) (ext1.sec g) (ext1.sec h),
        ext1.cocycle_spec g h,
        ← gE.mul_assoc (ext1.ι (lam h)) (ext1.ι (ext1.cocycleVal g h)),
        ← gE.mul_assoc (ext1.ι (lam g))]
  -- RHS = ι(a1(g,h) * ((lam g * lam h) * (lam gh)⁻¹)) * (ι(lam gh) * s1(gh))
  have hR :
      gE.mul (ext1.ι (gZ.mul (ext1.cocycleVal g h) (coboundaryFn gG gZ lam g h)))
             (gE.mul (ext1.ι (lam (gG.mul g h))) (ext1.sec (gG.mul g h))) =
      gE.mul (gE.mul (ext1.ι (lam g)) (gE.mul (ext1.ι (lam h)) (ext1.ι (ext1.cocycleVal g h))))
             (ext1.sec (gG.mul g h)) := by
    simp only [coboundaryFn]
    rw [ext1.ι_mul, ext1.ι_mul, ext1.ι_mul, hι_inv]
    rw [← gE.mul_assoc (gE.mul (ext1.ι (ext1.cocycleVal g h))
            (gE.mul (gE.mul (ext1.ι (lam g)) (ext1.ι (lam h)))
                    (gE.inv (ext1.ι (lam (gG.mul g h))))))]
    congr 1
    rw [gE.mul_assoc (ext1.ι (ext1.cocycleVal g h)),
        gE.mul_assoc (gE.mul (ext1.ι (lam g)) (ext1.ι (lam h))),
        gE.mul_left_inv, gE.mul_one,
        ← ext1.ι_mul, ← ext1.ι_mul, ← ext1.ι_mul, ← ext1.ι_mul]
    congr 1
    rw [gZ.mul_comm (ext1.cocycleVal g h), gZ.mul_assoc]
  exact hL.trans hR.symm

-- =========================================================================
-- 5. Simple-Group Projective Faithfulness Forcing
-- =========================================================================

/-- A normal subgroup predicate N : G -> Prop. -/
structure NormalSubgroup {G : Type} (gG : GroupStruct G) where
  mem : G → Prop
  mem_one : mem gG.one
  mem_mul : ∀ a b, mem a → mem b → mem (gG.mul a b)
  mem_inv : ∀ a, mem a → mem (gG.inv a)
  mem_conj : ∀ x a, mem a → mem (gG.mul (gG.mul x a) (gG.inv x))

/-- Non-trivial simple group: |G| > 1 and G has no proper non-trivial normal subgroups. -/
def IsSimpleGroup {G : Type} (gG : GroupStruct G) : Prop :=
  (∃ x : G, x ≠ gG.one) ∧
  ∀ N : NormalSubgroup gG, (∀ x, N.mem x → x = gG.one) ∨ (∀ x, N.mem x)

/-- HEADLINE THEOREM 9 (Simple-Group Projective Faithfulness Forcing):
    If G is simple and alpha is a non-trivial 2-cocycle (not a coboundary), then
    any normal subgroup K on which alpha restricts to a normalized coboundary
    (in particular, the projective kernel of any alpha-projective representation)
    MUST be trivial (K = {1}). -/
theorem simple_group_projective_kernel_trivial {G A : Type}
    {gG : GroupStruct G} {gA : AbelianGroup A}
    (hsimple : IsSimpleGroup gG)
    {alpha : TwoCocycle gG gA}
    (hnontriv : ¬ IsCoboundary alpha)
    (K : NormalSubgroup gG)
    (hK_triv : ∃ lam : G → A, lam gG.one = gA.one ∧
      ∀ g h : G, K.mem g → K.mem h → alpha.val g h = coboundaryFn gG gA lam g h) :
    ∀ x : G, K.mem x → x = gG.one := by
  rcases hsimple.2 K with htriv | hfull
  · exact htriv
  · exfalso
    rcases hK_triv with ⟨lam, h1, hval⟩
    exact hnontriv ⟨lam, h1, fun g h => hval g h (hfull g) (hfull h)⟩

end Cohomology

end COTG
