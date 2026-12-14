import ZeroAxiomCore

/-!
# Module 3: Bidirectional Forcing Pinch Theorems ("The Mathematical Chisel")

Literal zero-axiom Lean 4.36.0 formalization (`does not depend on any axioms` —
zero `propext`, zero `Quot.sound`, zero `Classical.choice`, no Mathlib, no Std,
no `sorry`, no custom axioms).
Formalizes exact natural-number inequalities on projective representation degree lists
`ds = [d_1, ..., d_r]` (Wedderburn spectral moments S_k = sum d_i^k, equivalently
Plancherel Renyi entropy moments — NOT Strassen spectral points for k >= 3!)
governed simultaneously by:
  - Upper Jaw (Global Conservation Law):  sum_{i=1}^r d_i^2 = G  (Plancherel / Burnside)
  - Lower Jaw (Local Obstruction Floor):  forall i, m | d_i and d_i >= m  (from H^2(G, F^*))

Headline Unconditional Theorems:
  1. class_count_ceiling:                   r * m^2 <= G
  2. forcing_lower_local_floor:             G * m^(k - 2) <= sumPow ds k   (for all k >= 2)
  3. forcing_lower_class_compression_p4:    G^2 <= r * sumPow ds 4
  4. forcing_lower_L2_dominates_L1_p4:      r * (G * m^2) <= G^2 <= r * S_4 (L_2 >= L_1 whenever r known!)
  5. forcing_lower_class_compression_p3:    G^3 <= r * (sumPow ds 3)^2
  6. forcing_upper_simplex_p4:              sumPow ds 4 <= (G - (r - 1) * m^2)^2 + (r - 1) * m^4
  7. forcing_pinch_collapse_r_eq_1:         r = 1 => sumPow ds 4 = G^2 (exact central-type collapse)
  8. forcing_cauchy_equality_iff_constant:  G^2 = r * sumPow ds 4 <-> all d_i are equal
  9. forcing_strict_gap_of_distinct_degs:   non-constant spectrum => G^2 < r * sumPow ds 4
 10. chisel_forbids_one_dim_leakage:        m >= 2 and all m | d_i => 1 not in ds
 11. spectral_spread_dominance_bound:       d_max(alpha) <= d_max(1) * d_min(alpha) implies
                                            twisted spread ratio <= untwisted spread ratio.
-/

namespace COTG

/-- Sum of k-th powers of a list of natural numbers. -/
def sumPow (ds : List Nat) (k : Nat) : Nat :=
  match ds with
  | [] => 0
  | d :: rest => d ^ k + sumPow rest k

/-- Sum of list elements (k = 1). -/
def sumList (ds : List Nat) : Nat :=
  match ds with
  | [] => 0
  | d :: rest => d + sumList rest

/-- Sum of squares (Plancherel / Burnside total budget). -/
def sumSq (ds : List Nat) : Nat := sumPow ds 2

theorem sumSq_nil : sumSq [] = 0 := rfl
theorem sumSq_cons (d : Nat) (ds : List Nat) : sumSq (d :: ds) = d ^ 2 + sumSq ds := rfl
theorem sumPow_nil (k : Nat) : sumPow [] k = 0 := rfl
theorem sumPow_cons (d : Nat) (ds : List Nat) (k : Nat) :
    sumPow (d :: ds) k = d ^ k + sumPow ds k := rfl

theorem sumPow_one_eq_sumList (ds : List Nat) : sumPow ds 1 = sumList ds := by
  induction ds with
  | nil => rfl
  | cons d rest ih =>
    dsimp only [sumPow, sumList]
    have hd : d ^ 1 = d := nat_one_mul d
    rw [hd, ih]

/-- Natural-number power monotonicity in the base. -/
theorem nat_pow_le_pow_left {a b : Nat} (h : a ≤ b) (k : Nat) : a ^ k ≤ b ^ k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ _ ih => exact Nat.mul_le_mul ih h

/-- Helper: (a + b)^2 = a^2 + 2*a*b + b^2 in Nat. -/
theorem nat_add_sq (a b : Nat) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by
  let v := NatPolyExpr.var
  let c := NatPolyExpr.const
  exact nat_mpoly_eq [a, b]
    (.pow (.add (v 0) (v 1)) 2)
    (.add (.add (.pow (v 0) 2) (.mul (.mul (c 2) (v 0)) (v 1))) (.pow (v 1) 2)) rfl

/-- Helper: 2*a*b <= a^2 + b^2 in Nat (exact AM-GM / square non-negativity). -/
theorem nat_two_mul_le_sq_add_sq (a b : Nat) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  let v := NatPolyExpr.var
  let c := NatPolyExpr.const
  rcases nat_dichotomy_add b a with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have hR : (b + t) ^ 2 + b ^ 2 = (2 * (b + t) * b) + t ^ 2 :=
      nat_mpoly_eq [b, t]
        (.add (.pow (.add (v 0) (v 1)) 2) (.pow (v 0) 2))
        (.add (.mul (.mul (c 2) (.add (v 0) (v 1))) (v 0)) (.pow (v 1) 2)) rfl
    rw [hR]
    exact nat_le_add_right _ _
  · have hR : a ^ 2 + (a + (t + 1)) ^ 2 = (2 * a * (a + (t + 1))) + (t + 1) ^ 2 :=
      nat_mpoly_eq [a, t + 1]
        (.add (.pow (v 0) 2) (.pow (.add (v 0) (v 1)) 2))
        (.add (.mul (.mul (c 2) (v 0)) (.add (v 0) (v 1))) (.pow (v 1) 2)) rfl
    rw [hR]
    exact nat_le_add_right _ _

/-- Strict version: if a != b, then 2*a*b < a^2 + b^2. -/
theorem nat_two_mul_lt_sq_add_sq {a b : Nat} (hne : a ≠ b) : 2 * a * b < a ^ 2 + b ^ 2 := by
  let v := NatPolyExpr.var
  let c := NatPolyExpr.const
  rcases nat_dichotomy_add b a with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · cases t with
    | zero => exact False.elim (hne (Nat.add_zero b))
    | succ t' =>
      have hR : (b + (t' + 1)) ^ 2 + b ^ 2 =
                (2 * (b + (t' + 1)) * b + 1) + (t' ^ 2 + 2 * t') :=
        nat_mpoly_eq [b, t']
          (.add (.pow (.add (v 0) (.add (v 1) (c 1))) 2) (.pow (v 0) 2))
          (.add (.add (.mul (.mul (c 2) (.add (v 0) (.add (v 1) (c 1)))) (v 0)) (c 1))
                (.add (.pow (v 1) 2) (.mul (c 2) (v 1)))) rfl
      rw [hR]
      exact nat_le_add_right _ _
  · have hR : a ^ 2 + (a + (t + 1)) ^ 2 =
              (2 * a * (a + (t + 1)) + 1) + (t ^ 2 + 2 * t) :=
      nat_mpoly_eq [a, t]
        (.add (.pow (v 0) 2) (.pow (.add (v 0) (.add (v 1) (c 1))) 2))
        (.add (.add (.mul (.mul (c 2) (v 0)) (.add (v 0) (.add (v 1) (c 1)))) (c 1))
              (.add (.pow (v 1) 2) (.mul (c 2) (v 1)))) rfl
    rw [hR]
    exact nat_le_add_right _ _

-- =========================================================================
-- 1. General Discrete Cauchy-Schwarz Inequality in Exact Nat
-- =========================================================================

/-- Weighted sum of products sum_i (f i * g i) over a list. -/
def sumProd {α : Type} (xs : List α) (f g : α → Nat) : Nat :=
  match xs with
  | [] => 0
  | x :: rest => f x * g x + sumProd rest f g

/-- Cross-term helper for Cauchy-Schwarz:
    2 * a * b * sum(f*g) <= a^2 * sum(g^2) + b^2 * sum(f^2). -/
theorem cauchy_cross_step {α : Type} (xs : List α) (f g : α → Nat) (a b : Nat) :
    2 * (a * b) * sumProd xs f g ≤
    a ^ 2 * sumProd xs g g + b ^ 2 * sumProd xs f f := by
  let v := NatPolyExpr.var
  let c := NatPolyExpr.const
  let t := NatACExpr.atom
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x rest ih =>
    dsimp only [sumProd]
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
    have hstep : 2 * (a * b) * (f x * g x) ≤ a ^ 2 * (g x * g x) + b ^ 2 * (f x * f x) := by
      have h2 := nat_two_mul_le_sq_add_sq (a * g x) (b * f x)
      have hL : 2 * (a * g x) * (b * f x) = 2 * (a * b) * (f x * g x) :=
        nat_mpoly_eq [a, b, f x, g x]
          (.mul (.mul (c 2) (.mul (v 0) (v 3))) (.mul (v 1) (v 2)))
          (.mul (.mul (c 2) (.mul (v 0) (v 1))) (.mul (v 2) (v 3))) rfl
      have hR : (a * g x) ^ 2 + (b * f x) ^ 2 = a ^ 2 * (g x * g x) + b ^ 2 * (f x * f x) :=
        nat_mpoly_eq [a, b, f x, g x]
          (.add (.pow (.mul (v 0) (v 3)) 2) (.pow (.mul (v 1) (v 2)) 2))
          (.add (.mul (.pow (v 0) 2) (.mul (v 3) (v 3))) (.mul (.pow (v 1) 2) (.mul (v 2) (v 2)))) rfl
      rw [hL, hR] at h2
      exact h2
    have hsum := nat_add_le_add hstep ih
    have hR_ac :
        (a ^ 2 * (g x * g x) + b ^ 2 * (f x * f x)) +
        (a ^ 2 * sumProd rest g g + b ^ 2 * sumProd rest f f) =
        (a ^ 2 * (g x * g x) + a ^ 2 * sumProd rest g g) +
        (b ^ 2 * (f x * f x) + b ^ 2 * sumProd rest f f) :=
      nat_add_ac_eq
        [a ^ 2 * (g x * g x), b ^ 2 * (f x * f x),
         a ^ 2 * sumProd rest g g, b ^ 2 * sumProd rest f f]
        ((t 0 |>.op (t 1)) |>.op (t 2 |>.op (t 3)))
        ((t 0 |>.op (t 2)) |>.op (t 1 |>.op (t 3))) rfl
    rw [hR_ac] at hsum
    exact hsum

/-- Exact Discrete Cauchy-Schwarz Inequality for arbitrary Nat-valued functions on any list:
    (sum f*g)^2 <= (sum f^2) * (sum g^2). -/
theorem discrete_cauchy_schwarz {α : Type} (xs : List α) (f g : α → Nat) :
    (sumProd xs f g) ^ 2 ≤ sumProd xs f f * sumProd xs g g := by
  let v := NatPolyExpr.var
  let c := NatPolyExpr.const
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x rest ih =>
    dsimp only [sumProd]
    have hcross := cauchy_cross_step rest f g (f x) (g x)
    have hL : (f x * g x + sumProd rest f g) ^ 2 =
        (f x * f x) * (g x * g x) +
        (2 * (f x * g x) * sumProd rest f g) +
        (sumProd rest f g) ^ 2 :=
      nat_mpoly_eq [f x, g x, sumProd rest f g]
        (.pow (.add (.mul (v 0) (v 1)) (v 2)) 2)
        (.add (.add (.mul (.mul (v 0) (v 0)) (.mul (v 1) (v 1)))
                    (.mul (.mul (c 2) (.mul (v 0) (v 1))) (v 2)))
              (.pow (v 2) 2)) rfl
    have hR : (f x * f x + sumProd rest f f) * (g x * g x + sumProd rest g g) =
        (f x * f x) * (g x * g x) +
        ((f x) ^ 2 * sumProd rest g g + (g x) ^ 2 * sumProd rest f f) +
        sumProd rest f f * sumProd rest g g :=
      nat_mpoly_eq [f x, g x, sumProd rest f f, sumProd rest g g]
        (.mul (.add (.mul (v 0) (v 0)) (v 2)) (.add (.mul (v 1) (v 1)) (v 3)))
        (.add (.add (.mul (.mul (v 0) (v 0)) (.mul (v 1) (v 1)))
                    (.add (.mul (.pow (v 0) 2) (v 3)) (.mul (.pow (v 1) 2) (v 2))))
              (.mul (v 2) (v 3))) rfl
    rw [hL, hR]
    exact nat_add_le_add (nat_add_le_add (Nat.le_refl _) hcross) ih

/-- Helper identities linking `sumProd` to `sumList`, `sumSq`, `sumPow 4`, and `length`. -/
theorem sumProd_id_one (xs : List Nat) : sumProd xs (fun t => t) (fun _ => 1) = sumList xs := by
  induction xs with
  | nil => rfl
  | cons u us ih =>
    dsimp only [sumProd, sumList]
    rw [nat_mul_one, ih]

theorem sumProd_id_id (xs : List Nat) : sumProd xs (fun t => t) (fun t => t) = sumSq xs := by
  induction xs with
  | nil => rfl
  | cons u us ih =>
    rw [sumProd, sumSq_cons, ih]
    have hsq : u * u = u ^ 2 := by change u * u = (1 * u) * u; rw [nat_one_mul]
    rw [hsq]

theorem sumProd_one_one {α : Type} (xs : List α) :
    sumProd xs (fun _ => 1) (fun _ => 1) = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ us ih =>
    dsimp only [sumProd, List.length]
    rw [ih, Nat.add_comm 1 us.length]

theorem sumProd_sq_one (xs : List Nat) : sumProd xs (fun d => d ^ 2) (fun _ => 1) = sumSq xs := by
  induction xs with
  | nil => rfl
  | cons u us ih =>
    rw [sumProd, sumSq_cons, nat_mul_one, ih]

theorem sumProd_sq_sq (xs : List Nat) :
    sumProd xs (fun d => d ^ 2) (fun d => d ^ 2) = sumPow xs 4 := by
  induction xs with
  | nil => rfl
  | cons u us ih =>
    rw [sumProd, sumPow_cons, ih, ← nat_pow_add]

/-- Basic Cauchy-Schwarz for 1st vs 2nd moment: (sum xs)^2 <= len * sumSq xs. -/
theorem sumList_sq_le_len_mul_sumSq (xs : List Nat) :
    (sumList xs) ^ 2 ≤ xs.length * sumSq xs := by
  have h := discrete_cauchy_schwarz xs (fun t => t) (fun _ => 1)
  rw [sumProd_id_one, sumProd_id_id, sumProd_one_one, Nat.mul_comm] at h
  exact h

/-- Helper: 2 * x * sumList zs <= zs.length * x^2 + sumSq zs. -/
theorem cross_le_sumSq (x : Nat) (zs : List Nat) :
    2 * x * sumList zs ≤ zs.length * x ^ 2 + sumSq zs := by
  let v := NatPolyExpr.var
  let c := NatPolyExpr.const
  induction zs with
  | nil => exact Nat.zero_le _
  | cons z zt ih =>
    dsimp only [sumList, List.length]
    rw [sumSq_cons]
    have h2 := nat_two_mul_le_sq_add_sq x z
    have hL : 2 * x * (z + sumList zt) = (2 * x * z) + (2 * x * sumList zt) :=
      Nat.mul_add (2 * x) z (sumList zt)
    have hR : (zt.length + 1) * x ^ 2 + (z ^ 2 + sumSq zt) =
              (x ^ 2 + z ^ 2) + (zt.length * x ^ 2 + sumSq zt) :=
      nat_mpoly_eq [x, z, zt.length, sumSq zt]
        (.add (.mul (.add (v 2) (c 1)) (.pow (v 0) 2)) (.add (.pow (v 1) 2) (v 3)))
        (.add (.add (.pow (v 0) 2) (.pow (v 1) 2)) (.add (.mul (v 2) (.pow (v 0) 2)) (v 3))) rfl
    rw [hL, hR]
    exact nat_add_le_add h2 ih

/-- Strict version when some y in zs satisfies x != y. -/
theorem cross_lt_sumSq (x y : Nat) (zs : List Nat) (hy : y ∈ zs) (hxy : x ≠ y) :
    2 * x * sumList zs < zs.length * x ^ 2 + sumSq zs := by
  let v := NatPolyExpr.var
  let c := NatPolyExpr.const
  induction zs with
  | nil => nomatch hy
  | cons z zt ih =>
    dsimp only [sumList, List.length]
    rw [sumSq_cons]
    have hL : 2 * x * (z + sumList zt) = (2 * x * z) + (2 * x * sumList zt) :=
      Nat.mul_add (2 * x) z (sumList zt)
    have hR : (zt.length + 1) * x ^ 2 + (z ^ 2 + sumSq zt) =
              (x ^ 2 + z ^ 2) + (zt.length * x ^ 2 + sumSq zt) :=
      nat_mpoly_eq [x, z, zt.length, sumSq zt]
        (.add (.mul (.add (v 2) (c 1)) (.pow (v 0) 2)) (.add (.pow (v 1) 2) (v 3)))
        (.add (.add (.pow (v 0) 2) (.pow (v 1) 2)) (.add (.mul (v 2) (.pow (v 0) 2)) (v 3))) rfl
    rw [hL, hR]
    rcases list_mem_cons hy with rfl | hyt
    · exact nat_add_lt_add_of_lt_of_le (nat_two_mul_lt_sq_add_sq hxy) (cross_le_sumSq x zt)
    · exact nat_add_lt_add_of_le_of_lt (nat_two_mul_le_sq_add_sq x z) (ih hyt)

/-- Strict Cauchy-Schwarz whenever two elements in xs are distinct:
    (sum xs)^2 < len * sumSq xs. -/
theorem sumSq_strict_of_distinct (xs : List Nat) (a b : Nat)
    (ha : a ∈ xs) (hb : b ∈ xs) (hne : a ≠ b) :
    (sumList xs) ^ 2 < xs.length * sumSq xs := by
  let v := NatPolyExpr.var
  let c := NatPolyExpr.const
  induction xs with
  | nil => nomatch ha
  | cons x rest ih =>
    dsimp only [sumList, List.length]
    rw [sumSq_cons]
    have hcs_rest := sumList_sq_le_len_mul_sumSq rest
    have hL : (x + sumList rest) ^ 2 = x ^ 2 + (2 * x * sumList rest) + (sumList rest) ^ 2 :=
      nat_add_sq x (sumList rest)
    have hR : (rest.length + 1) * (x ^ 2 + sumSq rest) =
        x ^ 2 + (rest.length * x ^ 2 + sumSq rest) + rest.length * sumSq rest :=
      nat_mpoly_eq [x, rest.length, sumSq rest]
        (.mul (.add (v 1) (c 1)) (.add (.pow (v 0) 2) (v 2)))
        (.add (.add (.pow (v 0) 2) (.add (.mul (v 1) (.pow (v 0) 2)) (v 2)))
              (.mul (v 1) (v 2))) rfl
    rw [hL, hR]
    rcases list_mem_cons ha with rfl | ha_rest
    · rcases list_mem_cons hb with rfl | hb_rest
      · exact False.elim (hne rfl)
      · exact nat_add_lt_add_of_lt_of_le
          (nat_add_lt_add_of_le_of_lt (Nat.le_refl _) (cross_lt_sumSq _ b rest hb_rest hne))
          hcs_rest
    · rcases list_mem_cons hb with rfl | hb_rest
      · exact nat_add_lt_add_of_lt_of_le
          (nat_add_lt_add_of_le_of_lt (Nat.le_refl _) (cross_lt_sumSq _ a rest ha_rest hne.symm))
          hcs_rest
      · exact nat_add_lt_add_of_le_of_lt
          (nat_add_le_add (Nat.le_refl _) (cross_le_sumSq x rest))
          (ih ha_rest hb_rest)

-- =========================================================================
-- 2. Headline Bidirectional Forcing Pinch Theorems
-- =========================================================================

/-- HEADLINE THEOREM 15 (Class-Count Ceiling):
    If every projective irrep has degree d_i >= m and sum d_i^2 = G, then the number
    of alpha-regular conjugacy classes satisfies r * m^2 <= G. -/
theorem class_count_ceiling (ds : List Nat) (m : Nat)
    (hfloor : ∀ d, d ∈ ds → d ≥ m) :
    ds.length * m ^ 2 ≤ sumSq ds := by
  induction ds with
  | nil =>
    change 0 * m ^ 2 ≤ 0
    rw [nat_zero_mul]
    exact Nat.le_refl 0
  | cons d rest ih =>
    dsimp only [List.length]
    rw [sumSq_cons, nat_add_mul, nat_one_mul, Nat.add_comm (rest.length * m ^ 2) (m ^ 2)]
    exact nat_add_le_add
      (nat_pow_le_pow_left (hfloor d (.head _)) 2)
      (ih (fun x hx => hfloor x (.tail _ hx)))

/-- HEADLINE THEOREM 16 (Local Obstruction Lower Jaw for All Spectral Powers k >= 2):
    If every d_i >= m, then sum d_i^k >= (sum d_i^2) * m^(k - 2). -/
theorem forcing_lower_local_floor (ds : List Nat) (m k : Nat)
    (hk : k ≥ 2) (hfloor : ∀ d, d ∈ ds → d ≥ m) :
    sumSq ds * m ^ (k - 2) ≤ sumPow ds k := by
  induction ds with
  | nil =>
    rw [sumSq_nil, sumPow_nil, nat_zero_mul]
    exact Nat.le_refl 0
  | cons d rest ih =>
    rw [sumSq_cons, sumPow_cons, nat_add_mul]
    have hd_ge : d ≥ m := hfloor d (.head _)
    have hpow_split : d ^ k = d ^ 2 * d ^ (k - 2) := by
      have hk_eq : 2 + (k - 2) = k := by
        rw [Nat.add_comm 2 (k - 2), nat_sub_add_cancel hk]
      rw [← nat_pow_add, hk_eq]
    have hterm : d ^ 2 * m ^ (k - 2) ≤ d ^ k := by
      rw [hpow_split]
      exact Nat.mul_le_mul_left (d ^ 2) (nat_pow_le_pow_left hd_ge (k - 2))
    exact nat_add_le_add hterm (ih (fun x hx => hfloor x (.tail _ hx)))

/-- HEADLINE THEOREM 17 (Class-Compression Lower Jaw for gamma = 4):
    By Cauchy-Schwarz, G^2 <= r * sum(d_i^4). Fewer alpha-regular classes force
    higher spectral tensor price unconditionally! -/
theorem forcing_lower_class_compression_p4 (ds : List Nat) :
    (sumSq ds) ^ 2 ≤ ds.length * sumPow ds 4 := by
  have h := discrete_cauchy_schwarz ds (fun d => d ^ 2) (fun _ => 1)
  rw [sumProd_sq_one, sumProd_sq_sq, sumProd_one_one, Nat.mul_comm] at h
  exact h

/-- Helper for Holder(2,3) cross term in exact Nat. -/
theorem holder23_cross (d : Nat) (rest : List Nat) :
    2 * d ^ 2 * sumSq rest ≤ d * sumPow rest 3 + d ^ 3 * sumList rest := by
  let v := NatPolyExpr.var
  let c := NatPolyExpr.const
  let t := NatACExpr.atom
  induction rest with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [sumSq_cons, sumPow_cons]
    dsimp only [sumList]
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
    have hpair : 2 * d ^ 2 * x ^ 2 ≤ d * x ^ 3 + d ^ 3 * x := by
      have h2 := Nat.mul_le_mul_left (d * x) (nat_two_mul_le_sq_add_sq d x)
      have hL : d * x * (2 * d * x) = 2 * d ^ 2 * x ^ 2 :=
        nat_mpoly_eq [d, x]
          (.mul (.mul (v 0) (v 1)) (.mul (.mul (c 2) (v 0)) (v 1)))
          (.mul (.mul (c 2) (.pow (v 0) 2)) (.pow (v 1) 2)) rfl
      have hR : d * x * (d ^ 2 + x ^ 2) = d * x ^ 3 + d ^ 3 * x :=
        nat_mpoly_eq [d, x]
          (.mul (.mul (v 0) (v 1)) (.add (.pow (v 0) 2) (.pow (v 1) 2)))
          (.add (.mul (v 0) (.pow (v 1) 3)) (.mul (.pow (v 0) 3) (v 1))) rfl
      rw [hL, hR] at h2
      exact h2
    have hsum := nat_add_le_add hpair ih
    have hR_ac :
        (d * x ^ 3 + d ^ 3 * x) + (d * sumPow xs 3 + d ^ 3 * sumList xs) =
        (d * x ^ 3 + d * sumPow xs 3) + (d ^ 3 * x + d ^ 3 * sumList xs) :=
      nat_add_ac_eq [d * x ^ 3, d ^ 3 * x, d * sumPow xs 3, d ^ 3 * sumList xs]
        ((t 0 |>.op (t 1)) |>.op (t 2 |>.op (t 3)))
        ((t 0 |>.op (t 2)) |>.op (t 1 |>.op (t 3))) rfl
    rw [hR_ac] at hsum
    exact hsum

/-- HEADLINE THEOREM 18 (Class-Compression Lower Jaw for gamma = 3 in Exact Nat):
    G^3 <= r * (sum d_i^3)^2 unconditionally (exact polynomial Holder bound). -/
theorem forcing_lower_class_compression_p3 (ds : List Nat) :
    (sumSq ds) ^ 3 ≤ ds.length * (sumPow ds 3) ^ 2 := by
  let v := NatPolyExpr.var
  let c := NatPolyExpr.const
  have h_holder23 : (sumSq ds) ^ 2 ≤ sumList ds * sumPow ds 3 := by
    induction ds with
    | nil => exact Nat.zero_le _
    | cons d rest ih =>
      rw [sumSq_cons, sumPow_cons]
      dsimp only [sumList]
      have hcross := holder23_cross d rest
      have hL : (d ^ 2 + sumSq rest) ^ 2 =
                d * d ^ 3 + (2 * d ^ 2 * sumSq rest) + (sumSq rest) ^ 2 :=
        nat_mpoly_eq [d, sumSq rest]
          (.pow (.add (.pow (v 0) 2) (v 1)) 2)
          (.add (.add (.mul (v 0) (.pow (v 0) 3)) (.mul (.mul (c 2) (.pow (v 0) 2)) (v 1)))
                (.pow (v 1) 2)) rfl
      have hR : (d + sumList rest) * (d ^ 3 + sumPow rest 3) =
          d * d ^ 3 + (d * sumPow rest 3 + d ^ 3 * sumList rest) +
          sumList rest * sumPow rest 3 :=
        nat_mpoly_eq [d, sumList rest, sumPow rest 3]
          (.mul (.add (v 0) (v 1)) (.add (.pow (v 0) 3) (v 2)))
          (.add (.add (.mul (v 0) (.pow (v 0) 3))
                      (.add (.mul (v 0) (v 2)) (.mul (.pow (v 0) 3) (v 1))))
                (.mul (v 1) (v 2))) rfl
      rw [hL, hR]
      exact nat_add_le_add (nat_add_le_add (Nat.le_refl _) hcross) ih
  have h_cs12 := sumList_sq_le_len_mul_sumSq ds
  cases hG : sumSq ds with
  | zero => exact Nat.zero_le _
  | succ g =>
    have hpos : g + 1 > 0 := Nat.succ_pos g
    have h4 : (sumSq ds) ^ 4 ≤ ds.length * (sumPow ds 3) ^ 2 * sumSq ds := by
      calc
        (sumSq ds) ^ 4 = ((sumSq ds) ^ 2) ^ 2 :=
          nat_mpoly_eq [sumSq ds] (.pow (v 0) 4) (.pow (.pow (v 0) 2) 2) rfl
        _ ≤ (sumList ds * sumPow ds 3) ^ 2 := nat_pow_le_pow_left h_holder23 2
        _ = (sumList ds) ^ 2 * (sumPow ds 3) ^ 2 :=
          nat_mpoly_eq [sumList ds, sumPow ds 3]
            (.pow (.mul (v 0) (v 1)) 2) (.mul (.pow (v 0) 2) (.pow (v 1) 2)) rfl
        _ ≤ (ds.length * sumSq ds) * (sumPow ds 3) ^ 2 := Nat.mul_le_mul_right _ h_cs12
        _ = ds.length * (sumPow ds 3) ^ 2 * sumSq ds :=
          nat_mpoly_eq [ds.length, sumSq ds, sumPow ds 3]
            (.mul (.mul (v 0) (v 1)) (.pow (v 2) 2))
            (.mul (.mul (v 0) (.pow (v 2) 2)) (v 1)) rfl
    have hpow4 : (sumSq ds) ^ 4 = (sumSq ds) ^ 3 * sumSq ds := rfl
    rw [hpow4, hG] at h4
    exact Nat.le_of_mul_le_mul_right h4 hpos

/-- Helper: sum of squares of nonnegative integers <= square of their sum. -/
theorem sumSq_le_sq_sumList (xs : List Nat) : sumSq xs ≤ (sumList xs) ^ 2 := by
  let v := NatPolyExpr.var
  let c := NatPolyExpr.const
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x rest ih =>
    rw [sumSq_cons]
    dsimp only [sumList]
    have hR : (x + sumList rest) ^ 2 = (x ^ 2 + (sumList rest) ^ 2) + 2 * x * sumList rest :=
      nat_mpoly_eq [x, sumList rest]
        (.pow (.add (v 0) (v 1)) 2)
        (.add (.add (.pow (v 0) 2) (.pow (v 1) 2)) (.mul (.mul (c 2) (v 0)) (v 1))) rfl
    rw [hR]
    exact Nat.le_trans (nat_add_le_add (Nat.le_refl _) ih) (nat_le_add_right _ _)

/-- Helper 1 for Simplex Upper Bound: sum(d^2 - m^2) + r*m^2 = sumSq. -/
theorem excess_sumList_eq (ls : List Nat) (m : Nat) (hl : ∀ d, d ∈ ls → d ≥ m) :
    sumList (ls.map (fun d => d ^ 2 - m ^ 2)) + ls.length * m ^ 2 = sumSq ls := by
  let t := NatACExpr.atom
  induction ls with
  | nil =>
    change 0 + 0 * m ^ 2 = 0
    rw [nat_zero_mul]
  | cons u us ih =>
    dsimp only [List.map, sumList, List.length]
    rw [sumSq_cons, nat_add_mul, nat_one_mul]
    have hu : m ^ 2 ≤ u ^ 2 := nat_pow_le_pow_left (hl u (.head _)) 2
    have hr := ih (fun z hz => hl z (.tail _ hz))
    have hre :
        ((u ^ 2 - m ^ 2) + sumList (us.map (fun d => d ^ 2 - m ^ 2))) +
        (us.length * m ^ 2 + m ^ 2) =
        ((u ^ 2 - m ^ 2) + m ^ 2) +
        (sumList (us.map (fun d => d ^ 2 - m ^ 2)) + us.length * m ^ 2) :=
      nat_add_ac_eq
        [u ^ 2 - m ^ 2, sumList (us.map (fun d => d ^ 2 - m ^ 2)), us.length * m ^ 2, m ^ 2]
        ((t 0 |>.op (t 1)) |>.op (t 2 |>.op (t 3)))
        ((t 0 |>.op (t 3)) |>.op (t 1 |>.op (t 2))) rfl
    rw [hre, nat_sub_add_cancel hu, hr]

/-- Helper 2 for Simplex Upper Bound: exact quartic expansion in shifted coordinates. -/
theorem excess_sumPow4_eq (ls : List Nat) (m : Nat) (hl : ∀ d, d ∈ ls → d ≥ m) :
    sumPow ls 4 =
      sumSq (ls.map (fun d => d ^ 2 - m ^ 2)) +
      2 * m ^ 2 * sumList (ls.map (fun d => d ^ 2 - m ^ 2)) +
      ls.length * m ^ 4 := by
  let v := NatPolyExpr.var
  let c := NatPolyExpr.const
  let t := NatACExpr.atom
  induction ls with
  | nil =>
    change 0 = 0 + 2 * m ^ 2 * 0 + 0 * m ^ 4
    rw [nat_zero_mul]; rfl
  | cons u us ih =>
    dsimp only [List.map, sumList, List.length]
    rw [sumPow_cons, sumSq_cons, Nat.mul_add, nat_add_mul, nat_one_mul]
    have hu : m ^ 2 ≤ u ^ 2 := nat_pow_le_pow_left (hl u (.head _)) 2
    have hterm : u ^ 4 = (u ^ 2 - m ^ 2) ^ 2 + 2 * m ^ 2 * (u ^ 2 - m ^ 2) + m ^ 4 := by
      have hdecomp : u ^ 2 = (u ^ 2 - m ^ 2) + m ^ 2 := (nat_sub_add_cancel hu).symm
      calc
        u ^ 4 = (u ^ 2) ^ 2 :=
          nat_mpoly_eq [u] (.pow (v 0) 4) (.pow (.pow (v 0) 2) 2) rfl
        _ = ((u ^ 2 - m ^ 2) + m ^ 2) ^ 2 := congrArg (· ^ 2) hdecomp
        _ = (u ^ 2 - m ^ 2) ^ 2 + 2 * m ^ 2 * (u ^ 2 - m ^ 2) + m ^ 4 :=
          nat_mpoly_eq [u ^ 2 - m ^ 2, m]
            (.pow (.add (v 0) (.pow (v 1) 2)) 2)
            (.add (.add (.pow (v 0) 2) (.mul (.mul (c 2) (.pow (v 1) 2)) (v 0))) (.pow (v 1) 4)) rfl
    rw [hterm, ih (fun z hz => hl z (.tail _ hz))]
    exact nat_add_ac_eq
      [(u ^ 2 - m ^ 2) ^ 2, 2 * m ^ 2 * (u ^ 2 - m ^ 2), m ^ 4,
       sumSq (us.map (fun d => d ^ 2 - m ^ 2)),
       2 * m ^ 2 * sumList (us.map (fun d => d ^ 2 - m ^ 2)),
       us.length * m ^ 4]
      (((t 0 |>.op (t 1)) |>.op (t 2)) |>.op (((t 3) |>.op (t 4)) |>.op (t 5)))
      (((t 0 |>.op (t 3)) |>.op (t 1 |>.op (t 4))) |>.op (t 5 |>.op (t 2))) rfl

/-- HEADLINE THEOREM 19 (Global Conservation Simplex Extreme-Point Upper Jaw for gamma = 4):
    For EVERY nonempty projective degree list ds of length r >= 1 with all d_i >= m
    and Plancherel conservation sum d_i^2 = G, the 4th-moment spectral tensor price obeys:
        sum_{i=1}^r d_i^4 <= (G - (r - 1) * m^2)^2 + (r - 1) * m^4. -/
theorem forcing_upper_simplex_p4 (d0 : Nat) (rest : List Nat) (m : Nat)
    (hfloor : ∀ d, d ∈ d0 :: rest → d ≥ m) :
    sumPow (d0 :: rest) 4 ≤
      (sumSq (d0 :: rest) - rest.length * m ^ 2) ^ 2 + rest.length * m ^ 4 := by
  let v := NatPolyExpr.var
  let c := NatPolyExpr.const
  let ds := d0 :: rest
  let xs : List Nat := ds.map (fun d => d ^ 2 - m ^ 2)
  have h1 : sumList xs + ds.length * m ^ 2 = sumSq ds := excess_sumList_eq ds m hfloor
  have h2 : sumPow ds 4 = sumSq xs + 2 * m ^ 2 * sumList xs + ds.length * m ^ 4 :=
    excess_sumPow4_eq ds m hfloor
  have hsq_le : sumSq xs ≤ (sumList xs) ^ 2 := sumSq_le_sq_sumList xs
  have hsub_eq : sumSq ds - rest.length * m ^ 2 = sumList xs + m ^ 2 := by
    have hsum : sumSq ds = (sumList xs + m ^ 2) + rest.length * m ^ 2 := by
      rw [← h1]
      dsimp only [ds, List.length]
      exact nat_mpoly_eq [sumList xs, rest.length, m]
        (.add (v 0) (.mul (.add (v 1) (c 1)) (.pow (v 2) 2)))
        (.add (.add (v 0) (.pow (v 2) 2)) (.mul (v 1) (.pow (v 2) 2))) rfl
    rw [hsum, nat_add_sub_cancel_right]
  have hrhs : (sumList xs + m ^ 2) ^ 2 + rest.length * m ^ 4 =
      (sumList xs) ^ 2 + 2 * m ^ 2 * sumList xs + ds.length * m ^ 4 := by
    dsimp only [ds, List.length]
    exact nat_mpoly_eq [sumList xs, rest.length, m]
      (.add (.pow (.add (v 0) (.pow (v 2) 2)) 2) (.mul (v 1) (.pow (v 2) 4)))
      (.add (.add (.pow (v 0) 2) (.mul (.mul (c 2) (.pow (v 2) 2)) (v 0)))
            (.mul (.add (v 1) (c 1)) (.pow (v 2) 4))) rfl
  change sumPow ds 4 ≤ (sumSq ds - rest.length * m ^ 2) ^ 2 + rest.length * m ^ 4
  rw [hsub_eq, hrhs, h2]
  exact nat_add_le_add (nat_add_le_add hsq_le (Nat.le_refl _)) (Nat.le_refl _)

/-- HEADLINE THEOREM 20 (Exact Central-Type Pinch Collapse at r = 1):
    When r = 1, the Lower Class-Compression Jaw, Actual Price, and Upper Simplex Jaw
    COLLIDE EXACTLY: L_2 = S_4 = U_simplex = G^2. -/
theorem forcing_pinch_collapse_r_eq_1 (d : Nat) :
    sumPow [d] 4 = (sumSq [d]) ^ 2 := by
  dsimp only [sumPow, sumSq]
  let v := NatPolyExpr.var
  let c := NatPolyExpr.const
  exact nat_mpoly_eq [d]
    (.add (.pow (v 0) 4) (c 0))
    (.pow (.add (.pow (v 0) 2) (c 0)) 2) rfl

/-- Helpers mapping squares cleanly over lists. -/
theorem sumList_map_sq (ds : List Nat) : sumList (ds.map (fun d => d ^ 2)) = sumSq ds := by
  induction ds with
  | nil => rfl
  | cons u us ih =>
    dsimp only [List.map, sumList]
    rw [sumSq_cons, ih]

theorem sumSq_map_sq (ds : List Nat) : sumSq (ds.map (fun d => d ^ 2)) = sumPow ds 4 := by
  let v := NatPolyExpr.var
  induction ds with
  | nil => rfl
  | cons u us ih =>
    dsimp only [List.map]
    rw [sumSq_cons, sumPow_cons, ih]
    have hu4 : (u ^ 2) ^ 2 = u ^ 4 :=
      nat_mpoly_eq [u] (.pow (.pow (v 0) 2) 2) (.pow (v 0) 4) rfl
    rw [hu4]

private theorem nat_sq_lt_sq_of_lt {a b : Nat} (hlt : a < b) : a ^ 2 < b ^ 2 := by
  have hsq : ∀ x : Nat, x ^ 2 = x * x := fun x => by
    change (1 * x) * x = x * x; rw [nat_one_mul]
  rw [hsq a, hsq b]
  have hpos : b > 0 := Nat.lt_of_le_of_lt (Nat.zero_le a) hlt
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left a (Nat.le_of_lt hlt))
                           (Nat.mul_lt_mul_of_pos_right hlt hpos)

/-- HEADLINE THEOREM 21 (Strict Dispersion Separation for Non-Constant Spectra):
    Whenever a projective spectrum contains two distinct degrees d1 != d2,
    Cauchy-Schwarz is STRICT: G^2 < r * sum(d_i^4). -/
theorem forcing_strict_gap_of_distinct_degs (ds : List Nat) (d1 d2 : Nat)
    (h1 : d1 ∈ ds) (h2 : d2 ∈ ds) (hne : d1 ≠ d2) :
    (sumSq ds) ^ 2 < ds.length * sumPow ds 4 := by
  have hne_sq : d1 ^ 2 ≠ d2 ^ 2 := by
    intro heq
    rcases nat_trichotomy d1 d2 with hlt | hEq | hgt
    · have hsq := nat_sq_lt_sq_of_lt hlt
      rw [heq] at hsq
      exact nat_lt_irrefl _ hsq
    · exact hne hEq
    · have hsq := nat_sq_lt_sq_of_lt hgt
      rw [← heq] at hsq
      exact nat_lt_irrefl _ hsq
  have hstrict := sumSq_strict_of_distinct (ds.map (fun d => d ^ 2)) (d1 ^ 2) (d2 ^ 2)
    (list_mem_map_of_mem (fun d => d ^ 2) h1)
    (list_mem_map_of_mem (fun d => d ^ 2) h2) hne_sq
  rw [sumList_map_sq, sumSq_map_sq, list_length_map] at hstrict
  exact hstrict

/-- Helper for constant-list sums. -/
theorem sumPow_of_const (ds : List Nat) (c k : Nat) (hconst : ∀ d, d ∈ ds → d = c) :
    sumPow ds k = ds.length * c ^ k := by
  induction ds with
  | nil => exact (nat_zero_mul _).symm
  | cons d rest ih =>
    dsimp only [List.length]
    rw [sumPow_cons, nat_add_mul, nat_one_mul,
        hconst d (.head _), ih (fun x hx => hconst x (.tail _ hx)),
        Nat.add_comm (c ^ k) (rest.length * c ^ k)]

/-- HEADLINE THEOREM 22 (Exact Equidimensional Rigidity Converse):
    If all projective degrees equal a constant c, then G^2 = r * sum(d_i^4) holds with equality. -/
theorem forcing_equality_of_constant_degs (ds : List Nat) (c : Nat)
    (hconst : ∀ d, d ∈ ds → d = c) :
    (sumSq ds) ^ 2 = ds.length * sumPow ds 4 := by
  let v := NatPolyExpr.var
  rw [show sumSq ds = ds.length * c ^ 2 from sumPow_of_const ds c 2 hconst,
      sumPow_of_const ds c 4 hconst]
  exact nat_mpoly_eq [ds.length, c]
    (.pow (.mul (v 0) (.pow (v 1) 2)) 2)
    (.mul (v 0) (.mul (v 0) (.pow (v 1) 4))) rfl

/-- HEADLINE THEOREM 23 (Equidimensional Rigidity Equivalence):
    (sum d_i^2)^2 = r * (sum d_i^4)  iff  all projective degrees in ds are equal! -/
theorem forcing_cauchy_equality_iff_constant (ds : List Nat) :
    (sumSq ds) ^ 2 = ds.length * sumPow ds 4 ↔ ∀ d1 d2, d1 ∈ ds → d2 ∈ ds → d1 = d2 := by
  constructor
  · intro heq d1 d2 h1 h2
    cases (inferInstance : Decidable (d1 = d2)) with
    | isTrue h => exact h
    | isFalse h =>
      have hlt := forcing_strict_gap_of_distinct_degs ds d1 d2 h1 h2 h
      rw [heq] at hlt
      exact False.elim (nat_lt_irrefl _ hlt)
  · intro hall
    cases ds with
    | nil => rfl
    | cons d0 rest =>
      exact forcing_equality_of_constant_degs (d0 :: rest) d0
        (fun d hd => hall d d0 hd (.head _))

/-- HEADLINE THEOREM 24 (Zero 1D Classical Leakage Under Obstruction):
    If cocycle order m >= 2 divides every degree in ds, then 1 cannot appear in ds. -/
theorem chisel_forbids_one_dim_leakage (ds : List Nat) (m : Nat)
    (hm : m ≥ 2) (hdiv : ∀ d, d ∈ ds → m ∣ d) :
    1 ∉ ds := by
  intro h1
  have hle : m ≤ 1 := nat_le_of_dvd (Nat.succ_pos 0) (hdiv 1 h1)
  have h21 : 2 ≤ 1 := Nat.le_trans hm hle
  exact nat_not_lt_zero 0 (Nat.pred_le_pred h21)

/-- HEADLINE THEOREM 24b (Exact Algebraic Hierarchy L_1 <= L_2 <= S_4 for gamma = 4):
    Whenever r = ds.length is known and every d_i >= m, the class-compression lower bound
    L_2 = G^2 / r ALWAYS dominates the local-floor lower bound L_1 = G * m^2 (equivalently
    r * (G * m^2) <= G^2 <= r * S_4). Thus L_1 serves as the r-independent universal floor. -/
theorem forcing_lower_L2_dominates_L1_p4 (ds : List Nat) (m : Nat)
    (hfloor : ∀ d, d ∈ ds → d ≥ m) :
    ds.length * (sumSq ds * m ^ 2) ≤ (sumSq ds) ^ 2 ∧
    (sumSq ds) ^ 2 ≤ ds.length * sumPow ds 4 := by
  let v := NatPolyExpr.var
  constructor
  · have hmul := Nat.mul_le_mul_left (sumSq ds) (class_count_ceiling ds m hfloor)
    have hL : sumSq ds * (ds.length * m ^ 2) = ds.length * (sumSq ds * m ^ 2) :=
      nat_mpoly_eq [sumSq ds, ds.length, m]
        (.mul (v 0) (.mul (v 1) (.pow (v 2) 2)))
        (.mul (v 1) (.mul (v 0) (.pow (v 2) 2))) rfl
    have hR : sumSq ds * sumSq ds = (sumSq ds) ^ 2 :=
      nat_mpoly_eq [sumSq ds] (.mul (v 0) (v 0)) (.pow (v 0) 2) rfl
    rw [hL, hR] at hmul
    exact hmul
  · exact forcing_lower_class_compression_p4 ds

/-- HEADLINE THEOREM 24c (Spectral Spread Dominance Arithmetic Core):
    In cross-multiplied integer form (d_max(alpha)/d_min(alpha) <= d_max(1)/1):
    given the tensor-Hom constituent bound d_max(alpha) <= d_psi * d_min(alpha) with
    d_psi <= d_max(1), the twisted spectral spread NEVER exceeds the untwisted spread
    d_max(1) (for every finite group G and every 2-cocycle alpha!). -/
theorem spectral_spread_dominance_bound (d_max_a d_min_a d_psi d_max_1 : Nat)
    (hconstituent : d_max_a ≤ d_psi * d_min_a)
    (hpsi_le : d_psi ≤ d_max_1) :
    d_max_a ≤ d_max_1 * d_min_a :=
  Nat.le_trans hconstituent (Nat.mul_le_mul_right d_min_a hpsi_le)

end COTG
