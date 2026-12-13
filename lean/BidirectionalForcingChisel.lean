/-!
# Module 3: Bidirectional Forcing Pinch Theorems ("The Mathematical Chisel")

Zero-import Lean 4.36.0 formalization (no Mathlib, no Std, no sorry, no custom axioms).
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
  | cons d rest ih => simp [sumPow, sumList, ih]

/-- Natural-number power monotonicity in the base. -/
theorem nat_pow_le_pow_left {a b : Nat} (h : a ≤ b) (k : Nat) : a ^ k ≤ b ^ k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih h

/-- Helper: (a + b)^2 = a^2 + 2*a*b + b^2 in Nat. -/
theorem nat_add_sq (a b : Nat) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  have h1 : (a + b) * (a + b) = a * a + a * b + b * a + b * b := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega
  have h2 : a * b = b * a := Nat.mul_comm a b
  have h3 : 2 * a * b = a * b + a * b := by rw [Nat.mul_assoc, Nat.two_mul]
  omega

/-- Helper: 2*a*b <= a^2 + b^2 in Nat (exact AM-GM / square non-negativity). -/
theorem nat_two_mul_le_sq_add_sq (a b : Nat) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  cases Nat.le_total a b with
  | inl hab =>
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [nat_add_sq]
    have h1 : 2 * a * (a + t) = 2 * a ^ 2 + 2 * a * t := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      rw [Nat.mul_add, Nat.mul_assoc, Nat.mul_assoc]
    omega
  | inr hba =>
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hba
    rw [nat_add_sq]
    have h1 : 2 * (b + t) * b = 2 * b ^ 2 + 2 * b * t := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      rw [Nat.mul_add, Nat.add_mul]
      have hc : 2 * t * b = 2 * b * t := by ac_rfl
      rw [hc, Nat.mul_assoc]
    omega

/-- Strict version: if a != b, then 2*a*b < a^2 + b^2. -/
theorem nat_two_mul_lt_sq_add_sq {a b : Nat} (hne : a ≠ b) : 2 * a * b < a ^ 2 + b ^ 2 := by
  cases Nat.lt_or_gt_of_ne hne with
  | inl hab =>
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_lt hab
    have hEq : b = a + (t + 1) := by omega
    rw [hEq, nat_add_sq]
    have ht_pos : (t + 1) ^ 2 > 0 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      exact Nat.mul_pos (Nat.succ_pos t) (Nat.succ_pos t)
    have h1 : 2 * a * (a + (t + 1)) = 2 * a ^ 2 + 2 * a * (t + 1) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      rw [Nat.mul_add, Nat.mul_assoc, Nat.mul_assoc]
    omega
  | inr hba =>
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_lt hba
    have hEq : a = b + (t + 1) := by omega
    rw [hEq, nat_add_sq]
    have ht_pos : (t + 1) ^ 2 > 0 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      exact Nat.mul_pos (Nat.succ_pos t) (Nat.succ_pos t)
    have h1 : 2 * (b + (t + 1)) * b = 2 * b ^ 2 + 2 * b * (t + 1) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      rw [Nat.mul_add, Nat.add_mul]
      have hc : 2 * (t + 1) * b = 2 * b * (t + 1) := by ac_rfl
      rw [hc, Nat.mul_assoc]
    omega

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
  induction xs with
  | nil => simp [sumProd]
  | cons x rest ih =>
    simp only [sumProd, Nat.mul_add]
    have hstep : 2 * (a * b) * (f x * g x) ≤ a ^ 2 * (g x * g x) + b ^ 2 * (f x * f x) := by
      have h2 := nat_two_mul_le_sq_add_sq (a * g x) (b * f x)
      have hL : 2 * (a * g x) * (b * f x) = 2 * (a * b) * (f x * g x) := by ac_rfl
      have hR1 : (a * g x) ^ 2 = a ^ 2 * (g x * g x) := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
      have hR2 : (b * f x) ^ 2 = b ^ 2 * (f x * f x) := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
      rw [hL, hR1, hR2] at h2
      exact h2
    omega

/-- Exact Discrete Cauchy-Schwarz Inequality for arbitrary Nat-valued functions on any list:
    (sum f*g)^2 <= (sum f^2) * (sum g^2). -/
theorem discrete_cauchy_schwarz {α : Type} (xs : List α) (f g : α → Nat) :
    (sumProd xs f g) ^ 2 ≤ sumProd xs f f * sumProd xs g g := by
  induction xs with
  | nil => simp [sumProd]
  | cons x rest ih =>
    simp only [sumProd]
    rw [nat_add_sq]
    have hdiag : (f x * g x) ^ 2 = (f x * f x) * (g x * g x) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
    have hcross := cauchy_cross_step rest f g (f x) (g x)
    have hsq1 : (f x) ^ 2 = f x * f x := by simp [Nat.pow_succ, Nat.pow_zero]
    have hsq2 : (g x) ^ 2 = g x * g x := by simp [Nat.pow_succ, Nat.pow_zero]
    rw [hsq1, hsq2] at hcross
    have hR : (f x * f x + sumProd rest f f) * (g x * g x + sumProd rest g g) =
        (f x * f x) * (g x * g x) +
        ((f x * f x) * sumProd rest g g + (g x * g x) * sumProd rest f f) +
        sumProd rest f f * sumProd rest g g := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have hc : sumProd rest f f * (g x * g x) = (g x * g x) * sumProd rest f f :=
        Nat.mul_comm _ _
      omega
    rw [hR, hdiag]
    omega

/-- Helper identities linking `sumProd` to `sumList`, `sumSq`, `sumPow 4`, and `length`. -/
theorem sumProd_id_one (xs : List Nat) : sumProd xs (fun t => t) (fun _ => 1) = sumList xs := by
  induction xs with
  | nil => rfl
  | cons u us ih => simp [sumProd, sumList, ih]

theorem sumProd_id_id (xs : List Nat) : sumProd xs (fun t => t) (fun t => t) = sumSq xs := by
  induction xs with
  | nil => rfl
  | cons u us ih =>
    rw [sumProd, sumSq_cons, ih]
    simp [Nat.pow_succ, Nat.pow_zero]

theorem sumProd_one_one {α : Type} (xs : List α) : sumProd xs (fun _ => 1) (fun _ => 1) = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ us ih => simp [sumProd, List.length_cons, ih]; omega

theorem sumProd_sq_one (xs : List Nat) : sumProd xs (fun d => d ^ 2) (fun _ => 1) = sumSq xs := by
  induction xs with
  | nil => rfl
  | cons u us ih => simp [sumProd, sumSq_cons, ih]

theorem sumProd_sq_sq (xs : List Nat) : sumProd xs (fun d => d ^ 2) (fun d => d ^ 2) = sumPow xs 4 := by
  induction xs with
  | nil => rfl
  | cons u us ih =>
    rw [sumProd, sumPow_cons, ih]
    have h4 : u ^ 2 * u ^ 2 = u ^ 4 := by rw [← Nat.pow_add]
    rw [h4]

/-- Basic Cauchy-Schwarz for 1st vs 2nd moment: (sum xs)^2 <= len * sumSq xs. -/
theorem sumList_sq_le_len_mul_sumSq (xs : List Nat) :
    (sumList xs) ^ 2 ≤ xs.length * sumSq xs := by
  have h := discrete_cauchy_schwarz xs (fun t => t) (fun _ => 1)
  rw [sumProd_id_one, sumProd_id_id, sumProd_one_one, Nat.mul_comm] at h
  exact h

/-- Helper: 2 * x * sumList zs <= zs.length * x^2 + sumSq zs. -/
theorem cross_le_sumSq (x : Nat) (zs : List Nat) :
    2 * x * sumList zs ≤ zs.length * x ^ 2 + sumSq zs := by
  induction zs with
  | nil => simp [sumList, sumSq_nil]
  | cons z zt ih =>
    rw [sumList, sumSq_cons, List.length_cons, Nat.mul_add, Nat.add_mul, Nat.one_mul]
    have h2 := nat_two_mul_le_sq_add_sq x z
    omega

/-- Strict version when some y in zs satisfies x != y. -/
theorem cross_lt_sumSq (x y : Nat) (zs : List Nat) (hy : y ∈ zs) (hxy : x ≠ y) :
    2 * x * sumList zs < zs.length * x ^ 2 + sumSq zs := by
  induction zs with
  | nil => exact absurd hy List.not_mem_nil
  | cons z zt ih =>
    rw [sumList, sumSq_cons, List.length_cons, Nat.mul_add, Nat.add_mul, Nat.one_mul]
    rcases List.mem_cons.1 hy with rfl | hyt
    · have h2 := nat_two_mul_lt_sq_add_sq hxy
      have hr := cross_le_sumSq x zt
      omega
    · have h2 := nat_two_mul_le_sq_add_sq x z
      have hr := ih hyt
      omega

/-- Strict Cauchy-Schwarz whenever two elements in xs are distinct:
    (sum xs)^2 < len * sumSq xs. -/
theorem sumSq_strict_of_distinct (xs : List Nat) (a b : Nat)
    (ha : a ∈ xs) (hb : b ∈ xs) (hne : a ≠ b) :
    (sumList xs) ^ 2 < xs.length * sumSq xs := by
  induction xs with
  | nil => exact absurd ha List.not_mem_nil
  | cons x rest ih =>
    rw [sumList, sumSq_cons, List.length_cons]
    have hcs_rest := sumList_sq_le_len_mul_sumSq rest
    have hL : (x + sumList rest) ^ 2 = x ^ 2 + 2 * x * sumList rest + (sumList rest) ^ 2 :=
      nat_add_sq x (sumList rest)
    have hR : (rest.length + 1) * (x ^ 2 + sumSq rest) =
        x ^ 2 + (rest.length * x ^ 2 + sumSq rest) + rest.length * sumSq rest := by
      rw [Nat.add_mul, Nat.mul_add, Nat.one_mul]
      omega
    rw [hL, hR]
    rcases List.mem_cons.1 ha with rfl | ha_rest
    · rcases List.mem_cons.1 hb with rfl | hb_rest
      · exact absurd rfl hne
      · have hlt := cross_lt_sumSq _ b rest hb_rest hne
        omega
    · rcases List.mem_cons.1 hb with rfl | hb_rest
      · have hlt := cross_lt_sumSq _ a rest ha_rest hne.symm
        omega
      · have hlt := ih ha_rest hb_rest
        have hle := cross_le_sumSq x rest
        omega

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
  | nil => simp [sumSq_nil]
  | cons d rest ih =>
    rw [List.length_cons, sumSq_cons, Nat.add_mul, Nat.one_mul]
    have hd : m ^ 2 ≤ d ^ 2 := nat_pow_le_pow_left (hfloor d (List.mem_cons_self ..)) 2
    have hr := ih (fun x hx => hfloor x (List.mem_cons_of_mem d hx))
    omega

/-- HEADLINE THEOREM 16 (Local Obstruction Lower Jaw for All Spectral Powers k >= 2):
    If every d_i >= m, then sum d_i^k >= (sum d_i^2) * m^(k - 2). -/
theorem forcing_lower_local_floor (ds : List Nat) (m k : Nat)
    (hk : k ≥ 2) (hfloor : ∀ d, d ∈ ds → d ≥ m) :
    sumSq ds * m ^ (k - 2) ≤ sumPow ds k := by
  induction ds with
  | nil => simp [sumSq_nil, sumPow_nil]
  | cons d rest ih =>
    rw [sumSq_cons, sumPow_cons, Nat.add_mul]
    have hd_ge : d ≥ m := hfloor d (List.mem_cons_self ..)
    have hpow_split : d ^ k = d ^ 2 * d ^ (k - 2) := by
      have hk_eq : 2 + (k - 2) = k := by omega
      rw [← Nat.pow_add, hk_eq]
    have hterm : d ^ 2 * m ^ (k - 2) ≤ d ^ k := by
      rw [hpow_split]
      exact Nat.mul_le_mul_left (d ^ 2) (nat_pow_le_pow_left hd_ge (k - 2))
    have hrest := ih (fun x hx => hfloor x (List.mem_cons_of_mem d hx))
    omega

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
  induction rest with
  | nil => simp [sumSq_nil, sumPow_nil, sumList]
  | cons x xs ih =>
    rw [sumSq_cons, sumPow_cons, sumList, Nat.mul_add, Nat.mul_add, Nat.mul_add]
    have hpair : 2 * d ^ 2 * x ^ 2 ≤ d * x ^ 3 + d ^ 3 * x := by
      have h2 := nat_two_mul_le_sq_add_sq d x
      have hmul := Nat.mul_le_mul_left (d * x) h2
      have hL : d * x * (2 * d * x) = 2 * d ^ 2 * x ^ 2 := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
      have hR : d * x * (d ^ 2 + x ^ 2) = d * x ^ 3 + d ^ 3 * x := by
        rw [Nat.mul_add]
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
        have t1 : d * x * (d * d) = d * d * d * x := by ac_rfl
        have t2 : d * x * (x * x) = d * (x * x * x) := by ac_rfl
        rw [t1, t2, Nat.add_comm]
      rw [hL, hR] at hmul
      exact hmul
    omega

/-- HEADLINE THEOREM 18 (Class-Compression Lower Jaw for gamma = 3 in Exact Nat):
    G^3 <= r * (sum d_i^3)^2 unconditionally (exact polynomial Holder bound). -/
theorem forcing_lower_class_compression_p3 (ds : List Nat) :
    (sumSq ds) ^ 3 ≤ ds.length * (sumPow ds 3) ^ 2 := by
  have h_holder23 : (sumSq ds) ^ 2 ≤ sumList ds * sumPow ds 3 := by
    induction ds with
    | nil => simp [sumSq_nil, sumPow_nil, sumList]
    | cons d rest ih =>
      rw [sumSq_cons, sumPow_cons, sumList, nat_add_sq]
      have hdiag : (d ^ 2) ^ 2 = d * d ^ 3 := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
      have hcross := holder23_cross d rest
      have hR : (d + sumList rest) * (d ^ 3 + sumPow rest 3) =
          d * d ^ 3 + (d * sumPow rest 3 + d ^ 3 * sumList rest) + sumList rest * sumPow rest 3 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        have hc : sumList rest * d ^ 3 = d ^ 3 * sumList rest := Nat.mul_comm _ _
        omega
      rw [hR, hdiag]
      omega
  have h_cs12 := sumList_sq_le_len_mul_sumSq ds
  cases hG : sumSq ds with
  | zero => simp
  | succ g =>
    have hpos : g + 1 > 0 := Nat.succ_pos g
    have h4 : (sumSq ds) ^ 4 ≤ ds.length * (sumPow ds 3) ^ 2 * sumSq ds := by
      calc
        (sumSq ds) ^ 4 = ((sumSq ds) ^ 2) ^ 2 := by
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
        _ ≤ (sumList ds * sumPow ds 3) ^ 2 := nat_pow_le_pow_left h_holder23 2
        _ = (sumList ds) ^ 2 * (sumPow ds 3) ^ 2 := by
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
        _ ≤ (ds.length * sumSq ds) * (sumPow ds 3) ^ 2 := Nat.mul_le_mul_right _ h_cs12
        _ = ds.length * (sumPow ds 3) ^ 2 * sumSq ds := by ac_rfl
    have hpow4 : (sumSq ds) ^ 4 = (sumSq ds) ^ 3 * sumSq ds := by rw [Nat.pow_succ]
    rw [hpow4, hG] at h4
    exact Nat.le_of_mul_le_mul_right h4 hpos

/-- Helper: sum of squares of nonnegative integers <= square of their sum. -/
theorem sumSq_le_sq_sumList (xs : List Nat) : sumSq xs ≤ (sumList xs) ^ 2 := by
  induction xs with
  | nil => simp [sumSq_nil, sumList]
  | cons x rest ih =>
    rw [sumSq_cons, sumList, nat_add_sq]
    omega

/-- Helper 1 for Simplex Upper Bound: sum(d^2 - m^2) + r*m^2 = sumSq. -/
theorem excess_sumList_eq (ls : List Nat) (m : Nat) (hl : ∀ d, d ∈ ls → d ≥ m) :
    sumList (ls.map (fun d => d ^ 2 - m ^ 2)) + ls.length * m ^ 2 = sumSq ls := by
  induction ls with
  | nil => simp [sumList, sumSq_nil]
  | cons u us ih =>
    rw [List.map_cons, sumList, List.length_cons, sumSq_cons, Nat.add_mul, Nat.one_mul]
    have hu : m ^ 2 ≤ u ^ 2 := nat_pow_le_pow_left (hl u (List.mem_cons_self ..)) 2
    have hr := ih (fun z hz => hl z (List.mem_cons_of_mem u hz))
    omega

/-- Helper 2 for Simplex Upper Bound: exact quartic expansion in shifted coordinates. -/
theorem excess_sumPow4_eq (ls : List Nat) (m : Nat) (hl : ∀ d, d ∈ ls → d ≥ m) :
    sumPow ls 4 =
      sumSq (ls.map (fun d => d ^ 2 - m ^ 2)) +
      2 * m ^ 2 * sumList (ls.map (fun d => d ^ 2 - m ^ 2)) +
      ls.length * m ^ 4 := by
  induction ls with
  | nil => simp [sumPow_nil, sumSq_nil, sumList]
  | cons u us ih =>
    rw [List.map_cons, sumPow_cons, sumSq_cons, sumList, List.length_cons,
        Nat.mul_add, Nat.add_mul, Nat.one_mul]
    have hu : m ^ 2 ≤ u ^ 2 := nat_pow_le_pow_left (hl u (List.mem_cons_self ..)) 2
    have hterm : u ^ 4 = (u ^ 2 - m ^ 2) ^ 2 + 2 * m ^ 2 * (u ^ 2 - m ^ 2) + m ^ 4 := by
      have hdecomp : (u ^ 2 - m ^ 2) + m ^ 2 = u ^ 2 := Nat.sub_add_cancel hu
      have hsq : (u ^ 2) ^ 2 = u ^ 4 := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
      have hm4 : (m ^ 2) ^ 2 = m ^ 4 := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
      calc
        u ^ 4 = (u ^ 2) ^ 2 := hsq.symm
        _ = ((u ^ 2 - m ^ 2) + m ^ 2) ^ 2 := congrArg (· ^ 2) hdecomp.symm
        _ = (u ^ 2 - m ^ 2) ^ 2 + 2 * (u ^ 2 - m ^ 2) * m ^ 2 + (m ^ 2) ^ 2 := nat_add_sq _ _
        _ = (u ^ 2 - m ^ 2) ^ 2 + 2 * m ^ 2 * (u ^ 2 - m ^ 2) + m ^ 4 := by
          rw [hm4]
          have hc : 2 * (u ^ 2 - m ^ 2) * m ^ 2 = 2 * m ^ 2 * (u ^ 2 - m ^ 2) := by ac_rfl
          rw [hc]
    have hr := ih (fun z hz => hl z (List.mem_cons_of_mem u hz))
    omega

/-- HEADLINE THEOREM 19 (Global Conservation Simplex Extreme-Point Upper Jaw for gamma = 4):
    For EVERY nonempty projective degree list ds of length r >= 1 with all d_i >= m
    and Plancherel conservation sum d_i^2 = G, the 4th-moment spectral tensor price obeys:
        sum_{i=1}^r d_i^4 <= (G - (r - 1) * m^2)^2 + (r - 1) * m^4. -/
theorem forcing_upper_simplex_p4 (d0 : Nat) (rest : List Nat) (m : Nat)
    (hfloor : ∀ d, d ∈ d0 :: rest → d ≥ m) :
    sumPow (d0 :: rest) 4 ≤
      (sumSq (d0 :: rest) - rest.length * m ^ 2) ^ 2 + rest.length * m ^ 4 := by
  let ds := d0 :: rest
  let xs : List Nat := ds.map (fun d => d ^ 2 - m ^ 2)
  have h1 : sumList xs + ds.length * m ^ 2 = sumSq ds := excess_sumList_eq ds m hfloor
  have h2 : sumPow ds 4 = sumSq xs + 2 * m ^ 2 * sumList xs + ds.length * m ^ 4 :=
    excess_sumPow4_eq ds m hfloor
  have hsq_le : sumSq xs ≤ (sumList xs) ^ 2 := sumSq_le_sq_sumList xs
  have hsub_eq : sumSq ds - rest.length * m ^ 2 = sumList xs + m ^ 2 := by
    have hlen : ds.length * m ^ 2 = rest.length * m ^ 2 + m ^ 2 := by
      simp only [ds, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega
  have hrhs : (sumList xs + m ^ 2) ^ 2 + rest.length * m ^ 4 =
      (sumList xs) ^ 2 + 2 * m ^ 2 * sumList xs + ds.length * m ^ 4 := by
    rw [nat_add_sq]
    have hm4 : (m ^ 2) ^ 2 = m ^ 4 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
    have hc : 2 * sumList xs * m ^ 2 = 2 * m ^ 2 * sumList xs := by ac_rfl
    have hlen : ds.length * m ^ 4 = rest.length * m ^ 4 + m ^ 4 := by
      simp only [ds, List.length_cons, Nat.add_mul, Nat.one_mul]
    rw [hm4, hc, hlen]
    omega
  change sumPow ds 4 ≤ (sumSq ds - rest.length * m ^ 2) ^ 2 + rest.length * m ^ 4
  rw [hsub_eq, hrhs, h2]
  omega

/-- HEADLINE THEOREM 20 (Exact Central-Type Pinch Collapse at r = 1):
    When r = 1, the Lower Class-Compression Jaw, Actual Price, and Upper Simplex Jaw
    COLLIDE EXACTLY: L_2 = S_4 = U_simplex = G^2. -/
theorem forcing_pinch_collapse_r_eq_1 (d : Nat) :
    sumPow [d] 4 = (sumSq [d]) ^ 2 := by
  simp only [sumPow, sumSq, Nat.add_zero, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  ac_rfl

/-- Helpers mapping squares cleanly over lists. -/
theorem sumList_map_sq (ds : List Nat) : sumList (ds.map (fun d => d ^ 2)) = sumSq ds := by
  induction ds with
  | nil => rfl
  | cons u us ih => simp [List.map_cons, sumList, sumSq_cons, ih]

theorem sumSq_map_sq (ds : List Nat) : sumSq (ds.map (fun d => d ^ 2)) = sumPow ds 4 := by
  induction ds with
  | nil => rfl
  | cons u us ih =>
    rw [List.map_cons, sumSq_cons, sumPow_cons, ih]
    have hu4 : (u ^ 2) ^ 2 = u ^ 4 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
    rw [hu4]

/-- HEADLINE THEOREM 21 (Strict Dispersion Separation for Non-Constant Spectra):
    Whenever a projective spectrum contains two distinct degrees d1 != d2,
    Cauchy-Schwarz is STRICT: G^2 < r * sum(d_i^4). -/
theorem forcing_strict_gap_of_distinct_degs (ds : List Nat) (d1 d2 : Nat)
    (h1 : d1 ∈ ds) (h2 : d2 ∈ ds) (hne : d1 ≠ d2) :
    (sumSq ds) ^ 2 < ds.length * sumPow ds 4 := by
  have hne_sq : d1 ^ 2 ≠ d2 ^ 2 := by
    intro heq
    cases Nat.lt_or_gt_of_ne hne with
    | inl hlt =>
      have : d1 ^ 2 < d2 ^ 2 := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
        have hpos : d2 > 0 := Nat.lt_of_le_of_lt (Nat.zero_le d1) hlt
        exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left d1 (Nat.le_of_lt hlt))
                                 (Nat.mul_lt_mul_of_pos_right hlt hpos)
      omega
    | inr hgt =>
      have : d2 ^ 2 < d1 ^ 2 := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
        have hpos : d1 > 0 := Nat.lt_of_le_of_lt (Nat.zero_le d2) hgt
        exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left d2 (Nat.le_of_lt hgt))
                                 (Nat.mul_lt_mul_of_pos_right hgt hpos)
      omega
  have hstrict := sumSq_strict_of_distinct (ds.map (fun d => d ^ 2)) (d1 ^ 2) (d2 ^ 2)
    (List.mem_map_of_mem h1) (List.mem_map_of_mem h2) hne_sq
  rw [sumList_map_sq, sumSq_map_sq, List.length_map] at hstrict
  exact hstrict

/-- Helper for constant-list sums. -/
theorem sumPow_of_const (ds : List Nat) (c k : Nat) (hconst : ∀ d, d ∈ ds → d = c) :
    sumPow ds k = ds.length * c ^ k := by
  induction ds with
  | nil => simp [sumPow_nil]
  | cons d rest ih =>
    rw [sumPow_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    rw [hconst d (List.mem_cons_self ..)]
    rw [ih (fun x hx => hconst x (List.mem_cons_of_mem d hx))]
    omega

/-- HEADLINE THEOREM 22 (Exact Equidimensional Rigidity Converse):
    If all projective degrees equal a constant c, then G^2 = r * sum(d_i^4) holds with equality. -/
theorem forcing_equality_of_constant_degs (ds : List Nat) (c : Nat)
    (hconst : ∀ d, d ∈ ds → d = c) :
    (sumSq ds) ^ 2 = ds.length * sumPow ds 4 := by
  have h2 : sumSq ds = ds.length * c ^ 2 := sumPow_of_const ds c 2 hconst
  have h4 : sumPow ds 4 = ds.length * c ^ 4 := sumPow_of_const ds c 4 hconst
  rw [h2, h4]
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  ac_rfl

/-- HEADLINE THEOREM 23 (Equidimensional Rigidity Equivalence):
    (sum d_i^2)^2 = r * (sum d_i^4)  iff  all projective degrees in ds are equal! -/
theorem forcing_cauchy_equality_iff_constant (ds : List Nat) :
    (sumSq ds) ^ 2 = ds.length * sumPow ds 4 ↔ ∀ d1 d2, d1 ∈ ds → d2 ∈ ds → d1 = d2 := by
  constructor
  · intro heq d1 d2 h1 h2
    by_cases h : d1 = d2
    · exact h
    · exfalso
      have hlt := forcing_strict_gap_of_distinct_degs ds d1 d2 h1 h2 h
      omega
  · intro hall
    cases ds with
    | nil => simp [sumSq_nil, sumPow_nil]
    | cons d0 rest =>
      exact forcing_equality_of_constant_degs (d0 :: rest) d0
        (fun d hd => hall d d0 hd (List.mem_cons_self ..))

/-- HEADLINE THEOREM 24 (Zero 1D Classical Leakage Under Obstruction):
    If cocycle order m >= 2 divides every degree in ds, then 1 cannot appear in ds. -/
theorem chisel_forbids_one_dim_leakage (ds : List Nat) (m : Nat)
    (hm : m ≥ 2) (hdiv : ∀ d, d ∈ ds → m ∣ d) :
    1 ∉ ds := by
  intro h1
  have hdvd : m ∣ 1 := hdiv 1 h1
  have hle : m ≤ 1 := Nat.le_of_dvd Nat.zero_lt_one hdvd
  omega

/-- HEADLINE THEOREM 24b (Exact Algebraic Hierarchy L_1 <= L_2 <= S_4 for gamma = 4):
    Whenever r = ds.length is known and every d_i >= m, the class-compression lower bound
    L_2 = G^2 / r ALWAYS dominates the local-floor lower bound L_1 = G * m^2 (equivalently
    r * (G * m^2) <= G^2 <= r * S_4). Thus L_1 serves as the r-independent universal floor. -/
theorem forcing_lower_L2_dominates_L1_p4 (ds : List Nat) (m : Nat)
    (hfloor : ∀ d, d ∈ ds → d ≥ m) :
    ds.length * (sumSq ds * m ^ 2) ≤ (sumSq ds) ^ 2 ∧
    (sumSq ds) ^ 2 ≤ ds.length * sumPow ds 4 := by
  constructor
  · have hcc := class_count_ceiling ds m hfloor
    have hmul := Nat.mul_le_mul_left (sumSq ds) hcc
    have hL : sumSq ds * (ds.length * m ^ 2) = ds.length * (sumSq ds * m ^ 2) := by ac_rfl
    have hR : sumSq ds * sumSq ds = (sumSq ds) ^ 2 := by simp [Nat.pow_succ, Nat.pow_zero]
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
