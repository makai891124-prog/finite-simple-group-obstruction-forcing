/-!
# Module 0 (`ZeroAxiomCore.lean`): Pure Martin-Löf Type-Theoretic Zero-Axiom Micro-Kernel

Provides constructive, zero-axiom (`does not depend on any axioms` — zero `propext`,
zero `Quot.sound`, zero `Classical.choice`, zero custom axioms, zero `sorry`,
zero `native_decide`) foundations for the entire COTG Lean 4.36.0 suite:
  1. Constructive `Nat` ring/semiring, truncated subtraction, division, mod-2, divisibility,
     strong induction, and reflective AC normalizers (`nat_add_ac_eq`, `nat_mul_ac_eq`).
  2. Constructive `Int` commutative ring, `Int.pow` (`int_pow_succ` for all `z : Int, n : Nat`),
     `Int.ofNat` casts, and `Int.NonNeg` linear-order algebra.
  3. Constructive `MPolyZ` multivariate polynomial normalizer over `Int` (`mpoly_eq` and
     `nat_mpoly_eq`), proving polynomial identities of arbitrary degree and arity by
     verified kernel reduction (`rfl`) with zero axioms.
  4. Constructive `List`, `Option`, and `Decidable` (`ite`/`dite`) helpers replacing `Init`
     lemmas whose standard-library proofs invoked `simp`/`propext`.
-/

namespace COTG

-- =========================================================================
-- 1. Zero-Axiom `ite` / `dite` & `List` Structural Helpers
-- =========================================================================

theorem ite_pos_clean {α : Type u} {P : Prop} [d : Decidable P] (h : P) (a b : α) :
    @ite α P d a b = a := by
  cases d with
  | isTrue _ => rfl
  | isFalse hn => exact False.elim (hn h)

theorem ite_neg_clean {α : Type u} {P : Prop} [d : Decidable P] (h : ¬ P) (a b : α) :
    @ite α P d a b = b := by
  cases d with
  | isTrue hp => exact False.elim (h hp)
  | isFalse _ => rfl

theorem dite_pos_clean {α : Type u} {P : Prop} [d : Decidable P] (h : P)
    (t : P → α) (e : ¬ P → α) : @dite α P d t e = t h := by
  cases d with
  | isTrue hp => rfl
  | isFalse hn => exact False.elim (hn h)

theorem dite_neg_clean {α : Type u} {P : Prop} [d : Decidable P] (h : ¬ P)
    (t : P → α) (e : ¬ P → α) : @dite α P d t e = e h := by
  cases d with
  | isTrue hp => exact False.elim (h hp)
  | isFalse hn => rfl

/-- Zero-axiom drop-in replacement for `List.getD` (which in `Init` depends on `[propext]`). -/
def listGetD {α : Type u} : List α → Nat → α → α
  | [], _, d => d
  | x :: _, 0, _ => x
  | _ :: xs, i + 1, d => listGetD xs i d

/-- Pointwise congruence for `List.foldl` without `funext` (`Quot.sound`). -/
theorem foldl_congr {α : Type u} {β : Type v} (f g : β → α → β)
    (hfg : ∀ b a, f b a = g b a) :
    ∀ (xs : List α) (init : β), xs.foldl f init = xs.foldl g init
  | [], _ => rfl
  | x :: xs, init => by
    dsimp only [List.foldl]
    rw [hfg init x]
    exact foldl_congr f g hfg xs (g init x)

theorem list_length_map {α : Type u} {β : Type v} (f : α → β) :
    ∀ (xs : List α), (xs.map f).length = xs.length
  | [] => rfl
  | _ :: xs => congrArg Nat.succ (list_length_map f xs)

theorem list_mem_cons {α : Type u} {u x : α} {xs : List α} (h : u ∈ x :: xs) :
    u = x ∨ u ∈ xs := by
  cases h with
  | head _ => exact Or.inl rfl
  | tail _ hrest => exact Or.inr hrest

theorem list_mem_singleton {α : Type u} {u x : α} (h : u ∈ [x]) : u = x := by
  cases h with
  | head _ => rfl
  | tail _ hnil => cases hnil

theorem list_append_eq_nil {α : Type u} :
    ∀ {A B : List α}, A ++ B = [] → A = [] ∧ B = []
  | [], _, h => ⟨rfl, h⟩
  | _ :: _, _, h => nomatch h

theorem list_mem_append_left {α : Type u} {A : List α} (B : List α) {u : α} :
    u ∈ A → u ∈ A ++ B := by
  induction A with
  | nil => intro h; cases h
  | cons a as ih =>
    intro h
    cases h with
    | head _ => exact .head _
    | tail _ ht => exact .tail _ (ih ht)

theorem list_mem_append_right {α : Type u} (A : List α) {B : List α} {u : α}
    (h : u ∈ B) : u ∈ A ++ B := by
  induction A with
  | nil => exact h
  | cons _ _ ih => exact .tail _ ih

theorem list_mem_append {α : Type u} :
    ∀ {A B : List α} {u : α}, u ∈ A ++ B → u ∈ A ∨ u ∈ B
  | [], _, _, h => Or.inr h
  | _ :: _, _, _, .head _ => Or.inl (.head _)
  | _ :: as, B, u, .tail _ ht =>
    match @list_mem_append α as B u ht with
    | Or.inl hA => Or.inl (.tail _ hA)
    | Or.inr hB => Or.inr hB

theorem list_mem_map_of_mem {α : Type u} {β : Type v} (f : α → β) :
    ∀ {xs : List α} {x : α}, x ∈ xs → f x ∈ xs.map f
  | _ :: _, _, .head _ => .head _
  | _ :: _, _, .tail _ ht => .tail _ (list_mem_map_of_mem f ht)

theorem list_mem_map_inv {α : Type u} {β : Type v} (f : α → β) :
    ∀ {xs : List α} {y : β}, y ∈ xs.map f → ∃ x, x ∈ xs ∧ f x = y
  | [], _, h => nomatch h
  | x :: _, _, .head _ => ⟨x, .head _, rfl⟩
  | _ :: xs, _, .tail _ ht =>
    let ⟨z, hz, hfz⟩ := list_mem_map_inv f ht
    ⟨z, .tail _ hz, hfz⟩

theorem list_mem_filter_of_mem {α : Type u} (p : α → Bool) :
    ∀ {xs : List α} {x : α}, x ∈ xs → p x = true → x ∈ xs.filter p
  | [], _, h, _ => nomatch h
  | y :: _, _, .head _, hp => by dsimp only [List.filter]; rw [hp]; exact .head _
  | y :: ys, x, .tail _ ht, hp => by
    dsimp only [List.filter]
    cases p y with
    | true => exact .tail _ (list_mem_filter_of_mem p ht hp)
    | false => exact list_mem_filter_of_mem p ht hp

theorem list_any_eq_true {α : Type u} (p : α → Bool) :
    ∀ {xs : List α}, (xs.any p = true) ↔ (∃ x, x ∈ xs ∧ p x = true)
  | [] => ⟨fun h => Bool.noConfusion h, fun ⟨_, hm, _⟩ => nomatch hm⟩
  | x :: xs => by
    dsimp only [List.any]
    constructor
    · intro h
      cases hpx : p x with
      | true => exact ⟨x, .head _, hpx⟩
      | false =>
        rw [hpx] at h
        rcases (list_any_eq_true p).1 h with ⟨z, hz, hpz⟩
        exact ⟨z, .tail _ hz, hpz⟩
    · rintro ⟨z, hz, hpz⟩
      cases hz with
      | head _ => rw [hpz]; rfl
      | tail _ ht =>
        have hrest : xs.any p = true := (list_any_eq_true p).2 ⟨z, ht, hpz⟩
        cases p x <;> rw [hrest] <;> rfl

-- =========================================================================
-- 2. Zero-Axiom `Nat` Arithmetic, Order, Division & Mod-2
-- =========================================================================

theorem nat_mul_assoc : ∀ a b c : Nat, (a * b) * c = a * (b * c)
  | _, _, 0 => rfl
  | a, b, c + 1 =>
    calc (a * b) * (c + 1)
      _ = (a * b) * c + a * b := rfl
      _ = a * (b * c) + a * b := by rw [nat_mul_assoc a b c]
      _ = a * (b * c + b) := (Nat.mul_add a (b * c) b).symm
      _ = a * (b * (c + 1)) := rfl

theorem nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add c a b, Nat.mul_comm c a, Nat.mul_comm c b]

theorem nat_zero_mul : ∀ a : Nat, 0 * a = 0
  | 0 => rfl
  | a + 1 => by change 0 * a + 0 = 0; rw [nat_zero_mul a]

theorem nat_one_mul : ∀ a : Nat, 1 * a = a
  | 0 => rfl
  | a + 1 => congrArg Nat.succ (nat_one_mul a)

theorem nat_mul_one : ∀ a : Nat, a * 1 = a
  | 0 => rfl
  | a + 1 => by rw [Nat.mul_comm (a + 1) 1, nat_one_mul]

theorem nat_two_mul (k : Nat) : 2 * k = k + k := by
  change (1 + 1) * k = k + k
  rw [nat_add_mul, nat_one_mul]

theorem nat_pow_add (a m : Nat) : ∀ n : Nat, a ^ (m + n) = a ^ m * a ^ n
  | 0 => by change a ^ m = a ^ m * 1; rw [nat_mul_one]
  | n + 1 => by
    change a ^ (m + n) * a = a ^ m * (a ^ n * a)
    rw [nat_pow_add a m n, nat_mul_assoc]

theorem nat_mul_pow (c x : Nat) : ∀ n : Nat, (c * x) ^ n = c ^ n * x ^ n
  | 0 => rfl
  | n + 1 => by
    change (c * x) ^ n * (c * x) = (c ^ n * c) * (x ^ n * x)
    rw [nat_mul_pow c x n, nat_mul_assoc (c ^ n) (x ^ n) (c * x),
        ← nat_mul_assoc (x ^ n) c x, Nat.mul_comm (x ^ n) c,
        nat_mul_assoc c (x ^ n) x, ← nat_mul_assoc (c ^ n) c (x ^ n * x)]

theorem nat_zero_sub : ∀ n : Nat, 0 - n = 0
  | 0 => rfl
  | n + 1 => by change (0 - n).pred = 0; rw [nat_zero_sub n]; rfl

theorem nat_succ_sub_succ (a : Nat) : ∀ b : Nat, (a + 1) - (b + 1) = a - b
  | 0 => rfl
  | b + 1 => by change ((a + 1) - (b + 1)).pred = (a - b).pred; rw [nat_succ_sub_succ a b]

theorem nat_sub_self : ∀ n : Nat, n - n = 0
  | 0 => rfl
  | n + 1 => by rw [nat_succ_sub_succ n n, nat_sub_self n]

theorem nat_add_sub_cancel_left : ∀ (a b : Nat), (a + b) - a = b
  | 0, b => by rw [Nat.zero_add]; rfl
  | a + 1, b => by rw [Nat.succ_add, nat_succ_sub_succ, nat_add_sub_cancel_left a b]

theorem nat_add_sub_cancel_right (a b : Nat) : (a + b) - b = a := by
  rw [Nat.add_comm a b, nat_add_sub_cancel_left]

theorem nat_add_left_cancel : ∀ {a b c : Nat}, a + b = a + c → b = c
  | 0, _, _, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | _ + 1, _, _, h => by
    rw [Nat.succ_add, Nat.succ_add] at h
    exact nat_add_left_cancel (Nat.succ.inj h)

theorem nat_add_right_cancel {a b c : Nat} (h : a + c = b + c) : a = b := by
  rw [Nat.add_comm a c, Nat.add_comm b c] at h
  exact nat_add_left_cancel h

theorem nat_le_zero_eq {n : Nat} (h : n ≤ 0) : n = 0 :=
  @Nat.le.rec n (fun m _ => m = 0 → n = 0) (fun h0 => h0)
    (fun {_} _ _ hk1 => Nat.noConfusion hk1) 0 h rfl

theorem nat_not_lt_zero (k : Nat) (h : k < 0) : False :=
  Nat.noConfusion (nat_le_zero_eq h)

theorem nat_lt_irrefl : ∀ n : Nat, ¬ (n < n)
  | 0, h => nat_not_lt_zero 0 h
  | n + 1, h => nat_lt_irrefl n (Nat.pred_le_pred h)

theorem nat_le_add_right (n : Nat) : ∀ t : Nat, n ≤ n + t
  | 0 => Nat.le_refl n
  | t + 1 => Nat.le_trans (nat_le_add_right n t) (Nat.le_succ (n + t))

theorem nat_le_add_left (n m : Nat) : n ≤ m + n := by
  rw [Nat.add_comm m n]; exact nat_le_add_right n m

theorem nat_add_le_add_left {b c : Nat} (h : b ≤ c) : ∀ a : Nat, a + b ≤ a + c
  | 0 => by rw [Nat.zero_add, Nat.zero_add]; exact h
  | a + 1 => by rw [Nat.succ_add, Nat.succ_add]; exact Nat.succ_le_succ (nat_add_le_add_left h a)

theorem nat_add_le_add_right {a b : Nat} (h : a ≤ b) (c : Nat) : a + c ≤ b + c := by
  rw [Nat.add_comm a c, Nat.add_comm b c]; exact nat_add_le_add_left h c

theorem nat_add_le_add {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Nat.le_trans (nat_add_le_add_right h1 c) (nat_add_le_add_left h2 b)

theorem nat_add_lt_add_left {b c : Nat} (h : b < c) (a : Nat) : a + b < a + c := by
  change (a + b) + 1 ≤ a + c
  have h1 : a + (b + 1) ≤ a + c := nat_add_le_add_left h a
  exact h1

theorem nat_add_lt_add_of_lt_of_le {a b c d : Nat} (h1 : a < b) (h2 : c ≤ d) :
    a + c < b + d := by
  change (a + c) + 1 ≤ b + d
  have ha : (a + 1) + c ≤ b + d := nat_add_le_add h1 h2
  rw [Nat.add_assoc a 1 c, Nat.add_comm 1 c, ← Nat.add_assoc a c 1] at ha
  exact ha

theorem nat_add_lt_add_of_le_of_lt {a b c d : Nat} (h1 : a ≤ b) (h2 : c < d) :
    a + c < b + d := by
  rw [Nat.add_comm a c, Nat.add_comm b d]
  exact nat_add_lt_add_of_lt_of_le h2 h1

theorem nat_le_of_add_le_add_left : ∀ {a b c : Nat}, a + b ≤ a + c → b ≤ c
  | 0, _, _, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | _ + 1, _, _, h => by
    rw [Nat.succ_add, Nat.succ_add] at h
    exact nat_le_of_add_le_add_left (Nat.pred_le_pred h)

theorem nat_le_of_add_le_add_right {a b c : Nat} (h : b + a ≤ c + a) : b ≤ c := by
  rw [Nat.add_comm b a, Nat.add_comm c a] at h
  exact nat_le_of_add_le_add_left h

theorem nat_sub_add_cancel : ∀ {a b : Nat}, b ≤ a → (a - b) + b = a
  | _, 0, _ => rfl
  | 0, _ + 1, h => False.elim (nat_not_lt_zero _ h)
  | a + 1, b + 1, h => by
    rw [nat_succ_sub_succ a b]
    exact congrArg Nat.succ (nat_sub_add_cancel (Nat.pred_le_pred h))

theorem nat_le_of_dvd {m d : Nat} (hd : 0 < d) (h : m ∣ d) : m ≤ d := by
  rcases h with ⟨k, hk⟩
  cases k with
  | zero => rw [hk] at hd; exact False.elim (nat_not_lt_zero 0 hd)
  | succ k' =>
    have h1 : m ≤ m * k' + m := nat_le_add_left m (m * k')
    have h2 : m * (k' + 1) = m * k' + m := rfl
    rw [hk, h2]; exact h1

theorem nat_dichotomy_add : ∀ b a : Nat, (∃ t, a = b + t) ∨ (∃ t, b = a + (t + 1))
  | 0, a => Or.inl ⟨a, (Nat.zero_add a).symm⟩
  | b + 1, 0 => Or.inr ⟨b, (Nat.zero_add (b + 1)).symm⟩
  | b + 1, a + 1 =>
    match nat_dichotomy_add b a with
    | Or.inl ⟨t, ht⟩ => Or.inl ⟨t, by rw [ht, Nat.succ_add]⟩
    | Or.inr ⟨t, ht⟩ => Or.inr ⟨t, by rw [ht, Nat.succ_add]⟩

theorem nat_trichotomy : ∀ a b : Nat, a < b ∨ a = b ∨ b < a
  | 0, 0 => Or.inr (Or.inl rfl)
  | 0, b + 1 => Or.inl (Nat.zero_lt_succ b)
  | a + 1, 0 => Or.inr (Or.inr (Nat.zero_lt_succ a))
  | a + 1, b + 1 =>
    match nat_trichotomy a b with
    | Or.inl h => Or.inl (Nat.succ_le_succ h)
    | Or.inr (Or.inl h) => Or.inr (Or.inl (congrArg Nat.succ h))
    | Or.inr (Or.inr h) => Or.inr (Or.inr (Nat.succ_le_succ h))

theorem nat_even_or_odd : ∀ n : Nat, (∃ k, n = 2 * k) ∨ (∃ k, n = 2 * k + 1)
  | 0 => Or.inl ⟨0, rfl⟩
  | n + 1 =>
    match nat_even_or_odd n with
    | Or.inl ⟨k, hk⟩ => Or.inr ⟨k, congrArg Nat.succ hk⟩
    | Or.inr ⟨k, hk⟩ => Or.inl ⟨k + 1, by rw [hk]; rfl⟩

theorem nat_mul_two_cancel {a b : Nat} (h : 2 * a = 2 * b) : a = b := by
  rw [nat_two_mul, nat_two_mul] at h
  revert b
  induction a with
  | zero =>
    intro b hb
    cases b with
    | zero => rfl
    | succ _ => exact Nat.noConfusion hb
  | succ a' ih =>
    intro b hb
    cases b with
    | zero => exact Nat.noConfusion hb
    | succ b' =>
      rw [Nat.succ_add, Nat.succ_add] at hb
      exact congrArg Nat.succ (ih (Nat.succ.inj (Nat.succ.inj hb)))

theorem nat_even_ne_odd : ∀ a b : Nat, 2 * a ≠ 2 * b + 1
  | 0, _, h => Nat.noConfusion h
  | a' + 1, 0, h => by
    have h2 : 2 * (a' + 1) = 2 * a' + 2 := rfl
    rw [h2] at h
    exact Nat.noConfusion (Nat.succ.inj h)
  | a' + 1, b' + 1, h => by
    have hL : 2 * (a' + 1) = (2 * a') + 2 := rfl
    have hR : 2 * (b' + 1) + 1 = (2 * b' + 1) + 2 := rfl
    rw [hL, hR] at h
    exact nat_even_ne_odd a' b' (Nat.succ.inj (Nat.succ.inj h))

theorem nat_strong_ind (P : Nat → Prop)
    (hstep : ∀ n, (∀ m, m < n → P m) → P n) (p : Nat) : P p := by
  have hfuel : ∀ fuel n, n ≤ fuel → P n := by
    intro fuel
    induction fuel with
    | zero =>
      intro n hn
      exact hstep n (fun m hm => False.elim (nat_not_lt_zero m (Nat.le_trans hm hn)))
    | succ _ ih =>
      intro n hn
      exact hstep n (fun m hm => ih m (Nat.pred_le_pred (Nat.le_trans hm hn)))
  exact hfuel p p (Nat.le_refl p)

-- Zero-Axiom `Nat.div` and `Nat.mod` via `Nat.div.go.eq_1` and `Nat.modCore.go.eq_1` (`[]`!):
private theorem nat_div_go_irrel (y : Nat) (hy : 0 < y) :
    ∀ (f1 f2 x : Nat) (h1 : x < f1) (h2 : x < f2),
      Nat.div.go y hy f1 x h1 = Nat.div.go y hy f2 x h2
  | 0, _, _, h1, _ => False.elim (nat_not_lt_zero _ h1)
  | _, 0, _, _, h2 => False.elim (nat_not_lt_zero _ h2)
  | f1 + 1, f2 + 1, x, h1, h2 => by
    rw [Nat.div.go.eq_1 y hy x f1 h1, Nat.div.go.eq_1 y hy x f2 h2]
    cases (inferInstance : Decidable (y ≤ x)) with
    | isTrue h =>
      rw [dite_pos_clean h, dite_pos_clean h]
      exact congrArg (· + 1) (nat_div_go_irrel y hy f1 f2 (x - y) _ _)
    | isFalse h =>
      rw [dite_neg_clean h, dite_neg_clean h]

theorem nat_div_step_of_pos {y : Nat} (hy : 0 < y) (x : Nat) (h : y ≤ x) :
    x / y = (x - y) / y + 1 := by
  change x.div y = (x - y).div y + 1
  rw [Nat.div.eq_1 x y, Nat.div.eq_1 (x - y) y, dite_pos_clean hy, dite_pos_clean hy,
      Nat.div.go.eq_1 y hy x x (Nat.le_refl x.succ), dite_pos_clean h]
  exact congrArg (· + 1) (nat_div_go_irrel y hy x (x - y).succ (x - y) _ _)

theorem nat_zero_div (y : Nat) : 0 / y = 0 := by
  change Nat.div 0 y = 0
  rw [Nat.div.eq_1 0 y]
  cases (inferInstance : Decidable (0 < y)) with
  | isTrue hy =>
    rw [dite_pos_clean hy, Nat.div.go.eq_1 y hy 0 0 (Nat.le_refl 1)]
    have hnot : ¬ (y ≤ 0) := fun hle => by
      rw [nat_le_zero_eq hle] at hy
      exact nat_not_lt_zero 0 hy
    rw [dite_neg_clean hnot]
  | isFalse hy =>
    rw [dite_neg_clean hy]

theorem nat_mul_div_cancel_left {k : Nat} (q : Nat) (hk : 0 < k) : (k * q) / k = q := by
  induction q with
  | zero => exact nat_zero_div k
  | succ q' ih =>
    have hmul : k * (q' + 1) = k * q' + k := rfl
    rw [hmul, nat_div_step_of_pos hk (k * q' + k) (nat_le_add_left k (k * q')),
        nat_add_sub_cancel_right (k * q') k, ih]

private theorem nat_mod_go_irrel (y : Nat) (hy : 0 < y) :
    ∀ (f1 f2 x : Nat) (h1 : x < f1) (h2 : x < f2),
      Nat.modCore.go y hy f1 x h1 = Nat.modCore.go y hy f2 x h2
  | 0, _, _, h1, _ => False.elim (nat_not_lt_zero _ h1)
  | _, 0, _, _, h2 => False.elim (nat_not_lt_zero _ h2)
  | f1 + 1, f2 + 1, x, h1, h2 => by
    rw [Nat.modCore.go.eq_1 y hy x f1 h1, Nat.modCore.go.eq_1 y hy x f2 h2]
    cases (inferInstance : Decidable (y ≤ x)) with
    | isTrue h =>
      rw [dite_pos_clean h, dite_pos_clean h]
      exact nat_mod_go_irrel y hy f1 f2 (x - y) _ _
    | isFalse h =>
      rw [dite_neg_clean h, dite_neg_clean h]

private theorem nat_mod_go_congr (y : Nat) (hy : 0 < y) (f1 f2 : Nat)
    {x1 x2 : Nat} (hx : x1 = x2) (h1 : x1 < f1) (h2 : x2 < f2) :
    Nat.modCore.go y hy f1 x1 h1 = Nat.modCore.go y hy f2 x2 h2 := by
  subst hx
  exact nat_mod_go_irrel y hy f1 f2 x1 h1 h2

theorem nat_add_two_mod_two : ∀ n : Nat, (n + 2) % 2 = n % 2
  | 0 => rfl
  | m + 1 => by
    have hy : (0 : Nat) < 2 := Nat.succ_le_succ (Nat.zero_le 1)
    have hle : 2 ≤ (m + 1) + 2 := nat_le_add_left 2 (m + 1)
    change (if 2 ≤ (m + 1) + 2 then ((m + 1) + 2).modCore 2 else (m + 1) + 2) = (m + 1) % 2
    rw [ite_pos_clean hle]
    unfold Nat.modCore
    rw [dite_pos_clean hy, Nat.modCore.go.eq_1 2 hy ((m + 1) + 2) ((m + 1) + 2) (Nat.le_refl _),
        dite_pos_clean hle]
    refine Eq.trans (nat_mod_go_congr 2 hy ((m + 1) + 2) (m + 1).succ
      (nat_add_sub_cancel_right (m + 1) 2) _ (Nat.le_refl _)) ?_
    cases (inferInstance : Decidable (2 ≤ m + 1)) with
    | isTrue hm =>
      change Nat.modCore.go 2 hy (m + 1).succ (m + 1) (Nat.le_refl _) =
             (if 2 ≤ m + 1 then (m + 1).modCore 2 else m + 1)
      rw [ite_pos_clean hm]
      unfold Nat.modCore
      rw [dite_pos_clean hy]
    | isFalse hm =>
      change Nat.modCore.go 2 hy (m + 1).succ (m + 1) (Nat.le_refl _) =
             (if 2 ≤ m + 1 then (m + 1).modCore 2 else m + 1)
      rw [ite_neg_clean hm, Nat.modCore.go.eq_1 2 hy (m + 1) (m + 1) (Nat.le_refl _),
          dite_neg_clean hm]

theorem nat_mod_two_step : ∀ n : Nat,
    (n % 2 = 0 ∧ (n + 1) % 2 = 1) ∨ (n % 2 = 1 ∧ (n + 1) % 2 = 0)
  | 0 => Or.inl ⟨rfl, rfl⟩
  | 1 => Or.inr ⟨rfl, rfl⟩
  | n + 2 => by
    have h1 := nat_add_two_mod_two n
    have h2 : ((n + 2) + 1) % 2 = (n + 1) % 2 := nat_add_two_mod_two (n + 1)
    rw [h1, h2]
    exact nat_mod_two_step n

-- Reflective AC normalizers for `Nat` addition and multiplication (`[]`!):
def natLookup (default : Nat) : List Nat → Nat → Nat
  | [], _ => default
  | a :: _, 0 => a
  | _ :: as, i + 1 => natLookup default as i

inductive NatACExpr where
  | atom : Nat → NatACExpr
  | op : NatACExpr → NatACExpr → NatACExpr

def insertNatIdx (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
    match Nat.ble x y with
    | true => x :: y :: ys
    | false => y :: insertNatIdx x ys

def mergeNatIdx : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, ys => insertNatIdx x (mergeNatIdx xs ys)

def NatACExpr.toSorted : NatACExpr → List Nat
  | .atom i => [i]
  | .op e1 e2 => mergeNatIdx e1.toSorted e2.toSorted

def NatACExpr.denoteAdd (env : List Nat) : NatACExpr → Nat
  | .atom i => natLookup 0 env i
  | .op e1 e2 => e1.denoteAdd env + e2.denoteAdd env

def natAddList (env : List Nat) : List Nat → Nat
  | [] => 0
  | i :: is => natLookup 0 env i + natAddList env is

private theorem natAddList_insert (env : List Nat) (x : Nat) :
    ∀ ys : List Nat, natAddList env (insertNatIdx x ys) = natLookup 0 env x + natAddList env ys
  | [] => rfl
  | y :: ys => by
    dsimp only [insertNatIdx]
    cases Nat.ble x y with
    | true => rfl
    | false =>
      dsimp only [natAddList]
      rw [natAddList_insert env x ys, ← Nat.add_assoc, Nat.add_comm (natLookup 0 env y), Nat.add_assoc]

private theorem natAddList_merge (env : List Nat) :
    ∀ xs ys : List Nat, natAddList env (mergeNatIdx xs ys) = natAddList env xs + natAddList env ys
  | [], ys => (Nat.zero_add _).symm
  | x :: xs, ys => by
    dsimp only [mergeNatIdx, natAddList]
    rw [natAddList_insert, natAddList_merge env xs ys, Nat.add_assoc]

private theorem natAC_denoteAdd_eq (env : List Nat) :
    ∀ e : NatACExpr, natAddList env e.toSorted = e.denoteAdd env
  | .atom _ => Nat.add_zero _
  | .op e1 e2 => by
    dsimp only [NatACExpr.toSorted, NatACExpr.denoteAdd]
    rw [natAddList_merge, natAC_denoteAdd_eq env e1, natAC_denoteAdd_eq env e2]

abbrev natEqBool : Nat → Nat → Bool := Nat.beq

theorem nat_eq_of_natEqBool : ∀ {a b : Nat}, natEqBool a b = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | _ + 1, _ + 1, h => congrArg Nat.succ (nat_eq_of_natEqBool h)

def listNatEqBool : List Nat → List Nat → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | a :: as, b :: bs =>
    match natEqBool a b with
    | true => listNatEqBool as bs
    | false => false

theorem listNat_eq_of_eqBool : ∀ {xs ys : List Nat}, listNatEqBool xs ys = true → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | a :: as, b :: bs, h => by
    dsimp only [listNatEqBool] at h
    cases hab : natEqBool a b with
    | false => rw [hab] at h; exact Bool.noConfusion h
    | true =>
      rw [hab] at h
      rw [nat_eq_of_natEqBool hab, listNat_eq_of_eqBool h]

theorem nat_add_ac_eq (env : List Nat) (e1 e2 : NatACExpr)
    (h : listNatEqBool e1.toSorted e2.toSorted = true) :
    e1.denoteAdd env = e2.denoteAdd env := by
  rw [← natAC_denoteAdd_eq env e1, ← natAC_denoteAdd_eq env e2, listNat_eq_of_eqBool h]

def NatACExpr.denoteMul (env : List Nat) : NatACExpr → Nat
  | .atom i => natLookup 1 env i
  | .op e1 e2 => e1.denoteMul env * e2.denoteMul env

def natMulList (env : List Nat) : List Nat → Nat
  | [] => 1
  | i :: is => natLookup 1 env i * natMulList env is

private theorem natMulList_insert (env : List Nat) (x : Nat) :
    ∀ ys : List Nat, natMulList env (insertNatIdx x ys) = natLookup 1 env x * natMulList env ys
  | [] => rfl
  | y :: ys => by
    dsimp only [insertNatIdx]
    cases Nat.ble x y with
    | true => rfl
    | false =>
      dsimp only [natMulList]
      rw [natMulList_insert env x ys, ← nat_mul_assoc, Nat.mul_comm (natLookup 1 env y), nat_mul_assoc]

private theorem natMulList_merge (env : List Nat) :
    ∀ xs ys : List Nat, natMulList env (mergeNatIdx xs ys) = natMulList env xs * natMulList env ys
  | [], ys => (nat_one_mul _).symm
  | x :: xs, ys => by
    dsimp only [mergeNatIdx, natMulList]
    rw [natMulList_insert, natMulList_merge env xs ys, nat_mul_assoc]

private theorem natAC_denoteMul_eq (env : List Nat) :
    ∀ e : NatACExpr, natMulList env e.toSorted = e.denoteMul env
  | .atom _ => nat_mul_one _
  | .op e1 e2 => by
    dsimp only [NatACExpr.toSorted, NatACExpr.denoteMul]
    rw [natMulList_merge, natAC_denoteMul_eq env e1, natAC_denoteMul_eq env e2]

theorem nat_mul_ac_eq (env : List Nat) (e1 e2 : NatACExpr)
    (h : listNatEqBool e1.toSorted e2.toSorted = true) :
    e1.denoteMul env = e2.denoteMul env := by
  rw [← natAC_denoteMul_eq env e1, ← natAC_denoteMul_eq env e2, listNat_eq_of_eqBool h]

-- =========================================================================
-- 3. Zero-Axiom `Int` Commutative Ring, `Int.pow` & Linear Order
-- =========================================================================

def intPos : Int → Nat
  | .ofNat n => n
  | .negSucc _ => 0

def intNeg : Int → Nat
  | .ofNat _ => 0
  | .negSucc n => n + 1

private theorem subNatNat_zero_right (n : Nat) : Int.subNatNat n 0 = Int.ofNat n := by
  unfold Int.subNatNat; rw [nat_zero_sub n]; rfl

private theorem subNatNat_zero_left (n : Nat) : Int.subNatNat 0 (n + 1) = Int.negSucc n := rfl

private theorem int_eq_subNatNat : ∀ z : Int, z = Int.subNatNat (intPos z) (intNeg z)
  | .ofNat n => (subNatNat_zero_right n).symm
  | .negSucc _ => rfl

private theorem subNatNat_succ_succ (a b : Nat) :
    Int.subNatNat (a + 1) (b + 1) = Int.subNatNat a b := by
  unfold Int.subNatNat; rw [nat_succ_sub_succ b a, nat_succ_sub_succ a b]

private theorem subNatNat_add_right : ∀ a b c : Nat,
    Int.subNatNat (a + c) (b + c) = Int.subNatNat a b
  | _, _, 0 => rfl
  | a, b, c + 1 => by
    change Int.subNatNat ((a + c) + 1) ((b + c) + 1) = Int.subNatNat a b
    rw [subNatNat_succ_succ, subNatNat_add_right a b c]

private theorem subNatNat_add_left (c a b : Nat) :
    Int.subNatNat (c + a) (c + b) = Int.subNatNat a b := by
  rw [Nat.add_comm c a, Nat.add_comm c b]; exact subNatNat_add_right a b c

private theorem subNatNat_pos (b u : Nat) : Int.subNatNat (b + u) b = Int.ofNat u := by
  have h := subNatNat_add_left b u 0
  rw [Nat.add_zero] at h
  rw [h, subNatNat_zero_right]

private theorem subNatNat_neg (a u : Nat) : Int.subNatNat a (a + (u + 1)) = Int.negSucc u := by
  have h := subNatNat_add_left a 0 (u + 1)
  rw [Nat.add_zero] at h
  rw [h, subNatNat_zero_left]

private theorem subNatNat_self (a : Nat) : Int.subNatNat a a = 0 := by
  have h := subNatNat_add_right 0 0 a
  rw [Nat.zero_add] at h
  exact h

private theorem subNatNat_eq_of_cross {a b c d : Nat} (h : a + d = c + b) :
    Int.subNatNat a b = Int.subNatNat c d := by
  calc Int.subNatNat a b
    _ = Int.subNatNat (a + d) (b + d) := (subNatNat_add_right a b d).symm
    _ = Int.subNatNat (c + b) (d + b) := by rw [h, Nat.add_comm b d]
    _ = Int.subNatNat c d := subNatNat_add_right c d b

private theorem int_negOfNat_eq_subNatNat : ∀ n : Nat, Int.negOfNat n = Int.subNatNat 0 n
  | 0 => rfl
  | _ + 1 => rfl

private theorem int_add_subNatNat (a b c d : Nat) :
    (Int.subNatNat a b) + (Int.subNatNat c d) = Int.subNatNat (a + c) (b + d) := by
  rcases nat_dichotomy_add b a with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · rw [subNatNat_pos b u]
    rcases nat_dichotomy_add d c with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · rw [subNatNat_pos d v]
      change Int.ofNat (u + v) = Int.subNatNat ((b + u) + (d + v)) (b + d)
      rw [← subNatNat_zero_right (u + v)]
      apply subNatNat_eq_of_cross
      rw [Nat.add_zero, Nat.add_assoc b u (d + v), ← Nat.add_assoc u d v,
          Nat.add_comm u d, Nat.add_assoc d u v, ← Nat.add_assoc b d (u + v),
          Nat.add_comm (b + d) (u + v)]
    · rw [subNatNat_neg c v]
      change Int.subNatNat u (v + 1) = Int.subNatNat ((b + u) + c) (b + (c + (v + 1)))
      apply subNatNat_eq_of_cross
      rw [← Nat.add_assoc b c (v + 1), Nat.add_comm u ((b + c) + (v + 1)),
          Nat.add_assoc (b + c) (v + 1) u, Nat.add_comm (v + 1) u,
          ← Nat.add_assoc (b + c) u (v + 1), Nat.add_assoc b c u,
          Nat.add_comm c u, ← Nat.add_assoc b u c]
  · rw [subNatNat_neg a u]
    rcases nat_dichotomy_add d c with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · rw [subNatNat_pos d v]
      change Int.subNatNat v (u + 1) = Int.subNatNat (a + (d + v)) ((a + (u + 1)) + d)
      apply subNatNat_eq_of_cross
      rw [Nat.add_comm (a + (u + 1)) d, ← Nat.add_assoc d a (u + 1), Nat.add_comm d a,
          Nat.add_comm v ((a + d) + (u + 1)), Nat.add_assoc (a + d) (u + 1) v,
          Nat.add_comm (u + 1) v, ← Nat.add_assoc (a + d) v (u + 1), Nat.add_assoc a d v]
    · rw [subNatNat_neg c v]
      change Int.negSucc ((u + v) + 1) = Int.subNatNat (a + c) ((a + (u + 1)) + (c + (v + 1)))
      rw [← subNatNat_zero_left ((u + v) + 1)]
      apply subNatNat_eq_of_cross
      rw [Nat.zero_add]
      calc (a + (u + 1)) + (c + (v + 1))
        _ = (a + c) + ((u + 1) + (v + 1)) := by
          rw [Nat.add_assoc a (u + 1), ← Nat.add_assoc (u + 1) c (v + 1),
              Nat.add_comm (u + 1) c, Nat.add_assoc c (u + 1) (v + 1), ← Nat.add_assoc a c]
        _ = (a + c) + (((u + v) + 1) + 1) := by
          have h1 : (u + 1) + (v + 1) = ((u + v) + 1) + 1 := by
            change ((u + 1) + v) + 1 = ((u + v) + 1) + 1
            rw [Nat.add_assoc u 1 v, Nat.add_comm 1 v, ← Nat.add_assoc u v 1]
          rw [h1]

private theorem int_neg_subNatNat (a b : Nat) : -(Int.subNatNat a b) = Int.subNatNat b a := by
  rcases nat_dichotomy_add b a with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · rw [subNatNat_pos b u]
    change Int.negOfNat u = Int.subNatNat b (b + u)
    rw [int_negOfNat_eq_subNatNat]
    have h := subNatNat_add_left b 0 u
    rw [Nat.add_zero] at h
    exact h.symm
  · rw [subNatNat_neg a u]
    change Int.ofNat (u + 1) = Int.subNatNat (a + (u + 1)) a
    rw [subNatNat_pos a (u + 1)]

private theorem int_mul_subNatNat (a b c d : Nat) :
    (Int.subNatNat a b) * (Int.subNatNat c d) = Int.subNatNat (a * c + b * d) (a * d + b * c) := by
  rcases nat_dichotomy_add b a with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · rw [subNatNat_pos b u]
    rcases nat_dichotomy_add d c with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · rw [subNatNat_pos d v]
      change Int.ofNat (u * v) = Int.subNatNat ((b + u) * (d + v) + b * d) ((b + u) * d + b * (d + v))
      rw [← subNatNat_zero_right (u * v)]
      apply subNatNat_eq_of_cross
      rw [Nat.add_zero]
      simp only [nat_add_mul, Nat.mul_add]
      rw [Nat.add_comm (u * v), Nat.add_assoc (b * d + u * d),
          Nat.add_comm (b * d) (b * v), Nat.add_assoc (b * v) (b * d) (u * v),
          Nat.add_comm (b * d) (u * v), ← Nat.add_assoc (b * v) (u * v) (b * d),
          ← Nat.add_assoc (b * d + u * d)]
    · rw [subNatNat_neg c v]
      let w := v + 1
      change Int.negOfNat (u * w) = Int.subNatNat ((b + u) * c + b * (c + w)) ((b + u) * (c + w) + b * c)
      rw [int_negOfNat_eq_subNatNat]
      apply subNatNat_eq_of_cross
      rw [Nat.zero_add]
      simp only [nat_add_mul, Nat.mul_add]
      rw [Nat.add_assoc (b * c + u * c), Nat.add_assoc (b * w) (u * w) (b * c),
          Nat.add_comm (u * w) (b * c), ← Nat.add_assoc (b * w) (b * c) (u * w),
          Nat.add_comm (b * w) (b * c), ← Nat.add_assoc (b * c + u * c)]
  · rw [subNatNat_neg a u]
    let z := u + 1
    rcases nat_dichotomy_add d c with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · rw [subNatNat_pos d v]
      change Int.negOfNat (z * v) = Int.subNatNat (a * (d + v) + (a + z) * d) (a * d + (a + z) * (d + v))
      rw [int_negOfNat_eq_subNatNat]
      apply subNatNat_eq_of_cross
      rw [Nat.zero_add]
      simp only [nat_add_mul, Nat.mul_add]
      rw [← Nat.add_assoc (a * d + z * d) (a * v) (z * v),
          ← Nat.add_assoc (a * d) ((a * d + z * d) + a * v) (z * v),
          Nat.add_comm (a * d + z * d) (a * v),
          ← Nat.add_assoc (a * d) (a * v) (a * d + z * d)]
    · rw [subNatNat_neg c v]
      let w := v + 1
      change Int.ofNat (z * w) = Int.subNatNat (a * c + (a + z) * (c + w)) (a * (c + w) + (a + z) * c)
      rw [← subNatNat_zero_right (z * w)]
      apply subNatNat_eq_of_cross
      rw [Nat.add_zero]
      simp only [nat_add_mul, Nat.mul_add]
      rw [Nat.add_comm (a * c + a * w) (a * c + z * c),
          ← Nat.add_assoc (a * c + z * c) (a * c) (a * w),
          Nat.add_comm (a * c + z * c) (a * c),
          Nat.add_assoc (a * c) (a * c + z * c) (a * w),
          Nat.add_comm (z * w),
          Nat.add_assoc (a * c) ((a * c + z * c) + a * w) (z * w),
          Nat.add_assoc (a * c + z * c) (a * w) (z * w)]

theorem int_add_comm (x y : Int) : x + y = y + x := by
  rw [int_eq_subNatNat x, int_eq_subNatNat y, int_add_subNatNat, int_add_subNatNat,
      Nat.add_comm (intPos x), Nat.add_comm (intNeg x)]

theorem int_add_assoc (x y z : Int) : (x + y) + z = x + (y + z) := by
  rw [int_eq_subNatNat x, int_eq_subNatNat y, int_eq_subNatNat z,
      int_add_subNatNat, int_add_subNatNat, int_add_subNatNat, int_add_subNatNat,
      Nat.add_assoc, Nat.add_assoc]

theorem int_zero_add (x : Int) : 0 + x = x := by
  change Int.subNatNat 0 0 + x = x
  rw [int_eq_subNatNat x, int_add_subNatNat, Nat.zero_add, Nat.zero_add, ← int_eq_subNatNat x]

theorem int_add_zero (x : Int) : x + 0 = x := by rw [int_add_comm, int_zero_add]

theorem int_add_left_neg (x : Int) : (-x) + x = 0 := by
  rw [int_eq_subNatNat x, int_neg_subNatNat, int_add_subNatNat,
      Nat.add_comm (intNeg x), subNatNat_self]

theorem int_add_right_neg (x : Int) : x + (-x) = 0 := by rw [int_add_comm, int_add_left_neg]

theorem int_mul_comm (x y : Int) : x * y = y * x := by
  rw [int_eq_subNatNat x, int_eq_subNatNat y, int_mul_subNatNat, int_mul_subNatNat,
      Nat.mul_comm (intPos x), Nat.mul_comm (intNeg x),
      Nat.mul_comm (intPos x), Nat.mul_comm (intNeg x),
      Nat.add_comm (intPos y * intNeg x)]

theorem int_mul_assoc (x y z : Int) : (x * y) * z = x * (y * z) := by
  rw [int_eq_subNatNat x, int_eq_subNatNat y, int_eq_subNatNat z,
      int_mul_subNatNat, int_mul_subNatNat, int_mul_subNatNat, int_mul_subNatNat]
  apply subNatNat_eq_of_cross
  simp only [nat_add_mul, Nat.mul_add, nat_mul_assoc]
  have h1 :
      ((intPos x * (intPos y * intPos z) + intNeg x * (intNeg y * intPos z)) +
       (intPos x * (intNeg y * intNeg z) + intNeg x * (intPos y * intNeg z))) =
      ((intPos x * (intPos y * intPos z) + intPos x * (intNeg y * intNeg z)) +
       (intNeg x * (intPos y * intNeg z) + intNeg x * (intNeg y * intPos z))) := by
    rw [Nat.add_assoc (intPos x * (intPos y * intPos z)),
        ← Nat.add_assoc (intNeg x * (intNeg y * intPos z)),
        Nat.add_comm (intNeg x * (intNeg y * intPos z)) (intPos x * (intNeg y * intNeg z)),
        Nat.add_assoc (intPos x * (intNeg y * intNeg z)),
        Nat.add_comm (intNeg x * (intNeg y * intPos z)),
        ← Nat.add_assoc (intPos x * (intPos y * intPos z))]
  have h2 :
      ((intPos x * (intPos y * intNeg z) + intNeg x * (intNeg y * intNeg z)) +
       (intPos x * (intNeg y * intPos z) + intNeg x * (intPos y * intPos z))) =
      ((intPos x * (intPos y * intNeg z) + intPos x * (intNeg y * intPos z)) +
       (intNeg x * (intPos y * intPos z) + intNeg x * (intNeg y * intNeg z))) := by
    rw [Nat.add_assoc (intPos x * (intPos y * intNeg z)),
        ← Nat.add_assoc (intNeg x * (intNeg y * intNeg z)),
        Nat.add_comm (intNeg x * (intNeg y * intNeg z)) (intPos x * (intNeg y * intPos z)),
        Nat.add_assoc (intPos x * (intNeg y * intPos z)),
        Nat.add_comm (intNeg x * (intNeg y * intNeg z)),
        ← Nat.add_assoc (intPos x * (intPos y * intNeg z))]
  rw [h1, h2]

theorem int_mul_add (x y z : Int) : x * (y + z) = x * y + x * z := by
  rw [int_eq_subNatNat x, int_eq_subNatNat y, int_eq_subNatNat z,
      int_add_subNatNat, int_mul_subNatNat, int_mul_subNatNat, int_mul_subNatNat, int_add_subNatNat]
  apply subNatNat_eq_of_cross
  simp only [Nat.mul_add]
  have h1 :
      ((intPos x * intPos y + intPos x * intPos z) + (intNeg x * intNeg y + intNeg x * intNeg z)) =
      ((intPos x * intPos y + intNeg x * intNeg y) + (intPos x * intPos z + intNeg x * intNeg z)) := by
    rw [Nat.add_assoc (intPos x * intPos y), ← Nat.add_assoc (intPos x * intPos z),
        Nat.add_comm (intPos x * intPos z) (intNeg x * intNeg y),
        Nat.add_assoc (intNeg x * intNeg y), ← Nat.add_assoc (intPos x * intPos y)]
  have h2 :
      ((intPos x * intNeg y + intPos x * intNeg z) + (intNeg x * intPos y + intNeg x * intPos z)) =
      ((intPos x * intNeg y + intNeg x * intPos y) + (intPos x * intNeg z + intNeg x * intPos z)) := by
    rw [Nat.add_assoc (intPos x * intNeg y), ← Nat.add_assoc (intPos x * intNeg z),
        Nat.add_comm (intPos x * intNeg z) (intNeg x * intPos y),
        Nat.add_assoc (intNeg x * intPos y), ← Nat.add_assoc (intPos x * intNeg y)]
  rw [h1, h2]

theorem int_add_mul (x y z : Int) : (x + y) * z = x * z + y * z := by
  rw [int_mul_comm (x + y) z, int_mul_add, int_mul_comm z x, int_mul_comm z y]

theorem int_one_mul (x : Int) : 1 * x = x := by
  change Int.subNatNat 1 0 * x = x
  rw [int_eq_subNatNat x, int_mul_subNatNat, nat_one_mul, nat_zero_mul, Nat.add_zero,
      nat_one_mul, nat_zero_mul, Nat.add_zero, ← int_eq_subNatNat x]

theorem int_mul_one (x : Int) : x * 1 = x := by rw [int_mul_comm, int_one_mul]

theorem int_zero_mul (x : Int) : 0 * x = 0 := by
  change Int.subNatNat 0 0 * x = 0
  rw [int_eq_subNatNat x, int_mul_subNatNat, nat_zero_mul, nat_zero_mul]; rfl

theorem int_mul_zero (x : Int) : x * 0 = 0 := by rw [int_mul_comm, int_zero_mul]

theorem int_neg_eq_neg_one_mul (x : Int) : -x = (-1) * x := by
  change -x = Int.subNatNat 0 1 * x
  rw [int_eq_subNatNat x, int_neg_subNatNat, int_mul_subNatNat,
      nat_zero_mul, nat_one_mul, Nat.zero_add, nat_zero_mul, nat_one_mul, Nat.zero_add]

theorem int_sub_eq_add_neg (x y : Int) : x - y = x + (-y) := rfl

theorem int_neg_add (x y : Int) : -(x + y) = (-x) + (-y) := by
  rw [int_neg_eq_neg_one_mul (x + y), int_mul_add,
      ← int_neg_eq_neg_one_mul x, ← int_neg_eq_neg_one_mul y]

theorem int_neg_neg (x : Int) : -(-x) = x := by
  rw [int_neg_eq_neg_one_mul (-x), int_neg_eq_neg_one_mul x, ← int_mul_assoc (-1) (-1) x]
  exact int_one_mul x

theorem int_neg_mul (x y : Int) : (-x) * y = -(x * y) := by
  rw [int_neg_eq_neg_one_mul x, int_mul_assoc (-1) x y, ← int_neg_eq_neg_one_mul (x * y)]

theorem int_mul_neg (x y : Int) : x * (-y) = -(x * y) := by
  rw [int_mul_comm x (-y), int_neg_mul, int_mul_comm y x]

theorem int_sub_mul (x y z : Int) : (x - y) * z = x * z - y * z := by
  change (x + -y) * z = x * z + -(y * z)
  rw [int_add_mul, int_neg_mul]

theorem int_mul_sub (x y z : Int) : x * (y - z) = x * y - x * z := by
  change x * (y + -z) = x * y + -(x * z)
  rw [int_mul_add, int_mul_neg]

theorem int_sub_self (x : Int) : x - x = 0 := int_add_right_neg x

theorem int_eq_of_sub_eq_zero {x y : Int} (h : x - y = 0) : x = y := by
  calc x
    _ = x + 0 := (int_add_zero x).symm
    _ = x + (-y + y) := by rw [int_add_left_neg]
    _ = (x - y) + y := (int_add_assoc x (-y) y).symm
    _ = 0 + y := by rw [h]
    _ = y := int_zero_add y

theorem int_pow_zero : ∀ x : Int, x ^ (0 : Nat) = 1
  | .ofNat _ => rfl
  | .negSucc _ => rfl

private theorem nat_pow_pos_succ (a : Nat) : ∀ n : Nat, ∃ k : Nat, (a + 1) ^ n = k + 1
  | 0 => ⟨0, rfl⟩
  | n + 1 => by
    rcases nat_pow_pos_succ a n with ⟨k, hk⟩
    refine ⟨(k + 1) * a + k, ?_⟩
    change (a + 1) ^ n * (a + 1) = ((k + 1) * a + k) + 1
    rw [hk]; rfl

/-- Zero-axiom `Int.pow` step law for EVERY `x : Int` and EVERY `n : Nat`! -/
theorem int_pow_succ (x : Int) (n : Nat) : x ^ (n + 1) = (x ^ n) * x := by
  cases x with
  | ofNat _ => rfl
  | negSucc a =>
    change (if (n + 1) % 2 = 0 then Int.ofNat ((a + 1) ^ (n + 1)) else -Int.ofNat ((a + 1) ^ (n + 1))) =
           (if n % 2 = 0 then Int.ofNat ((a + 1) ^ n) else -Int.ofNat ((a + 1) ^ n)) * Int.negSucc a
    rcases nat_mod_two_step n with ⟨h0, h1⟩ | ⟨h1, h0⟩
    · rw [h0, h1]; rfl
    · rw [h1, h0]
      rcases nat_pow_pos_succ a n with ⟨k, hk⟩
      have hpow : (a + 1) ^ (n + 1) = (k + 1) * (a + 1) := by
        change (a + 1) ^ n * (a + 1) = (k + 1) * (a + 1)
        rw [hk]
      rw [hpow, hk]; rfl

theorem int_ofNat_add (a b : Nat) : ((a + b : Nat) : Int) = (a : Int) + (b : Int) := rfl
theorem int_ofNat_mul (a b : Nat) : ((a * b : Nat) : Int) = (a : Int) * (b : Int) := rfl
theorem int_ofNat_pow (a k : Nat) : ((a ^ k : Nat) : Int) = (a : Int) ^ k := rfl

theorem int_ofNat_sub_ofNat (m n : Nat) : (m : Int) - (n : Int) = Int.subNatNat m n := by
  change Int.ofNat m + -Int.ofNat n = Int.subNatNat m n
  rw [← subNatNat_zero_right m, ← subNatNat_zero_right n, int_neg_subNatNat,
      int_add_subNatNat, Nat.add_zero, Nat.zero_add]

theorem int_ofNat_sub {a b : Nat} (h : b ≤ a) :
    ((a - b : Nat) : Int) = (a : Int) - (b : Int) := by
  rcases nat_dichotomy_add b a with ⟨t, rfl⟩ | ⟨t, ht⟩
  · rw [nat_add_sub_cancel_left b t, int_ofNat_sub_ofNat, subNatNat_pos b t]
    rfl
  · exfalso
    have hlt : a < a := by
      have h1 : a + 1 ≤ b := by
        rw [ht, Nat.add_comm a (t + 1), Nat.succ_add, Nat.add_comm t a]
        exact Nat.succ_le_succ (nat_le_add_right a t)
      exact Nat.le_trans h1 h
    exact nat_lt_irrefl a hlt

def isIntZero : Int → Bool
  | .ofNat n => match n with | 0 => true | _ + 1 => false
  | .negSucc _ => false

theorem int_eq_of_isIntZero : ∀ {c : Int}, isIntZero c = true → c = 0
  | .ofNat 0, _ => rfl
  | .ofNat (_ + 1), h => nomatch h
  | .negSucc _, h => nomatch h

def intOfNatPart : Int → Nat
  | .ofNat n => n
  | .negSucc _ => 0

theorem int_mul_ne_zero {a b : Int} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  cases a with
  | ofNat ma =>
    cases ma with
    | zero => exact False.elim (ha rfl)
    | succ a' =>
      cases b with
      | ofNat mb =>
        cases mb with
        | zero => exact False.elim (hb rfl)
        | succ _ => intro h; exact Nat.noConfusion (congrArg intOfNatPart h)
      | negSucc _ => intro h; exact Int.noConfusion h
  | negSucc _ =>
    cases b with
    | ofNat mb =>
      cases mb with
      | zero => exact False.elim (hb rfl)
      | succ _ => intro h; exact Int.noConfusion h
    | negSucc _ => intro h; exact Nat.noConfusion (congrArg intOfNatPart h)

theorem int_two_mul_cancel {a b : Int} (h : 2 * a = 2 * b) : a = b := by
  have hsub : 2 * (a - b) = 0 := by
    rw [int_mul_sub, h, int_sub_self]
  cases hd : a - b with
  | ofNat m =>
    cases m with
    | zero => exact int_eq_of_sub_eq_zero hd
    | succ n =>
      rw [hd] at hsub
      exact False.elim (Nat.noConfusion (congrArg intOfNatPart hsub))
  | negSucc n =>
    rw [hd] at hsub
    exact False.elim (Int.noConfusion hsub)

-- Zero-Axiom `Int.NonNeg` Linear-Order Algebra (`a ≤ b` is `Int.NonNeg (b - a)`, `a < b` is `a + 1 ≤ b`):
theorem int_nonneg_ofNat (n : Nat) : (0 : Int) ≤ (n : Int) := by
  change Int.NonNeg ((n : Int) + 0)
  rw [int_add_zero]
  exact Int.NonNeg.mk n

theorem int_nonneg_sq (x : Int) : (0 : Int) ≤ x * x := by
  change Int.NonNeg (x * x + 0)
  rw [int_add_zero]
  cases x with
  | ofNat n => exact Int.NonNeg.mk (n * n)
  | negSucc n => exact Int.NonNeg.mk ((n + 1) * (n + 1))

theorem int_nonneg_add_raw {x y : Int} (hx : Int.NonNeg x) (hy : Int.NonNeg y) :
    Int.NonNeg (x + y) := by
  cases hx with
  | mk m => cases hy with | mk n => exact Int.NonNeg.mk (m + n)

theorem int_nonneg_mul_raw {x y : Int} (hx : Int.NonNeg x) (hy : Int.NonNeg y) :
    Int.NonNeg (x * y) := by
  cases hx with
  | mk m => cases hy with | mk n => exact Int.NonNeg.mk (m * n)

theorem int_raw_of_nonneg {x : Int} (h : (0 : Int) ≤ x) : Int.NonNeg x := by
  change Int.NonNeg (x + 0) at h
  rw [int_add_zero] at h
  exact h

theorem int_nonneg_of_raw {x : Int} (h : Int.NonNeg x) : (0 : Int) ≤ x := by
  change Int.NonNeg (x + 0)
  rw [int_add_zero]
  exact h

theorem int_le_refl (a : Int) : a ≤ a := by
  change Int.NonNeg (a - a)
  rw [int_sub_self]
  exact Int.NonNeg.mk 0

theorem int_le_trans {a b c : Int} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  have hs : Int.NonNeg ((c - b) + (b - a)) := int_nonneg_add_raw hbc hab
  have heq : (c - b) + (b - a) = c - a := by
    change (c + -b) + (b + -a) = c + -a
    rw [int_add_assoc c (-b) (b + -a), ← int_add_assoc (-b) b (-a),
        int_add_left_neg b, int_zero_add]
  rw [heq] at hs
  exact hs

theorem int_add_le_add {a b c d : Int} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  have hs : Int.NonNeg ((b - a) + (d - c)) := int_nonneg_add_raw h1 h2
  have heq : (b - a) + (d - c) = (b + d) - (a + c) := by
    change (b + -a) + (d + -c) = (b + d) + -(a + c)
    rw [int_neg_add, int_add_assoc b (-a) (d + -c), ← int_add_assoc (-a) d (-c),
        int_add_comm (-a) d, int_add_assoc d (-a) (-c), ← int_add_assoc b d (-a + -c)]
  rw [heq] at hs
  exact hs

theorem int_lt_le_trans {a b c : Int} (hab : a < b) (hbc : b ≤ c) : a < c :=
  int_le_trans hab hbc

theorem int_le_lt_trans {a b c : Int} (hab : a ≤ b) (hbc : b < c) : a < c :=
  int_le_trans (int_add_le_add hab (int_le_refl 1)) hbc

theorem int_lt_trans {a b c : Int} (hab : a < b) (hbc : b < c) : a < c :=
  int_le_lt_trans (int_le_trans (by
    change Int.NonNeg ((a + 1) - a)
    have h : (a + 1) - a = 1 := by
      change (a + 1) + -a = 1
      rw [int_add_comm a 1, int_add_assoc 1 a (-a), int_add_right_neg, int_add_zero]
    rw [h]; exact Int.NonNeg.mk 1) hab) hbc

theorem int_le_of_lt {a b : Int} (h : a < b) : a ≤ b := by
  have ha1 : a ≤ a + 1 := by
    change Int.NonNeg ((a + 1) - a)
    have heq : (a + 1) - a = 1 := by
      change (a + 1) + -a = 1
      rw [int_add_comm a 1, int_add_assoc 1 a (-a), int_add_right_neg, int_add_zero]
    rw [heq]; exact Int.NonNeg.mk 1
  exact int_le_trans ha1 h

theorem int_not_lt_of_le {a b : Int} (h : a ≤ b) : ¬ (b < a) := by
  intro hlt
  have hbad : (1 : Int) ≤ 0 := by
    have hs : Int.NonNeg ((b - a) + (a - (b + 1))) := int_nonneg_add_raw h hlt
    have heq : (b - a) + (a - (b + 1)) = 0 - 1 := by
      change (b + -a) + (a + -(b + 1)) = 0 + -1
      rw [int_neg_add, int_add_assoc b (-a), ← int_add_assoc (-a) a,
          int_add_left_neg, int_zero_add, ← int_add_assoc b (-b) (-1), int_add_right_neg]
    rw [heq] at hs
    exact hs
  cases hbad

theorem int_mul_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  int_nonneg_of_raw (int_nonneg_mul_raw (int_raw_of_nonneg ha) (int_raw_of_nonneg hb))

theorem int_mul_le_mul_of_nonneg_left {a b c : Int} (hab : a ≤ b) (hc : 0 ≤ c) :
    c * a ≤ c * b := by
  have hp : Int.NonNeg (c * (b - a)) := int_nonneg_mul_raw (int_raw_of_nonneg hc) hab
  rw [int_mul_sub] at hp
  exact hp

theorem int_mul_le_mul_of_nonneg_right {a b c : Int} (hab : a ≤ b) (hc : 0 ≤ c) :
    a * c ≤ b * c := by
  rw [int_mul_comm a c, int_mul_comm b c]
  exact int_mul_le_mul_of_nonneg_left hab hc

theorem int_mul_le_mul {a b c d : Int} (hab : a ≤ b) (hcd : c ≤ d)
    (hc : 0 ≤ c) (hb : 0 ≤ b) : a * c ≤ b * d :=
  int_le_trans (int_mul_le_mul_of_nonneg_right hab hc) (int_mul_le_mul_of_nonneg_left hcd hb)

theorem int_mul_pos {a b : Int} (ha : a > 0) (hb : b > 0) : a * b > 0 := by
  -- a >= 1 and b >= 1 => a * b >= 1 * 1 = 1 > 0!
  have ha1 : (1 : Int) ≤ a := ha
  have hb1 : (1 : Int) ≤ b := hb
  have ha0 : (0 : Int) ≤ a := int_le_trans (int_nonneg_ofNat 1) ha1
  have h1 : (1 : Int) * 1 ≤ a * b := int_mul_le_mul ha1 hb1 (int_nonneg_ofNat 1) ha0
  exact h1

theorem int_neg_mul_pos_of_pos {a b : Int} (ha : a > 0) (hb : b > 0) : (-(a)) * b < 0 := by
  have hab : (1 : Int) ≤ a * b := int_mul_pos ha hb
  rw [int_neg_mul]
  change Int.NonNeg (0 - (-(a * b) + 1))
  have heq : (0 : Int) - (-(a * b) + 1) = a * b - 1 := by
    change 0 + -(-(a * b) + 1) = a * b + -1
    rw [int_zero_add, int_neg_add, int_neg_neg]
  rw [heq]
  exact hab

theorem int_pow_nonneg_of_nonneg {u : Int} (hu : 0 ≤ u) : ∀ k : Nat, 0 ≤ u ^ k
  | 0 => by rw [int_pow_zero]; exact int_nonneg_ofNat 1
  | k + 1 => by rw [int_pow_succ]; exact int_mul_nonneg (int_pow_nonneg_of_nonneg hu k) hu

theorem int_pow_ge_one_of_ge_one {q : Int} (hq : q ≥ 1) : ∀ k : Nat, q ^ k ≥ 1
  | 0 => by rw [int_pow_zero]; exact int_le_refl 1
  | k + 1 => by
    rw [int_pow_succ]
    have ih := int_pow_ge_one_of_ge_one hq k
    exact int_mul_le_mul ih hq (int_nonneg_ofNat 1) (int_le_trans (int_nonneg_ofNat 1) ih)

theorem nat_le_iff_int_ofNat_le (a b : Nat) : a ≤ b ↔ (a : Int) ≤ (b : Int) := by
  constructor
  · intro h
    rcases nat_dichotomy_add a b with ⟨t, rfl⟩ | ⟨t, ht⟩
    · change Int.NonNeg (((a + t : Nat) : Int) - (a : Int))
      rw [int_ofNat_sub_ofNat, subNatNat_pos a t]
      exact Int.NonNeg.mk t
    · exfalso
      have hbad : b < b := by
        have h1 : b + 1 ≤ a := by
          rw [ht, Nat.add_comm b (t + 1), Nat.succ_add, Nat.add_comm t b]
          exact Nat.succ_le_succ (nat_le_add_right b t)
        exact Nat.le_trans h1 h
      exact nat_lt_irrefl b hbad
  · intro h
    rcases nat_dichotomy_add a b with ⟨t, rfl⟩ | ⟨t, ht⟩
    · exact nat_le_add_right a t
    · change Int.NonNeg ((b : Int) - (a : Int)) at h
      rw [int_ofNat_sub_ofNat, ht, subNatNat_neg b t] at h
      cases h

-- =========================================================================
-- 4. Zero-Axiom Multivariate Polynomial Normalizer `MPolyZ` (`[]`!)
--    Proves ANY multivariate polynomial identity over `Int` or `Nat` by `rfl`!
-- =========================================================================

def trimExps : List Nat → List Nat
  | [] => []
  | e :: es =>
    match trimExps es with
    | [] => match e with | 0 => [] | _ + 1 => [e]
    | d :: ds => e :: d :: ds

def addExps : List Nat → List Nat → List Nat
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a + b) :: addExps as bs

def isAllZeroExps : List Nat → Bool
  | [] => true
  | e :: es =>
    match e with
    | 0 => isAllZeroExps es
    | _ + 1 => false

def cmpExps : List Nat → List Nat → Ordering
  | [], bs =>
    match isAllZeroExps bs with
    | true => .eq
    | false => .lt
  | a :: as, [] =>
    match isAllZeroExps (a :: as) with
    | true => .eq
    | false => .gt
  | a :: as, b :: bs =>
    match Nat.ble a b with
    | false => .gt
    | true =>
      match Nat.ble b a with
      | true => cmpExps as bs
      | false => .lt

def evalMonom : List Int → List Nat → Int
  | _, [] => 1
  | [], e :: es => (0 : Int) ^ e * evalMonom [] es
  | v :: vs, e :: es => (v ^ e) * evalMonom vs es

private theorem evalMonom_nil_vars : ∀ es : List Nat,
    evalMonom [] (trimExps es) = evalMonom [] es
  | [] => rfl
  | e :: es => by
    dsimp only [trimExps]
    have ih := evalMonom_nil_vars es
    cases hte : trimExps es with
    | nil =>
      rw [hte] at ih
      dsimp only [evalMonom] at ih
      cases e with
      | zero =>
        dsimp only [evalMonom]
        rw [int_pow_zero, int_one_mul, ← ih]
      | succ e' =>
        dsimp only [evalMonom]
        rw [← ih]
    | cons d ds =>
      rw [hte] at ih
      dsimp only [evalMonom] at ih ⊢
      rw [ih]

theorem evalMonom_trimExps : ∀ (env : List Int) (es : List Nat),
    evalMonom env (trimExps es) = evalMonom env es
  | [], es => evalMonom_nil_vars es
  | v :: vs, [] => rfl
  | v :: vs, e :: es => by
    dsimp only [trimExps]
    have ih := evalMonom_trimExps vs es
    cases hte : trimExps es with
    | nil =>
      rw [hte] at ih
      dsimp only [evalMonom] at ih
      cases e with
      | zero =>
        dsimp only [evalMonom]
        rw [int_pow_zero, int_one_mul, ← ih]
      | succ e' =>
        dsimp only [evalMonom]
        rw [← ih]
    | cons d ds =>
      rw [hte] at ih
      dsimp only [evalMonom] at ih ⊢
      rw [ih]

private theorem int_pow_add (x : Int) (a : Nat) : ∀ b : Nat, x ^ (a + b) = (x ^ a) * (x ^ b)
  | 0 => by rw [Nat.add_zero, int_pow_zero, int_mul_one]
  | b + 1 => by
    change x ^ ((a + b) + 1) = (x ^ a) * (x ^ (b + 1))
    rw [int_pow_succ, int_pow_succ, int_pow_add x a b, int_mul_assoc]

theorem evalMonom_addExps : ∀ (env : List Int) (as bs : List Nat),
    evalMonom env (addExps as bs) = evalMonom env as * evalMonom env bs
  | _, [], _ => (int_one_mul _).symm
  | [], a :: as, [] => (int_mul_one _).symm
  | v :: vs, a :: as, [] => (int_mul_one _).symm
  | [], a :: as, b :: bs => by
    dsimp only [addExps, evalMonom]
    rw [int_pow_add 0 a b, evalMonom_addExps [] as bs,
        int_mul_assoc ((0 : Int) ^ a), ← int_mul_assoc ((0 : Int) ^ b) (evalMonom [] as),
        int_mul_comm ((0 : Int) ^ b) (evalMonom [] as),
        int_mul_assoc (evalMonom [] as) ((0 : Int) ^ b), ← int_mul_assoc ((0 : Int) ^ a)]
  | v :: vs, a :: as, b :: bs => by
    dsimp only [addExps, evalMonom]
    rw [int_pow_add v a b, evalMonom_addExps vs as bs,
        int_mul_assoc (v ^ a), ← int_mul_assoc (v ^ b) (evalMonom vs as),
        int_mul_comm (v ^ b) (evalMonom vs as),
        int_mul_assoc (evalMonom vs as) (v ^ b), ← int_mul_assoc (v ^ a)]

private theorem nat_eq_of_ble_both : ∀ {a b : Nat},
    Nat.ble a b = true → Nat.ble b a = true → a = b
  | 0, 0, _, _ => rfl
  | 0, _ + 1, _, h => Bool.noConfusion h
  | _ + 1, 0, h, _ => Bool.noConfusion h
  | _ + 1, _ + 1, h1, h2 => congrArg Nat.succ (nat_eq_of_ble_both h1 h2)

private theorem evalMonom_eq_one_of_allZero : ∀ (env : List Int) (es : List Nat),
    isAllZeroExps es = true → evalMonom env es = 1
  | _, [], _ => rfl
  | env, e :: es, h => by
    dsimp only [isAllZeroExps] at h
    cases e with
    | succ _ => exact Bool.noConfusion h
    | zero =>
      cases env with
      | nil =>
        dsimp only [evalMonom]
        rw [int_pow_zero, int_one_mul]
        exact evalMonom_eq_one_of_allZero [] es h
      | cons _ vs =>
        dsimp only [evalMonom]
        rw [int_pow_zero, int_one_mul]
        exact evalMonom_eq_one_of_allZero vs es h

theorem evalMonom_eq_of_cmp_eq : ∀ (env : List Int) (as bs : List Nat),
    cmpExps as bs = .eq → evalMonom env as = evalMonom env bs
  | env, [], bs, h => by
    dsimp only [cmpExps] at h
    cases hz : isAllZeroExps bs with
    | false => rw [hz] at h; exact Ordering.noConfusion h
    | true =>
      dsimp only [evalMonom]
      exact (evalMonom_eq_one_of_allZero env bs hz).symm
  | env, a :: as, [], h => by
    dsimp only [cmpExps] at h
    cases hz : isAllZeroExps (a :: as) with
    | false => rw [hz] at h; exact Ordering.noConfusion h
    | true =>
      dsimp only [evalMonom]
      exact evalMonom_eq_one_of_allZero env (a :: as) hz
  | env, a :: as, b :: bs, h => by
    dsimp only [cmpExps] at h
    cases h1 : Nat.ble a b with
    | false => rw [h1] at h; exact Ordering.noConfusion h
    | true =>
      rw [h1] at h
      cases h2 : Nat.ble b a with
      | false => rw [h2] at h; exact Ordering.noConfusion h
      | true =>
        rw [h2] at h
        have hab : a = b := nat_eq_of_ble_both h1 h2
        subst hab
        cases env with
        | nil =>
          dsimp only [evalMonom]
          rw [evalMonom_eq_of_cmp_eq [] as bs h]
        | cons v vs =>
          dsimp only [evalMonom]
          rw [evalMonom_eq_of_cmp_eq vs as bs h]

abbrev MPolyZ := List (Int × List Nat)

def evalMPoly (env : List Int) : MPolyZ → Int
  | [] => 0
  | (c, es) :: rest => c * evalMonom env es + evalMPoly env rest

def mpolyInsert (c : Int) (es : List Nat) : MPolyZ → MPolyZ
  | [] =>
    match isIntZero c with
    | true => []
    | false => [(c, trimExps es)]
  | (d, fs) :: rest =>
    match cmpExps es fs with
    | .lt =>
      match isIntZero c with
      | true => (d, fs) :: rest
      | false => (c, trimExps es) :: (d, fs) :: rest
    | .eq =>
      match isIntZero (c + d) with
      | true => rest
      | false => (c + d, fs) :: rest
    | .gt => (d, fs) :: mpolyInsert c es rest

theorem eval_mpolyInsert (env : List Int) (c : Int) (es : List Nat) :
    ∀ p : MPolyZ, evalMPoly env (mpolyInsert c es p) = c * evalMonom env es + evalMPoly env p
  | [] => by
    dsimp only [mpolyInsert]
    cases hc : isIntZero c with
    | true =>
      dsimp only [evalMPoly]
      rw [int_eq_of_isIntZero hc, int_zero_mul, int_add_zero]
    | false =>
      dsimp only [evalMPoly]
      rw [evalMonom_trimExps]
  | (d, fs) :: rest => by
    dsimp only [mpolyInsert]
    cases hcmp : cmpExps es fs with
    | lt =>
      cases hc : isIntZero c with
      | true =>
        change evalMPoly env ((d, fs) :: rest) = c * evalMonom env es + evalMPoly env ((d, fs) :: rest)
        rw [int_eq_of_isIntZero hc, int_zero_mul, int_zero_add]
      | false =>
        dsimp only [evalMPoly]
        rw [evalMonom_trimExps]
    | eq =>
      have hm_eq : evalMonom env es = evalMonom env fs := evalMonom_eq_of_cmp_eq env es fs hcmp
      cases hs : isIntZero (c + d) with
      | true =>
        change evalMPoly env rest = c * evalMonom env es + (d * evalMonom env fs + evalMPoly env rest)
        rw [hm_eq, ← int_add_assoc, ← int_add_mul, int_eq_of_isIntZero hs,
            int_zero_mul, int_zero_add]
      | false =>
        change (c + d) * evalMonom env fs + evalMPoly env rest =
               c * evalMonom env es + (d * evalMonom env fs + evalMPoly env rest)
        rw [hm_eq, int_add_mul, int_add_assoc]
    | gt =>
      dsimp only [evalMPoly]
      rw [eval_mpolyInsert env c es rest, ← int_add_assoc,
          int_add_comm (d * evalMonom env fs), int_add_assoc]

def mpolyAdd : MPolyZ → MPolyZ → MPolyZ
  | [], q => q
  | (c, es) :: p, q => mpolyInsert c es (mpolyAdd p q)

theorem eval_mpolyAdd (env : List Int) :
    ∀ p q : MPolyZ, evalMPoly env (mpolyAdd p q) = evalMPoly env p + evalMPoly env q
  | [], _ => (int_zero_add _).symm
  | (c, es) :: p, q => by
    dsimp only [mpolyAdd, evalMPoly]
    rw [eval_mpolyInsert, eval_mpolyAdd env p q, int_add_assoc]

def mpolyScaleTerm (c : Int) (es : List Nat) : MPolyZ → MPolyZ
  | [] => []
  | (d, fs) :: rest => mpolyInsert (c * d) (addExps es fs) (mpolyScaleTerm c es rest)

theorem eval_mpolyScaleTerm (env : List Int) (c : Int) (es : List Nat) :
    ∀ q : MPolyZ,
      evalMPoly env (mpolyScaleTerm c es q) = (c * evalMonom env es) * evalMPoly env q
  | [] => (int_mul_zero _).symm
  | (d, fs) :: rest => by
    dsimp only [mpolyScaleTerm, evalMPoly]
    rw [eval_mpolyInsert, eval_mpolyScaleTerm env c es rest, evalMonom_addExps, int_mul_add]
    refine congrArg (· + (c * evalMonom env es) * evalMPoly env rest) ?_
    rw [int_mul_assoc c d, ← int_mul_assoc d (evalMonom env es),
        int_mul_comm d (evalMonom env es), int_mul_assoc (evalMonom env es) d,
        ← int_mul_assoc c]

def mpolyMul : MPolyZ → MPolyZ → MPolyZ
  | [], _ => []
  | (c, es) :: p, q => mpolyAdd (mpolyScaleTerm c es q) (mpolyMul p q)

theorem eval_mpolyMul (env : List Int) :
    ∀ p q : MPolyZ, evalMPoly env (mpolyMul p q) = evalMPoly env p * evalMPoly env q
  | [], _ => (int_zero_mul _).symm
  | (c, es) :: p, q => by
    dsimp only [mpolyMul, evalMPoly]
    rw [eval_mpolyAdd, eval_mpolyScaleTerm, eval_mpolyMul env p q, int_add_mul]

def mpolyNeg (p : MPolyZ) : MPolyZ := mpolyScaleTerm (-1) [] p

theorem eval_mpolyNeg (env : List Int) (p : MPolyZ) :
    evalMPoly env (mpolyNeg p) = -(evalMPoly env p) := by
  dsimp only [mpolyNeg]
  rw [eval_mpolyScaleTerm]
  dsimp only [evalMonom]
  rw [int_mul_one, ← int_neg_eq_neg_one_mul]

def mpolySub (p q : MPolyZ) : MPolyZ := mpolyAdd p (mpolyNeg q)

theorem eval_mpolySub (env : List Int) (p q : MPolyZ) :
    evalMPoly env (mpolySub p q) = evalMPoly env p - evalMPoly env q := by
  dsimp only [mpolySub]
  rw [eval_mpolyAdd, eval_mpolyNeg]; rfl

def mpolyPow (p : MPolyZ) : Nat → MPolyZ
  | 0 => mpolyInsert 1 [] []
  | n + 1 => mpolyMul (mpolyPow p n) p

theorem eval_mpolyPow (env : List Int) (p : MPolyZ) :
    ∀ n : Nat, evalMPoly env (mpolyPow p n) = (evalMPoly env p) ^ n
  | 0 => by
    dsimp only [mpolyPow]
    rw [eval_mpolyInsert, int_pow_zero]
    dsimp only [evalMonom, evalMPoly]
    rw [int_mul_one, int_add_zero]
  | n + 1 => by
    dsimp only [mpolyPow]
    rw [eval_mpolyMul, eval_mpolyPow env p n, int_pow_succ]

def varExps : Nat → List Nat
  | 0 => [1]
  | i + 1 => 0 :: varExps i

private theorem listGetD_nil {α : Type u} (d : α) : ∀ i : Nat, listGetD ([] : List α) i d = d
  | 0 => rfl
  | _ + 1 => rfl

private theorem evalMonom_varExps : ∀ (env : List Int) (i : Nat),
    evalMonom env (varExps i) = listGetD env i 0
  | [], 0 => by
    dsimp only [varExps, evalMonom, listGetD]
    rw [int_pow_succ, int_pow_zero, int_one_mul, int_mul_one]
  | [], i + 1 => by
    dsimp only [varExps, evalMonom, listGetD]
    rw [int_pow_zero, int_one_mul, evalMonom_varExps [] i, listGetD_nil]
  | _ :: _, 0 => by
    dsimp only [varExps, evalMonom, listGetD]
    rw [int_pow_succ, int_pow_zero, int_one_mul, int_mul_one]
  | _ :: vs, i + 1 => by
    dsimp only [varExps, evalMonom, listGetD]
    rw [int_pow_zero, int_one_mul, evalMonom_varExps vs i]

inductive MPolyExpr where
  | const : Int → MPolyExpr
  | var : Nat → MPolyExpr
  | neg : MPolyExpr → MPolyExpr
  | add : MPolyExpr → MPolyExpr → MPolyExpr
  | sub : MPolyExpr → MPolyExpr → MPolyExpr
  | mul : MPolyExpr → MPolyExpr → MPolyExpr
  | pow : MPolyExpr → Nat → MPolyExpr

def MPolyExpr.denote (env : List Int) : MPolyExpr → Int
  | .const c => c
  | .var i => listGetD env i 0
  | .neg a => -(a.denote env)
  | .add a b => a.denote env + b.denote env
  | .sub a b => a.denote env - b.denote env
  | .mul a b => a.denote env * b.denote env
  | .pow a k => (a.denote env) ^ k

def MPolyExpr.norm : MPolyExpr → MPolyZ
  | .const c => mpolyInsert c [] []
  | .var i => mpolyInsert 1 (varExps i) []
  | .neg a => mpolyNeg a.norm
  | .add a b => mpolyAdd a.norm b.norm
  | .sub a b => mpolySub a.norm b.norm
  | .mul a b => mpolyMul a.norm b.norm
  | .pow a k => mpolyPow a.norm k

theorem MPolyExpr.eval_norm (env : List Int) :
    ∀ e : MPolyExpr, evalMPoly env e.norm = e.denote env
  | .const c => by
    dsimp only [norm, denote]
    rw [eval_mpolyInsert]
    dsimp only [evalMonom, evalMPoly]
    rw [int_mul_one, int_add_zero]
  | .var i => by
    dsimp only [norm, denote]
    rw [eval_mpolyInsert, evalMonom_varExps]
    dsimp only [evalMPoly]
    rw [int_one_mul, int_add_zero]
  | .neg a => by dsimp only [norm, denote]; rw [eval_mpolyNeg, eval_norm env a]
  | .add a b => by dsimp only [norm, denote]; rw [eval_mpolyAdd, eval_norm env a, eval_norm env b]
  | .sub a b => by dsimp only [norm, denote]; rw [eval_mpolySub, eval_norm env a, eval_norm env b]
  | .mul a b => by dsimp only [norm, denote]; rw [eval_mpolyMul, eval_norm env a, eval_norm env b]
  | .pow a k => by dsimp only [norm, denote]; rw [eval_mpolyPow, eval_norm env a]

def intEqBool (x y : Int) : Bool :=
  match x with
  | .ofNat a =>
    match y with
    | .ofNat b => natEqBool a b
    | .negSucc _ => false
  | .negSucc a =>
    match y with
    | .ofNat _ => false
    | .negSucc b => natEqBool a b

private theorem int_eq_of_intEqBool {x y : Int} (h : intEqBool x y = true) : x = y := by
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b => exact congrArg Int.ofNat (nat_eq_of_natEqBool h)
    | negSucc _ => exact Bool.noConfusion h
  | negSucc a =>
    cases y with
    | ofNat _ => exact Bool.noConfusion h
    | negSucc b => exact congrArg Int.negSucc (nat_eq_of_natEqBool h)

def mpolyEqBool : MPolyZ → MPolyZ → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | (c1, e1) :: p1, (c2, e2) :: p2 =>
    match intEqBool c1 c2 with
    | false => false
    | true =>
      match listNatEqBool e1 e2 with
      | false => false
      | true => mpolyEqBool p1 p2

private theorem mpoly_eq_of_eqBool : ∀ {p1 p2 : MPolyZ}, mpolyEqBool p1 p2 = true → p1 = p2
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | (c1, e1) :: p1, (c2, e2) :: p2, h => by
    dsimp only [mpolyEqBool] at h
    cases hc : intEqBool c1 c2 with
    | false => rw [hc] at h; exact Bool.noConfusion h
    | true =>
      rw [hc] at h
      cases he : listNatEqBool e1 e2 with
      | false => rw [he] at h; exact Bool.noConfusion h
      | true =>
        rw [he] at h
        rw [int_eq_of_intEqBool hc, listNat_eq_of_eqBool he, mpoly_eq_of_eqBool h]

/-- Master Zero-Axiom Multivariate `Int` Polynomial Reflection Theorem (`[]`!).
    Uses `mpolyEqBool ... = true` so Lean's `isDefEq` reduces linearly without congruence backtracking! -/
theorem mpoly_eq (env : List Int) (e1 e2 : MPolyExpr)
    (h : mpolyEqBool e1.norm e2.norm = true) : e1.denote env = e2.denote env := by
  rw [← MPolyExpr.eval_norm env e1, ← MPolyExpr.eval_norm env e2, mpoly_eq_of_eqBool h]

/-- `Nat` Polynomial Syntax & Reflection via `Int.ofNat.inj` (`[]`!). -/
inductive NatPolyExpr where
  | const : Nat → NatPolyExpr
  | var : Nat → NatPolyExpr
  | add : NatPolyExpr → NatPolyExpr → NatPolyExpr
  | mul : NatPolyExpr → NatPolyExpr → NatPolyExpr
  | pow : NatPolyExpr → Nat → NatPolyExpr

def NatPolyExpr.denote (env : List Nat) : NatPolyExpr → Nat
  | .const c => c
  | .var i => listGetD env i 0
  | .add a b => a.denote env + b.denote env
  | .mul a b => a.denote env * b.denote env
  | .pow a k => (a.denote env) ^ k

def NatPolyExpr.toMPoly : NatPolyExpr → MPolyExpr
  | .const c => .const (c : Int)
  | .var i => .var i
  | .add a b => .add a.toMPoly b.toMPoly
  | .mul a b => .mul a.toMPoly b.toMPoly
  | .pow a k => .pow a.toMPoly k

private theorem listGetD_map_ofNat : ∀ (env : List Nat) (i : Nat),
    listGetD (env.map Int.ofNat) i 0 = Int.ofNat (listGetD env i 0)
  | [], 0 => rfl
  | [], _ + 1 => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, i + 1 => listGetD_map_ofNat xs i

private theorem natPoly_cast_eq (env : List Nat) :
    ∀ e : NatPolyExpr,
      Int.ofNat (e.denote env) = e.toMPoly.denote (env.map Int.ofNat)
  | .const _ => rfl
  | .var i => (listGetD_map_ofNat env i).symm
  | .add a b => by
    dsimp only [NatPolyExpr.denote, NatPolyExpr.toMPoly, MPolyExpr.denote]
    rw [← natPoly_cast_eq env a, ← natPoly_cast_eq env b]
    rfl
  | .mul a b => by
    dsimp only [NatPolyExpr.denote, NatPolyExpr.toMPoly, MPolyExpr.denote]
    rw [← natPoly_cast_eq env a, ← natPoly_cast_eq env b]
    rfl
  | .pow a k => by
    dsimp only [NatPolyExpr.denote, NatPolyExpr.toMPoly, MPolyExpr.denote]
    rw [← natPoly_cast_eq env a]
    rfl

/-- Master Zero-Axiom Multivariate `Nat` Polynomial Reflection Theorem (`[]`!). -/
theorem nat_mpoly_eq (env : List Nat) (e1 e2 : NatPolyExpr)
    (h : mpolyEqBool e1.toMPoly.norm e2.toMPoly.norm = true) : e1.denote env = e2.denote env := by
  apply Int.ofNat.inj
  rw [natPoly_cast_eq env e1, natPoly_cast_eq env e2]
  exact mpoly_eq (env.map Int.ofNat) e1.toMPoly e2.toMPoly h

-- =========================================================================
-- 8. Fast Dense Univariate `Z[q]` & `Nat[k]` Normalizer (`PolyZ`)
--    (O(d^2) dense convolution, Boolean equality, < 50ms up to degree 15!)
-- =========================================================================

abbrev PolyZ := List Int

def evalPoly (p : PolyZ) (x : Int) : Int :=
  match p with
  | [] => 0
  | c :: cs => c + x * evalPoly cs x

def polyAdd : PolyZ → PolyZ → PolyZ
  | [], qs => qs
  | p :: ps, [] => p :: ps
  | p :: ps, q :: qs => (p + q) :: polyAdd ps qs

def polyScale (c : Int) : PolyZ → PolyZ
  | [] => []
  | p :: ps => (c * p) :: polyScale c ps

def polyNeg (p : PolyZ) : PolyZ := polyScale (-1) p
def polySub (p q : PolyZ) : PolyZ := polyAdd p (polyNeg q)

def polyMul : PolyZ → PolyZ → PolyZ
  | [], _ => []
  | p :: ps, qs => polyAdd (polyScale p qs) (0 :: polyMul ps qs)

def polyPow (p : PolyZ) : Nat → PolyZ
  | 0 => [1]
  | n + 1 => polyMul (polyPow p n) p

def polyTrim : PolyZ → PolyZ
  | [] => []
  | c :: cs =>
    match polyTrim cs with
    | [] => match isIntZero c with | true => [] | false => [c]
    | d :: ds => c :: d :: ds

def listIntEqBool : List Int → List Int → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | a :: as, b :: bs =>
    match intEqBool a b with
    | false => false
    | true => listIntEqBool as bs

private theorem listInt_eq_of_eqBool : ∀ {xs ys : List Int}, listIntEqBool xs ys = true → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | a :: as, b :: bs, h => by
    dsimp only [listIntEqBool] at h
    cases hc : intEqBool a b with
    | false => rw [hc] at h; exact Bool.noConfusion h
    | true =>
      rw [hc] at h
      have hab : a = b := by
        cases a with
        | ofNat ma =>
          cases b with
          | ofNat mb => exact congrArg Int.ofNat (nat_eq_of_natEqBool hc)
          | negSucc _ => exact Bool.noConfusion hc
        | negSucc ma =>
          cases b with
          | ofNat _ => exact Bool.noConfusion hc
          | negSucc mb => exact congrArg Int.negSucc (nat_eq_of_natEqBool hc)
      rw [hab, listInt_eq_of_eqBool h]

private theorem eval_polyAdd : ∀ (p q : PolyZ) (x : Int),
    evalPoly (polyAdd p q) x = evalPoly p x + evalPoly q x
  | [], _, _ => (int_zero_add _).symm
  | _ :: _, [], _ => (int_add_zero _).symm
  | p :: ps, q :: qs, x => by
    dsimp only [polyAdd, evalPoly]
    rw [eval_polyAdd ps qs x, int_mul_add,
        int_add_assoc p q, ← int_add_assoc q (x * evalPoly ps x),
        int_add_comm q (x * evalPoly ps x), int_add_assoc (x * evalPoly ps x) q,
        ← int_add_assoc p]

private theorem eval_polyScale (c : Int) : ∀ (p : PolyZ) (x : Int),
    evalPoly (polyScale c p) x = c * evalPoly p x
  | [], _ => (int_mul_zero c).symm
  | p :: ps, x => by
    dsimp only [polyScale, evalPoly]
    rw [eval_polyScale c ps x, int_mul_add,
        ← int_mul_assoc c x, int_mul_comm c x, int_mul_assoc x c]

private theorem eval_polyNeg (p : PolyZ) (x : Int) :
    evalPoly (polyNeg p) x = -(evalPoly p x) := by
  dsimp only [polyNeg]
  rw [eval_polyScale, ← int_neg_eq_neg_one_mul]

private theorem eval_polySub (p q : PolyZ) (x : Int) :
    evalPoly (polySub p q) x = evalPoly p x - evalPoly q x := by
  dsimp only [polySub]
  rw [eval_polyAdd, eval_polyNeg]; rfl

private theorem eval_polyMul : ∀ (p q : PolyZ) (x : Int),
    evalPoly (polyMul p q) x = evalPoly p x * evalPoly q x
  | [], _, _ => (int_zero_mul _).symm
  | p :: ps, qs, x => by
    dsimp only [polyMul, evalPoly]
    rw [eval_polyAdd, eval_polyScale]
    dsimp only [evalPoly]
    rw [int_zero_add, eval_polyMul ps qs x, int_add_mul, int_mul_assoc]

private theorem eval_polyPow (p : PolyZ) (x : Int) : ∀ n : Nat,
    evalPoly (polyPow p n) x = (evalPoly p x) ^ n
  | 0 => by dsimp only [polyPow, evalPoly]; rw [int_mul_zero, int_add_zero, int_pow_zero]
  | n + 1 => by dsimp only [polyPow]; rw [eval_polyMul, eval_polyPow p x n, int_pow_succ]

private theorem eval_polyTrim (x : Int) : ∀ p : PolyZ, evalPoly (polyTrim p) x = evalPoly p x
  | [] => rfl
  | c :: cs => by
    dsimp only [polyTrim]
    have ih := eval_polyTrim x cs
    cases hcs : polyTrim cs with
    | nil =>
      rw [hcs] at ih
      dsimp only [evalPoly] at ih
      cases hc : isIntZero c with
      | true =>
        dsimp only [evalPoly]
        rw [int_eq_of_isIntZero hc, ← ih, int_mul_zero, int_add_zero]
      | false =>
        dsimp only [evalPoly]
        rw [← ih]
    | cons d ds =>
      rw [hcs] at ih
      dsimp only [evalPoly] at ih ⊢
      rw [ih]

inductive PolyExpr where
  | const : Int → PolyExpr
  | var : PolyExpr
  | neg : PolyExpr → PolyExpr
  | add : PolyExpr → PolyExpr → PolyExpr
  | sub : PolyExpr → PolyExpr → PolyExpr
  | mul : PolyExpr → PolyExpr → PolyExpr
  | pow : PolyExpr → Nat → PolyExpr

def PolyExpr.denote (q : Int) : PolyExpr → Int
  | .const c => c
  | .var => q
  | .neg a => -(a.denote q)
  | .add a b => a.denote q + b.denote q
  | .sub a b => a.denote q - b.denote q
  | .mul a b => a.denote q * b.denote q
  | .pow a n => (a.denote q) ^ n

def PolyExpr.toPoly : PolyExpr → PolyZ
  | .const c => [c]
  | .var => [0, 1]
  | .neg a => polyNeg a.toPoly
  | .add a b => polyAdd a.toPoly b.toPoly
  | .sub a b => polySub a.toPoly b.toPoly
  | .mul a b => polyMul a.toPoly b.toPoly
  | .pow a n => polyPow a.toPoly n

private theorem PolyExpr.eval_toPoly (q : Int) : ∀ e : PolyExpr, evalPoly e.toPoly q = e.denote q
  | .const _ => by dsimp only [toPoly, evalPoly, denote]; rw [int_mul_zero, int_add_zero]
  | .var => by
    dsimp only [toPoly, evalPoly, denote]
    rw [int_mul_zero, int_add_zero, int_mul_one, int_zero_add]
  | .neg a => by dsimp only [toPoly, denote]; rw [eval_polyNeg, eval_toPoly q a]
  | .add a b => by dsimp only [toPoly, denote]; rw [eval_polyAdd, eval_toPoly q a, eval_toPoly q b]
  | .sub a b => by dsimp only [toPoly, denote]; rw [eval_polySub, eval_toPoly q a, eval_toPoly q b]
  | .mul a b => by dsimp only [toPoly, denote]; rw [eval_polyMul, eval_toPoly q a, eval_toPoly q b]
  | .pow a n => by dsimp only [toPoly, denote]; rw [eval_polyPow, eval_toPoly q a]

theorem poly1_eq (q : Int) (e1 e2 : PolyExpr)
    (h : listIntEqBool (polyTrim e1.toPoly) (polyTrim e2.toPoly) = true) :
    e1.denote q = e2.denote q := by
  rw [← PolyExpr.eval_toPoly q e1, ← PolyExpr.eval_toPoly q e2,
      ← eval_polyTrim q e1.toPoly, ← eval_polyTrim q e2.toPoly,
      listInt_eq_of_eqBool h]

inductive NatPoly1Expr where
  | const : Nat → NatPoly1Expr
  | var : NatPoly1Expr
  | add : NatPoly1Expr → NatPoly1Expr → NatPoly1Expr
  | mul : NatPoly1Expr → NatPoly1Expr → NatPoly1Expr
  | pow : NatPoly1Expr → Nat → NatPoly1Expr

def NatPoly1Expr.denote (k : Nat) : NatPoly1Expr → Nat
  | .const c => c
  | .var => k
  | .add a b => a.denote k + b.denote k
  | .mul a b => a.denote k * b.denote k
  | .pow a n => (a.denote k) ^ n

def NatPoly1Expr.toPolyExpr : NatPoly1Expr → PolyExpr
  | .const c => .const (Int.ofNat c)
  | .var => .var
  | .add a b => .add a.toPolyExpr b.toPolyExpr
  | .mul a b => .mul a.toPolyExpr b.toPolyExpr
  | .pow a n => .pow a.toPolyExpr n

private theorem natPoly1_cast_eq (k : Nat) :
    ∀ e : NatPoly1Expr,
      Int.ofNat (e.denote k) = e.toPolyExpr.denote (Int.ofNat k)
  | .const _ => rfl
  | .var => rfl
  | .add a b => by
    dsimp only [NatPoly1Expr.denote, NatPoly1Expr.toPolyExpr, PolyExpr.denote]
    rw [← natPoly1_cast_eq k a, ← natPoly1_cast_eq k b]; rfl
  | .mul a b => by
    dsimp only [NatPoly1Expr.denote, NatPoly1Expr.toPolyExpr, PolyExpr.denote]
    rw [← natPoly1_cast_eq k a, ← natPoly1_cast_eq k b]; rfl
  | .pow a n => by
    dsimp only [NatPoly1Expr.denote, NatPoly1Expr.toPolyExpr, PolyExpr.denote]
    rw [← natPoly1_cast_eq k a]; rfl

/-- Fast Zero-Axiom Univariate `Nat` Polynomial Reflection Theorem (`[]`!). -/
theorem nat_poly1_eq (k : Nat) (e1 e2 : NatPoly1Expr)
    (h : listIntEqBool (polyTrim e1.toPolyExpr.toPoly) (polyTrim e2.toPolyExpr.toPoly) = true) :
    e1.denote k = e2.denote k := by
  apply Int.ofNat.inj
  rw [natPoly1_cast_eq k e1, natPoly1_cast_eq k e2]
  exact poly1_eq (Int.ofNat k) e1.toPolyExpr e2.toPolyExpr h

end COTG
