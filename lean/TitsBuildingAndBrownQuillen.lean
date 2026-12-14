import ZeroAxiomCore
import Cat0NegativeTypeObstruction

/-!
# Module 9 (COTG Stage IV):
# Spherical Tits Building Delta(SL(3,2)) (Heawood Graph: Exact Girth 6 -> CAT(1) Threshold),
# Affine Bruhat-Tits Tree Exact Berg-Nikolaev CAT(0) Theorem,
# Exhaustive Brown vs Quillen p-Subgroup Complexes on A_5 and GL(3, F_2) ~= PSL(2, 7),
# Generic Whitehead Simplicial Collapse Euler Invariance, and
# 189-Step Whitehead Collapse of S_2(GL(3, F_2)) onto Subdiv(Heawood) ~= Delta(B_2) ~= Delta(A_2)

Literal zero-axiom Lean 4.36.0 formalization (`does not depend on any axioms` —
zero `propext`, zero `Quot.sound`, zero `Classical.choice`, no Mathlib, no Std,
no `sorry`, no `native_decide`, no custom axioms).

Formalizes COTG Stage IV with strict terminology separating the **Brown p-subgroup poset**
`S_p(G)` (all non-trivial `p`-subgroups of `G`) from the **Quillen elementary-abelian poset**
`A_p(G)` (all non-trivial elementary abelian `p`-subgroups of `G`) and the **Bouc radical poset**
`B_p(G)` (`p`-radical subgroups `H = O_p(N_G(H))`):
  1. Concrete Spherical Tits Building `Delta(SL(3, 2))` = Heawood Bipartite Graph:
     - `heawood_tits_building_regular_and_euler`: 3-regularity, bipartiteness, 21 flag
       edges, and Euler characteristic `chi = V - E = 14 - 21 = -7`.
     - `heawood_tits_building_exact_girth_six`: Zero 3-cycles, zero simple 4-cycles,
       zero 5-cycles, and an explicit duplicate-free simple 6-cycle (`6 * (pi/3) = 2*pi`).
  2. Universal Metric-Tree H-Configuration Berg-Nikolaev CAT(0) Theorem
     (`tree_h_config_obeys_berg_nikolaev_cat0`):
     Exact un-snowflaked squared Berg-Nikolaev CAT(0) inequality across all 3 leaf pairings.
  3. End-to-End Literal-Permutation Complex `S_2(A_5) = A_2(A_5)`:
     - `s2_a5_brown_quillen_congruence` & `a5_all_60_even_perms_and_2subgroups_exhaustive`:
       Verifies all 60 even permutations of `A_5` (`1` identity, `15` involutions, `0` elements of
       order 4, proving `S_2(A_5) = A_2(A_5)` has `5` Sylow `V_4` + `15` `C_2` subgroups,
       `f = (20, 15, 0)`, `chi = 5 === 1 mod 4`).
  4. End-to-End 168-Element `GL(3, F_2) ~= PSL(2, 7)` Brown/Bouc/Quillen Homotopy Collapse:
     - `gl3_and_2elts_card` & `s2_gl3_valid_distinct_and_exhaustive_cert`:
       Constructs all `168` invertible `3x3` matrices over `F_2`, filters all `64` 2-elements,
       certifies all `77` non-trivial 2-subgroups (`21 C_2 + 21 C_4 + 14 V_4 + 21 D_8`, noting
       `S_2` strictly contains `A_2` of size `21 + 14 = 35`), and proves exhaustiveness across
       all `3,150` subgroup-extension checks!
     - `elemCollapse_preserves_euler` & `collapsesTo_preserves_euler`:
       Generic Whitehead elementary collapse and multi-step collapse Euler-characteristic invariance.
     - `s2_189_step_whitehead_collapse_to_subdiv_heawood` &
       `quillen_a2_isomorphic_to_subdiv_heawood`:
       Executes an explicit `189`-step Whitehead simplicial collapse (`21 + 84 + 42 + 42`) of
       `Delta(S_2(GL(3, F_2)))` from `f = (77, 231, 147)` onto the `1`-dimensional Bouc radical
       core `Delta(B_2)` with `f = (35, 42, 0)` (`chi = -7`), and certifies explicit graph
       isomorphisms `Delta(B_2) ~= Subdiv(Heawood)` AND `Delta(A_2) ~= Subdiv(Heawood)`!
-/

namespace COTG

set_option maxRecDepth 4096

-- =========================================================================
-- 0. Zero-Axiom `Fin`, `Bool`, and `List` Helpers
-- =========================================================================

private theorem nat_le_of_ble_m9 : ∀ {a b : Nat}, Nat.ble a b = true → a ≤ b
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => Bool.noConfusion h
  | _ + 1, _ + 1, h => Nat.succ_le_succ (nat_le_of_ble_m9 h)

private def allB_m9 {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs =>
    match p x with
    | false => false
    | true => allB_m9 p xs

private theorem allB_m9_mem {α : Type} (p : α → Bool) :
    ∀ {xs : List α}, allB_m9 p xs = true → ∀ x, x ∈ xs → p x = true
  | [], _, _, hmem => nomatch hmem
  | y :: ys, hall, x, hmem => by
    dsimp only [allB_m9] at hall
    cases hpy : p y with
    | false => rw [hpy] at hall; exact Bool.noConfusion hall
    | true =>
      rw [hpy] at hall
      cases hmem with
      | head _ => exact hpy
      | tail _ hrest => exact allB_m9_mem p hall x hrest

private def isNodupBool_m9 {α : Type} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && isNodupBool_m9 xs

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
  natEqBool ((b0 + b1 + b2) % 2) 0

/-- Vertices of the Heawood spherical Tits building Delta(SL(3, 2)):
    0..6 = Fano points (1D subspaces of F_2^3), 7..13 = Fano lines (2D subspaces of F_2^3). -/
abbrev HeawoodVert := Fin 14

private theorem nat_le_of_add_le_add_left_m9 : ∀ {a b c : Nat}, a + b ≤ a + c → b ≤ c
  | 0, _, _, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | a + 1, _, _, h => by
    rw [Nat.succ_add, Nat.succ_add] at h
    exact nat_le_of_add_le_add_left_m9 (Nat.pred_le_pred h)

private theorem sub7_lt7_of_lt14 {v : Nat} (hv : v < 14) (hge : ¬ (v < 7)) : v - 7 < 7 := by
  rcases nat_dichotomy_add 7 v with ⟨t, rfl⟩ | ⟨t, ht⟩
  · rw [nat_add_sub_cancel_left 7 t]
    have h14 : 7 + (t + 1) ≤ 7 + 7 := by
      have h1 : (7 + t) + 1 = 7 + (t + 1) := Nat.add_assoc 7 t 1
      rw [← h1]; exact hv
    exact nat_le_of_add_le_add_left_m9 h14
  · exfalso
    have hlt : v < 7 := by
      have h1 : v + 1 ≤ v + (t + 1) :=
        Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le t)) v
      rw [← ht] at h1
      exact h1
    exact hge hlt

private def natLtDec_m9 (a b : Nat) : Decidable (a < b) :=
  match hb : Nat.ble (a + 1) b with
  | true => isTrue (nat_le_of_ble_m9 hb)
  | false => isFalse (fun hle => by
      have htrue : Nat.ble (a + 1) b = true := by
        have hrec : ∀ {x y : Nat}, x ≤ y → Nat.ble x y = true := by
          intro x
          induction x with
          | zero => intro _ _; rfl
          | succ x' ih =>
            intro y hy
            cases y with
            | zero => exact False.elim (nat_not_lt_zero x' hy)
            | succ y' => exact ih (Nat.pred_le_pred hy)
        exact hrec hle
      rw [htrue] at hb
      exact Bool.noConfusion hb)

/-- Incidence adjacency relation on Delta(SL(3, 2)) = Heawood graph (zero `omega`!). -/
def heawoodAdj (u v : HeawoodVert) : Bool :=
  @dite Bool (u.val < 7) (natLtDec_m9 u.val 7)
    (fun h1 =>
      @dite Bool (v.val < 7) (natLtDec_m9 v.val 7)
        (fun _ => false)
        (fun h2 => fanoDotMod2 ⟨u.val, h1⟩ ⟨v.val - 7, sub7_lt7_of_lt14 v.isLt h2⟩))
    (fun h1 =>
      @dite Bool (v.val < 7) (natLtDec_m9 v.val 7)
        (fun h2 => fanoDotMod2 ⟨v.val, h2⟩ ⟨u.val - 7, sub7_lt7_of_lt14 u.isLt h1⟩)
        (fun _ => false))

/-- All 14 vertices of the Heawood graph as a canonical list (zero `decide`!). -/
def allHeawoodVerts : List HeawoodVert :=
  [⟨0, nat_le_of_ble_m9 rfl⟩, ⟨1, nat_le_of_ble_m9 rfl⟩, ⟨2, nat_le_of_ble_m9 rfl⟩,
   ⟨3, nat_le_of_ble_m9 rfl⟩, ⟨4, nat_le_of_ble_m9 rfl⟩, ⟨5, nat_le_of_ble_m9 rfl⟩,
   ⟨6, nat_le_of_ble_m9 rfl⟩, ⟨7, nat_le_of_ble_m9 rfl⟩, ⟨8, nat_le_of_ble_m9 rfl⟩,
   ⟨9, nat_le_of_ble_m9 rfl⟩, ⟨10, nat_le_of_ble_m9 rfl⟩, ⟨11, nat_le_of_ble_m9 rfl⟩,
   ⟨12, nat_le_of_ble_m9 rfl⟩, ⟨13, nat_le_of_ble_m9 rfl⟩]

private theorem fin14_eq {u v : HeawoodVert} (h : u.val = v.val) : u = v := by
  cases u with
  | mk uv ult =>
    cases v with
    | mk vv vlt =>
      dsimp only at h
      cases h
      rfl

private theorem mem_allHeawoodVerts (x : HeawoodVert) : x ∈ allHeawoodVerts := by
  rcases x with ⟨v, hv⟩
  cases v with
  | zero => rw [fin14_eq (v := ⟨0, nat_le_of_ble_m9 rfl⟩) rfl]; exact .head _
  | succ v => cases v with
  | zero => rw [fin14_eq (v := ⟨1, nat_le_of_ble_m9 rfl⟩) rfl]; exact .tail _ (.head _)
  | succ v => cases v with
  | zero => rw [fin14_eq (v := ⟨2, nat_le_of_ble_m9 rfl⟩) rfl]; exact .tail _ (.tail _ (.head _))
  | succ v => cases v with
  | zero => rw [fin14_eq (v := ⟨3, nat_le_of_ble_m9 rfl⟩) rfl]; exact .tail _ (.tail _ (.tail _ (.head _)))
  | succ v => cases v with
  | zero => rw [fin14_eq (v := ⟨4, nat_le_of_ble_m9 rfl⟩) rfl]; exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  | succ v => cases v with
  | zero => rw [fin14_eq (v := ⟨5, nat_le_of_ble_m9 rfl⟩) rfl]; exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  | succ v => cases v with
  | zero => rw [fin14_eq (v := ⟨6, nat_le_of_ble_m9 rfl⟩) rfl]; exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  | succ v => cases v with
  | zero => rw [fin14_eq (v := ⟨7, nat_le_of_ble_m9 rfl⟩) rfl]; exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
  | succ v => cases v with
  | zero => rw [fin14_eq (v := ⟨8, nat_le_of_ble_m9 rfl⟩) rfl]; exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
  | succ v => cases v with
  | zero => rw [fin14_eq (v := ⟨9, nat_le_of_ble_m9 rfl⟩) rfl]; exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
  | succ v => cases v with
  | zero => rw [fin14_eq (v := ⟨10, nat_le_of_ble_m9 rfl⟩) rfl]; exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
  | succ v => cases v with
  | zero => rw [fin14_eq (v := ⟨11, nat_le_of_ble_m9 rfl⟩) rfl]; exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
  | succ v => cases v with
  | zero => rw [fin14_eq (v := ⟨12, nat_le_of_ble_m9 rfl⟩) rfl]; exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
  | succ v => cases v with
  | zero => rw [fin14_eq (v := ⟨13, nat_le_of_ble_m9 rfl⟩) rfl]; exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))
  | succ v =>
    have h1 := Nat.pred_le_pred hv; have h2 := Nat.pred_le_pred h1
    have h3 := Nat.pred_le_pred h2; have h4 := Nat.pred_le_pred h3
    have h5 := Nat.pred_le_pred h4; have h6 := Nat.pred_le_pred h5
    have h7 := Nat.pred_le_pred h6; have h8 := Nat.pred_le_pred h7
    have h9 := Nat.pred_le_pred h8; have h10 := Nat.pred_le_pred h9
    have h11 := Nat.pred_le_pred h10; have h12 := Nat.pred_le_pred h11
    have h13 := Nat.pred_le_pred h12; have h14 := Nat.pred_le_pred h13
    exact False.elim (nat_not_lt_zero v h14)

/-- Degree of a vertex in Delta(SL(3, 2)). -/
def heawoodDeg (u : HeawoodVert) : Nat :=
  (allHeawoodVerts.filter (fun v => heawoodAdj u v)).length

private theorem bool_eq_of_beq : ∀ {a b : Bool}, (a == b) = true → a = b
  | false, false, _ => rfl
  | true, true, _ => rfl
  | false, true, h => Bool.noConfusion h
  | true, false, h => Bool.noConfusion h

/-- HEADLINE THEOREM (Spherical Tits Building Delta(SL(3, 2)) 3-Regularity, Bipartiteness & Euler):
    Proves at literal zero axioms (`[]`) that Delta(SL(3, 2)) is symmetric, irreflexive,
    strictly bipartite (points 0..6 vs lines 7..13), 3-regular, with V = 14, E = 21, chi = -7. -/
theorem heawood_tits_building_regular_and_euler :
    let sumDeg := allHeawoodVerts.foldl (fun acc u => acc + heawoodDeg u) 0
    (∀ u v : HeawoodVert, heawoodAdj u v = heawoodAdj v u) ∧
    (∀ u : HeawoodVert, heawoodAdj u u = false) ∧
    (∀ u v : HeawoodVert, heawoodAdj u v = true → (u.val < 7 ↔ ¬ (v.val < 7))) ∧
    (∀ u : HeawoodVert, heawoodDeg u = 3) ∧
    sumDeg = 42 ∧
    ((allHeawoodVerts.length : Int) - ((sumDeg / 2 : Nat) : Int) = -7) := by
  have hsym : ∀ u v : HeawoodVert, heawoodAdj u v = heawoodAdj v u := fun u v => by
    have hall : allB_m9 (fun a => allB_m9 (fun b => heawoodAdj a b == heawoodAdj b a) allHeawoodVerts)
                  allHeawoodVerts = true := rfl
    exact bool_eq_of_beq (allB_m9_mem _ (allB_m9_mem _ hall u (mem_allHeawoodVerts u)) v (mem_allHeawoodVerts v))
  have hirr : ∀ u : HeawoodVert, heawoodAdj u u = false := fun u => by
    have hall : allB_m9 (fun a => heawoodAdj a a == false) allHeawoodVerts = true := rfl
    exact bool_eq_of_beq (allB_m9_mem _ hall u (mem_allHeawoodVerts u))
  have hbip : ∀ u v : HeawoodVert, heawoodAdj u v = true → (u.val < 7 ↔ ¬ (v.val < 7)) := by
    intro u v hadj
    dsimp only [heawoodAdj] at hadj
    cases natLtDec_m9 u.val 7 with
    | isTrue hu =>
      cases natLtDec_m9 v.val 7 with
      | isTrue hv =>
        rw [dite_pos_clean (d := natLtDec_m9 u.val 7) hu,
            dite_pos_clean (d := natLtDec_m9 v.val 7) hv] at hadj
        exact Bool.noConfusion hadj
      | isFalse hv => exact ⟨fun _ => hv, fun _ => hu⟩
    | isFalse hu =>
      cases natLtDec_m9 v.val 7 with
      | isTrue hv => exact ⟨fun h => False.elim (hu h), fun hnv => False.elim (hnv hv)⟩
      | isFalse hv =>
        rw [dite_neg_clean (d := natLtDec_m9 u.val 7) hu,
            dite_neg_clean (d := natLtDec_m9 v.val 7) hv] at hadj
        exact Bool.noConfusion hadj
  have hdeg : ∀ u : HeawoodVert, heawoodDeg u = 3 := fun u => by
    have hall : allB_m9 (fun a => natEqBool (heawoodDeg a) 3) allHeawoodVerts = true := rfl
    exact nat_eq_of_natEqBool (allB_m9_mem _ hall u (mem_allHeawoodVerts u))
  exact ⟨hsym, hirr, hbip, hdeg, rfl, rfl⟩

private theorem heawood_common_neighbors_le_one :
    ∀ a c : HeawoodVert, a ≠ c →
      (allHeawoodVerts.filter (fun b => heawoodAdj a b && heawoodAdj b c)).length ≤ 1 := by
  intro a c hac
  have hall : allB_m9 (fun u => allB_m9 (fun v =>
      match natEqBool u.val v.val with
      | true => true
      | false => Nat.ble (allHeawoodVerts.filter (fun b => heawoodAdj u b && heawoodAdj b v)).length 1)
      allHeawoodVerts) allHeawoodVerts = true := rfl
  have huv := allB_m9_mem _ (allB_m9_mem _ hall a (mem_allHeawoodVerts a)) c (mem_allHeawoodVerts c)
  cases heq : natEqBool a.val c.val with
  | true => exact False.elim (hac (fin14_eq (nat_eq_of_natEqBool heq)))
  | false =>
    rw [heq] at huv
    exact nat_le_of_ble_m9 huv

private theorem mem_filter_of_mem_m9 {α : Type} (p : α → Bool) :
    ∀ {xs : List α} {x : α}, x ∈ xs → p x = true → x ∈ xs.filter p
  | [], _, h, _ => nomatch h
  | y :: _, _, .head _, hp => by dsimp only [List.filter]; rw [hp]; exact .head _
  | y :: _, _, .tail _ hrest, hp => by
    dsimp only [List.filter]
    cases p y with
    | true => exact .tail _ (mem_filter_of_mem_m9 p hrest hp)
    | false => exact mem_filter_of_mem_m9 p hrest hp

private theorem two_distinct_len_ge_two_m9 {α : Type} {xs : List α} {b d : α}
    (hb : b ∈ xs) (hd : d ∈ xs) (hne : b ≠ d) : xs.length ≥ 2 := by
  cases xs with
  | nil => nomatch hb
  | cons x rest =>
    cases rest with
    | nil =>
      have h1 : b = x := by cases hb with | head _ => rfl | tail _ h => nomatch h
      have h2 : d = x := by cases hd with | head _ => rfl | tail _ h => nomatch h
      exact False.elim (hne (h1.trans h2.symm))
    | cons _ tail =>
      exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le tail.length))

/-- HEADLINE THEOREM (Spherical Tits Building Delta(SL(3, 2)) Exact Girth = 6 -> CAT(1) Criticality). -/
theorem heawood_tits_building_exact_girth_six :
    (∀ a b c : HeawoodVert,
      heawoodAdj a b = true → heawoodAdj b c = true → heawoodAdj c a = false) ∧
    (∀ a b c d : HeawoodVert,
      a ≠ c → b ≠ d →
      heawoodAdj a b = true → heawoodAdj b c = true →
      heawoodAdj c d = true → heawoodAdj d a = false) ∧
    (∀ a b c d e : HeawoodVert,
      heawoodAdj a b = true → heawoodAdj b c = true →
      heawoodAdj c d = true → heawoodAdj d e = true → heawoodAdj e a = false) ∧
    (let v0 : HeawoodVert := ⟨0, nat_le_of_ble_m9 rfl⟩
     let v1 : HeawoodVert := ⟨8, nat_le_of_ble_m9 rfl⟩
     let v2 : HeawoodVert := ⟨3, nat_le_of_ble_m9 rfl⟩
     let v3 : HeawoodVert := ⟨7, nat_le_of_ble_m9 rfl⟩
     let v4 : HeawoodVert := ⟨1, nat_le_of_ble_m9 rfl⟩
     let v5 : HeawoodVert := ⟨10, nat_le_of_ble_m9 rfl⟩
     [v0, v1, v2, v3, v4, v5].Nodup ∧
     heawoodAdj v0 v1 = true ∧ heawoodAdj v1 v2 = true ∧ heawoodAdj v2 v3 = true ∧
     heawoodAdj v3 v4 = true ∧ heawoodAdj v4 v5 = true ∧ heawoodAdj v5 v0 = true) := by
  have hreg := heawood_tits_building_regular_and_euler
  have hsym := hreg.1
  have hbip := hreg.2.2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b c hab hbc
    cases hca : heawoodAdj c a with
    | false => rfl
    | true =>
      have h1 := hbip a b hab; have h2 := hbip b c hbc; have h3 := hbip c a hca
      cases natLtDec_m9 a.val 7 with
      | isTrue ha =>
        have hnb := h1.1 ha
        cases natLtDec_m9 c.val 7 with
        | isTrue hc => exact False.elim ((h3.1 hc) ha)
        | isFalse hnc => exact False.elim (hnb (h2.2 hnc))
      | isFalse hna =>
        cases natLtDec_m9 b.val 7 with
        | isTrue hb => exact False.elim ((h2.1 hb) (h3.2 hna))
        | isFalse hnb => exact False.elim (hna (h1.2 hnb))
  · intro a b c d hac hbd hab hbc hcd
    cases hda : heawoodAdj d a with
    | false => rfl
    | true =>
      have had : heawoodAdj a d = true := (hsym a d).trans hda
      have hdc : heawoodAdj d c = true := (hsym d c).trans hcd
      let common := allHeawoodVerts.filter (fun x => heawoodAdj a x && heawoodAdj x c)
      have hb_in : b ∈ common :=
        mem_filter_of_mem_m9 _ (mem_allHeawoodVerts b) (by rw [hab, hbc]; rfl)
      have hd_in : d ∈ common :=
        mem_filter_of_mem_m9 _ (mem_allHeawoodVerts d) (by rw [had, hdc]; rfl)
      have hbad : 2 ≤ 1 := Nat.le_trans (two_distinct_len_ge_two_m9 hb_in hd_in hbd)
                                        (heawood_common_neighbors_le_one a c hac)
      exact False.elim (nat_not_lt_zero 0 (Nat.pred_le_pred hbad))
  · intro a b c d e hab hbc hcd hde
    cases hea : heawoodAdj e a with
    | false => rfl
    | true =>
      have h1 := hbip a b hab; have h2 := hbip b c hbc; have h3 := hbip c d hcd
      have h4 := hbip d e hde; have h5 := hbip e a hea
      cases natLtDec_m9 a.val 7 with
      | isTrue ha =>
        have hnb := h1.1 ha
        cases natLtDec_m9 c.val 7 with
        | isFalse hnc => exact False.elim (hnb (h2.2 hnc))
        | isTrue hc =>
          have hnd := h3.1 hc
          cases natLtDec_m9 e.val 7 with
          | isFalse hne => exact False.elim (hnd (h4.2 hne))
          | isTrue he => exact False.elim ((h5.1 he) ha)
      | isFalse hna =>
        cases natLtDec_m9 b.val 7 with
        | isFalse hnb => exact False.elim (hna (h1.2 hnb))
        | isTrue hb =>
          have hnc := h2.1 hb
          cases natLtDec_m9 d.val 7 with
          | isFalse hnd => exact False.elim (hnc (h3.2 hnd))
          | isTrue hd => exact False.elim ((h4.1 hd) (h5.2 hna))
  · have hnetrue : ∀ n : Nat, natEqBool n n = true := by
      intro n
      induction n with
      | zero => rfl
      | succ k ih => exact ih
    have hfin_ne : ∀ {u v : HeawoodVert}, natEqBool u.val v.val = false → u ≠ v :=
      fun {u v} h heq => by
        rw [heq, hnetrue v.val] at h
        exact Bool.noConfusion h
    refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_
      (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ List.Pairwise.nil)))))
    · intro y hy; cases hy with | head => exact hfin_ne rfl | tail _ h => cases h with | head => exact hfin_ne rfl | tail _ h => cases h with | head => exact hfin_ne rfl | tail _ h => cases h with | head => exact hfin_ne rfl | tail _ h => cases h with | head => exact hfin_ne rfl | tail _ h => nomatch h
    · intro y hy; cases hy with | head => exact hfin_ne rfl | tail _ h => cases h with | head => exact hfin_ne rfl | tail _ h => cases h with | head => exact hfin_ne rfl | tail _ h => cases h with | head => exact hfin_ne rfl | tail _ h => nomatch h
    · intro y hy; cases hy with | head => exact hfin_ne rfl | tail _ h => cases h with | head => exact hfin_ne rfl | tail _ h => cases h with | head => exact hfin_ne rfl | tail _ h => nomatch h
    · intro y hy; cases hy with | head => exact hfin_ne rfl | tail _ h => cases h with | head => exact hfin_ne rfl | tail _ h => nomatch h
    · intro y hy; cases hy with | head => exact hfin_ne rfl | tail _ h => nomatch h
    · intro y hy; nomatch hy

-- =========================================================================
-- 2. Universal Affine Bruhat-Tits Tree Exact Berg-Nikolaev CAT(0) Theorem
-- =========================================================================

private def treeH1_lhs : NatPolyExpr :=
  let a := NatPolyExpr.var 0; let b := NatPolyExpr.var 1
  let c := NatPolyExpr.var 2; let d := NatPolyExpr.var 3; let e := NatPolyExpr.var 4
  .add (.add (.pow (.add (.add a e) c) 2) (.pow (.add (.add b e) d) 2))
       (.mul (.const 4) (.add (.mul a d) (.mul b c)))

private def treeH1_rhs : NatPolyExpr :=
  let a := NatPolyExpr.var 0; let b := NatPolyExpr.var 1
  let c := NatPolyExpr.var 2; let d := NatPolyExpr.var 3; let e := NatPolyExpr.var 4
  .add (.add (.pow (.add (.add a e) d) 2) (.pow (.add (.add b e) c) 2))
       (.mul (.mul (.const 2) (.add a b)) (.add c d))

private def treeH2_lhs : NatPolyExpr :=
  let a := NatPolyExpr.var 0; let b := NatPolyExpr.var 1
  let c := NatPolyExpr.var 2; let d := NatPolyExpr.var 3; let e := NatPolyExpr.var 4
  .add (.add (.pow (.add a c) 2) (.pow (.add b d) 2))
       (.mul (.const 4)
             (.add (.add (.mul e e) (.mul e (.add (.add (.add a b) c) d)))
                   (.add (.mul a d) (.mul b c))))

private def treeH2_rhs : NatPolyExpr :=
  let a := NatPolyExpr.var 0; let b := NatPolyExpr.var 1
  let c := NatPolyExpr.var 2; let d := NatPolyExpr.var 3; let e := NatPolyExpr.var 4
  .add (.add (.pow (.add (.add a e) d) 2) (.pow (.add (.add b e) c) 2))
       (.mul (.mul (.const 2) (.add (.add a e) b)) (.add (.add c e) d))

private def treeH3_rhs : NatPolyExpr :=
  let a := NatPolyExpr.var 0; let b := NatPolyExpr.var 1
  let c := NatPolyExpr.var 2; let d := NatPolyExpr.var 3; let e := NatPolyExpr.var 4
  .add (.add (.pow (.add a d) 2) (.pow (.add b c) 2))
       (.mul (.mul (.const 2) (.add (.add a e) b)) (.add (.add c e) d))

/-- HEADLINE THEOREM (Universal Metric-Tree H-Configuration Berg-Nikolaev CAT(0) Theorem). -/
theorem tree_h_config_obeys_berg_nikolaev_cat0 (a b c d e : Nat) :
    ((a + e + c) ^ 2 + (b + e + d) ^ 2 ≤
      (a + e + d) ^ 2 + (b + e + c) ^ 2 + 2 * (a + b) * (c + d)) ∧
    ((a + c) ^ 2 + (b + d) ^ 2 ≤
      (a + e + d) ^ 2 + (b + e + c) ^ 2 + 2 * (a + e + b) * (c + e + d)) ∧
    ((a + e + c) ^ 2 + (b + e + d) ^ 2 ≤
      (a + d) ^ 2 + (b + c) ^ 2 + 2 * (a + e + b) * (c + e + d)) := by
  have h1 : ((a + e + c) ^ 2 + (b + e + d) ^ 2) + 4 * (a * d + b * c) =
            (a + e + d) ^ 2 + (b + e + c) ^ 2 + 2 * (a + b) * (c + d) :=
    nat_mpoly_eq [a, b, c, d, e] treeH1_lhs treeH1_rhs rfl
  have h2 : ((a + c) ^ 2 + (b + d) ^ 2) + 4 * ((e * e + e * (a + b + c + d)) + (a * d + b * c)) =
            (a + e + d) ^ 2 + (b + e + c) ^ 2 + 2 * (a + e + b) * (c + e + d) :=
    nat_mpoly_eq [a, b, c, d, e] treeH2_lhs treeH2_rhs rfl
  have h3 : ((a + e + c) ^ 2 + (b + e + d) ^ 2) + 4 * (a * d + b * c) =
            (a + d) ^ 2 + (b + c) ^ 2 + 2 * (a + e + b) * (c + e + d) :=
    nat_mpoly_eq [a, b, c, d, e] treeH1_lhs treeH3_rhs rfl
  exact ⟨by rw [← h1]; exact nat_le_add_right _ _,
         by rw [← h2]; exact nat_le_add_right _ _,
         by rw [← h3]; exact nat_le_add_right _ _⟩

-- =========================================================================
-- 3. End-to-End Literal-Permutation Complex S_2(A_5) = A_2(A_5) (60 Elements!)
-- =========================================================================

abbrev Perm5 := List Nat

def p5Id : Perm5 := [0, 1, 2, 3, 4]

def p5Mul (p q : Perm5) : Perm5 :=
  q.map (fun i => listGetD p i 0)

def p5IsBij (p : Perm5) : Bool :=
  p.length == 5 && [0, 1, 2, 3, 4].all (fun k => p.contains k)

def p5InvCount (p : Perm5) : Nat :=
  let pairs := [0, 1, 2, 3, 4].flatMap (fun i => [0, 1, 2, 3, 4].map (fun j => (i, j)))
  (pairs.filter (fun (i, j) => Nat.ble (i + 1) j && Nat.ble (listGetD p j 0 + 1) (listGetD p i 0))).length

def p5IsEven (p : Perm5) : Bool :=
  p5IsBij p && (p5InvCount p % 2 == 0)

def p5IsOrder2 (p : Perm5) : Bool :=
  p != p5Id && p5Mul p p == p5Id

def p5SubgroupValid (H : List Perm5) : Bool :=
  H.all p5IsEven &&
  H.contains p5Id &&
  isNodupBool_m9 H &&
  H.all (fun a => H.all (fun b => H.contains (p5Mul a b))) &&
  H.all (fun a => H.any (fun b => p5Mul a b == p5Id)) &&
  H.all (fun a => a == p5Id || p5IsOrder2 a)

def p5SetSubset (H1 H2 : List Perm5) : Bool :=
  H1.all (fun a => H2.contains a)

def p5SetStrictSubset (H1 H2 : List Perm5) : Bool :=
  p5SetSubset H1 H2 && !(p5SetSubset H2 H1)

def p5SetEq (H1 H2 : List Perm5) : Bool :=
  p5SetSubset H1 H2 && p5SetSubset H2 H1

def a5Involutions : List Perm5 :=
  [ [0, 2, 1, 4, 3], [0, 3, 4, 1, 2], [0, 4, 3, 2, 1],
    [2, 1, 0, 4, 3], [3, 1, 4, 0, 2], [4, 1, 3, 2, 0],
    [1, 0, 2, 4, 3], [3, 4, 2, 0, 1], [4, 3, 2, 1, 0],
    [1, 0, 4, 3, 2], [2, 4, 0, 3, 1], [4, 2, 1, 3, 0],
    [1, 0, 3, 2, 4], [2, 3, 0, 1, 4], [3, 2, 1, 0, 4] ]

def a5Sylow2Subgroups : List (List Perm5) :=
  [ [p5Id, [0, 2, 1, 4, 3], [0, 3, 4, 1, 2], [0, 4, 3, 2, 1]],
    [p5Id, [2, 1, 0, 4, 3], [3, 1, 4, 0, 2], [4, 1, 3, 2, 0]],
    [p5Id, [1, 0, 2, 4, 3], [3, 4, 2, 0, 1], [4, 3, 2, 1, 0]],
    [p5Id, [1, 0, 4, 3, 2], [2, 4, 0, 3, 1], [4, 2, 1, 3, 0]],
    [p5Id, [1, 0, 3, 2, 4], [2, 3, 0, 1, 4], [3, 2, 1, 0, 4]] ]

def a5All2Subgroups : List (List Perm5) :=
  a5Sylow2Subgroups ++ a5Involutions.map (fun g => [p5Id, g])

def allSubgroupsPairwiseDistinct (Hs : List (List Perm5)) : Bool :=
  let idxs := List.range Hs.length
  idxs.all (fun i => idxs.all (fun j => i == j || !(p5SetEq (listGetD Hs i []) (listGetD Hs j []))))

/-- All 60 even permutations of `{0, 1, 2, 3, 4}` generated inside the Lean kernel! -/
def allA5Elems : List Perm5 :=
  let r5 := [0, 1, 2, 3, 4]
  (r5.flatMap (fun a =>
    (r5.filter (· != a)).flatMap (fun b =>
      (r5.filter (fun x => x != a && x != b)).flatMap (fun c =>
        (r5.filter (fun x => x != a && x != b && x != c)).flatMap (fun d =>
          (r5.filter (fun x => x != a && x != b && x != c && x != d)).map
            (fun e => [a, b, c, d, e])))))).filter p5IsEven

/-- HEADLINE EXTENSION THEOREM (`a5_all_60_even_perms_and_2subgroups_exhaustive`):
    Constructs all 60 elements of `A_5`, verifies zero elements of order 4 (`g^4 = 1 -> g^2 = 1`),
    verifies `a5Involutions` is the exact set of all 15 non-identity 2-elements of `A_5`, and proves
    exhaustively that `a5All2Subgroups` (20 subgroups) is the COMPLETE Brown & Quillen poset
    `S_2(A_5) = A_2(A_5)`! -/
theorem a5_all_60_even_perms_and_2subgroups_exhaustive :
    allA5Elems.length = 60 ∧
    isNodupBool_m9 allA5Elems = true ∧
    (allA5Elems.filter (fun g => p5Mul (p5Mul g g) (p5Mul g g) == p5Id)).length = 16 ∧
    (allA5Elems.filter p5IsOrder2).length = 15 ∧
    a5Involutions.all (fun g => (allA5Elems.filter p5IsOrder2).contains g) = true ∧
    a5Involutions.all (fun x => a5Involutions.all (fun y =>
      x == y || p5Mul (p5Mul x y) (p5Mul x y) != p5Id ||
      a5Sylow2Subgroups.any (fun V => p5SetSubset [p5Id, x, y, p5Mul x y] V))) = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- HEADLINE THEOREM (End-to-End Literal-Permutation Complex S_2(A_5) = A_2(A_5)):
    `f = (20, 15, 0)`, `chi(S_2(A_5)) = 20 - 15 = 5 === 1 (mod 4 = |A_5|_2)`. -/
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
    (((f0 : Int) - (f1 : Int) + (f2 : Int) - 1) % 4 = 0) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Stage IV Arithmetic Certificate: Quillen Homotopy Equivalence Euler & Sylow Match
    on `PSL(2, 7) ~= GL(3, F_2)`: `chi(S_2) = 77 - 231 + 147 = -7 = 14 - 21 = chi(Delta(SL(3,2))) === 1 mod 8`. -/
theorem cert_quillen_homotopy_psl2_7_euler :
    let chi_S2 : Int := (77 : Int) - 231 + 147
    let chi_Tits : Int := (14 : Int) - 21
    chi_S2 = -7 ∧
    chi_S2 = chi_Tits ∧
    (chi_S2 - 1) % 8 = 0 ∧
    (1 : Int) - 8 + 0 = chi_S2 :=
  ⟨rfl, rfl, rfl, rfl⟩

-- =========================================================================
-- 4. End-to-End 168-Element GL(3, F_2) ~= PSL(2, 7): All 77 2-Subgroups,
--    Generic Whitehead Collapse Euler Invariance, 189-Step Simplicial Collapse
--    (77, 231, 147) -> (35, 42, 0), and Delta(B_2) ~= Delta(A_2) ~= Subdiv(Heawood)!
-- =========================================================================

abbrev Mat3F2 := Nat × Nat × Nat

def rBitF2 (r c : Nat) : Nat :=
  if c == 0 then r % 2 else if c == 1 then (r / 2) % 2 else (r / 4) % 2

def mat3Id : Mat3F2 := (1, 2, 4)

def mat3Det (m : Mat3F2) : Nat :=
  let (r0, r1, r2) := m
  let a := rBitF2 r0 0; let b := rBitF2 r0 1; let c := rBitF2 r0 2
  let d := rBitF2 r1 0; let e := rBitF2 r1 1; let f := rBitF2 r1 2
  let g := rBitF2 r2 0; let h := rBitF2 r2 1; let i := rBitF2 r2 2
  (a * ((e * i + f * h) % 2) + b * ((d * i + f * g) % 2) + c * ((d * h + e * g) % 2)) % 2

def rowMulF2 (r : Nat) (b : Mat3F2) : Nat :=
  let (b0, b1, b2) := b
  let x0 := rBitF2 r 0; let x1 := rBitF2 r 1; let x2 := rBitF2 r 2
  let c0 := (x0 * rBitF2 b0 0 + x1 * rBitF2 b1 0 + x2 * rBitF2 b2 0) % 2
  let c1 := (x0 * rBitF2 b0 1 + x1 * rBitF2 b1 1 + x2 * rBitF2 b2 1) % 2
  let c2 := (x0 * rBitF2 b0 2 + x1 * rBitF2 b1 2 + x2 * rBitF2 b2 2) % 2
  c0 + 2 * c1 + 4 * c2

def mat3Mul (a b : Mat3F2) : Mat3F2 :=
  let (a0, a1, a2) := a
  (rowMulF2 a0 b, rowMulF2 a1 b, rowMulF2 a2 b)

def isGL3F2 (m : Mat3F2) : Bool :=
  let (r0, r1, r2) := m
  Nat.ble (r0 + 1) 8 && Nat.ble (r1 + 1) 8 && Nat.ble (r2 + 1) 8 && (mat3Det m == 1)

def is2EltGL3 (m : Mat3F2) : Bool :=
  let m2 := mat3Mul m m
  mat3Mul m2 m2 == mat3Id

def allGL3F2 : List Mat3F2 :=
  let rows8 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7]
  rows8.flatMap (fun r0 =>
    rows8.flatMap (fun r1 =>
      (rows8.filter (fun r2 => mat3Det (r0, r1, r2) == 1)).map (fun r2 => (r0, r1, r2))))

def all2EltsGL3 : List Mat3F2 := allGL3F2.filter is2EltGL3

/-- HEADLINE EXTENSION THEOREM (`gl3_and_2elts_card`):
    Exact kernel enumeration of all 168 matrices in `GL(3, F_2)` and all 64 2-elements! -/
theorem gl3_and_2elts_card : allGL3F2.length = 168 ∧ all2EltsGL3.length = 64 :=
  ⟨rfl, rfl⟩

def s2GL3Subgroups : List (List Mat3F2) := [
  [(1,2,4), (1,2,5)],
  [(1,2,4), (1,2,6)],
  [(1,2,4), (1,2,7)],
  [(1,2,4), (1,3,4)],
  [(1,2,4), (1,3,5)],
  [(1,2,4), (1,4,2)],
  [(1,2,4), (1,5,3)],
  [(1,2,4), (1,6,4)],
  [(1,2,4), (1,7,4)],
  [(1,2,4), (2,1,4)],
  [(1,2,4), (2,1,7)],
  [(1,2,4), (3,2,4)],
  [(1,2,4), (3,2,6)],
  [(1,2,4), (4,2,1)],
  [(1,2,4), (4,7,1)],
  [(1,2,4), (5,2,4)],
  [(1,2,4), (5,6,4)],
  [(1,2,4), (6,2,3)],
  [(1,2,4), (6,5,4)],
  [(1,2,4), (7,2,4)],
  [(1,2,4), (7,4,2)],
  [(1,2,4), (1,2,5), (1,2,6), (1,2,7)],
  [(1,2,4), (1,2,5), (1,3,4), (1,3,5)],
  [(1,2,4), (1,2,5), (1,3,6), (1,3,7)],
  [(1,2,4), (1,2,6), (3,2,4), (3,2,6)],
  [(1,2,4), (1,2,6), (3,2,5), (3,2,7)],
  [(1,2,4), (1,2,7), (2,1,4), (2,1,7)],
  [(1,2,4), (1,2,7), (2,1,5), (2,1,6)],
  [(1,2,4), (1,3,4), (1,6,4), (1,7,4)],
  [(1,2,4), (1,3,4), (1,6,5), (1,7,5)],
  [(1,2,4), (1,3,5), (1,4,2), (1,5,3)],
  [(1,2,4), (1,3,5), (1,4,3), (1,5,2)],
  [(1,2,4), (1,4,2), (7,2,4), (7,4,2)],
  [(1,2,4), (1,4,2), (7,3,5), (7,5,3)],
  [(1,2,4), (1,5,3), (6,2,3), (6,5,4)],
  [(1,2,4), (1,5,3), (6,3,2), (6,4,5)],
  [(1,2,4), (1,6,4), (5,2,4), (5,6,4)],
  [(1,2,4), (1,6,4), (5,3,4), (5,7,4)],
  [(1,2,4), (1,7,4), (4,2,1), (4,7,1)],
  [(1,2,4), (1,7,4), (4,3,1), (4,6,1)],
  [(1,2,4), (2,1,4), (5,6,4), (6,5,4)],
  [(1,2,4), (2,1,4), (5,6,7), (6,5,7)],
  [(1,2,4), (2,1,7), (4,7,1), (7,4,2)],
  [(1,2,4), (2,1,7), (4,7,2), (7,4,1)],
  [(1,2,4), (2,4,7), (4,7,1), (7,1,2)],
  [(1,2,4), (2,5,4), (5,6,4), (6,1,4)],
  [(1,2,4), (2,6,3), (5,1,3), (6,5,4)],
  [(1,2,4), (2,7,1), (4,1,7), (7,4,2)],
  [(1,2,4), (3,2,4), (5,2,4), (7,2,4)],
  [(1,2,4), (3,2,4), (5,2,6), (7,2,6)],
  [(1,2,4), (3,2,6), (4,2,1), (6,2,3)],
  [(1,2,4), (3,2,6), (4,2,3), (6,2,1)],
  [(1,2,4), (3,4,2), (5,4,2), (7,2,4)],
  [(1,2,4), (3,5,1), (4,5,6), (6,2,3)],
  [(1,2,4), (3,6,4), (5,2,4), (7,6,4)],
  [(1,2,4), (3,7,6), (4,2,1), (6,7,3)],
  [(1,2,4), (1,2,5), (1,2,6), (1,2,7), (1,3,4), (1,3,5), (1,3,6), (1,3,7)],
  [(1,2,4), (1,2,5), (1,2,6), (1,2,7), (2,1,4), (2,1,5), (2,1,6), (2,1,7)],
  [(1,2,4), (1,2,5), (1,2,6), (1,2,7), (3,2,4), (3,2,5), (3,2,6), (3,2,7)],
  [(1,2,4), (1,2,5), (1,3,4), (1,3,5), (1,4,2), (1,4,3), (1,5,2), (1,5,3)],
  [(1,2,4), (1,2,5), (1,3,4), (1,3,5), (1,6,4), (1,6,5), (1,7,4), (1,7,5)],
  [(1,2,4), (1,2,6), (3,2,4), (3,2,6), (4,2,1), (4,2,3), (6,2,1), (6,2,3)],
  [(1,2,4), (1,2,6), (3,2,4), (3,2,6), (5,2,4), (5,2,6), (7,2,4), (7,2,6)],
  [(1,2,4), (1,2,7), (2,1,4), (2,1,7), (4,7,1), (4,7,2), (7,4,1), (7,4,2)],
  [(1,2,4), (1,2,7), (2,1,4), (2,1,7), (5,6,4), (5,6,7), (6,5,4), (6,5,7)],
  [(1,2,4), (1,3,4), (1,6,4), (1,7,4), (4,2,1), (4,3,1), (4,6,1), (4,7,1)],
  [(1,2,4), (1,3,4), (1,6,4), (1,7,4), (5,2,4), (5,3,4), (5,6,4), (5,7,4)],
  [(1,2,4), (1,3,5), (1,4,2), (1,5,3), (6,2,3), (6,3,2), (6,4,5), (6,5,4)],
  [(1,2,4), (1,3,5), (1,4,2), (1,5,3), (7,2,4), (7,3,5), (7,4,2), (7,5,3)],
  [(1,2,4), (1,4,2), (2,1,7), (2,7,1), (4,1,7), (4,7,1), (7,2,4), (7,4,2)],
  [(1,2,4), (1,4,2), (3,2,4), (3,4,2), (5,2,4), (5,4,2), (7,2,4), (7,4,2)],
  [(1,2,4), (1,5,3), (2,1,4), (2,6,3), (5,1,3), (5,6,4), (6,2,3), (6,5,4)],
  [(1,2,4), (1,5,3), (3,2,6), (3,5,1), (4,2,1), (4,5,6), (6,2,3), (6,5,4)],
  [(1,2,4), (1,6,4), (2,1,4), (2,5,4), (5,2,4), (5,6,4), (6,1,4), (6,5,4)],
  [(1,2,4), (1,6,4), (3,2,4), (3,6,4), (5,2,4), (5,6,4), (7,2,4), (7,6,4)],
  [(1,2,4), (1,7,4), (2,1,7), (2,4,7), (4,2,1), (4,7,1), (7,1,2), (7,4,2)],
  [(1,2,4), (1,7,4), (3,2,6), (3,7,6), (4,2,1), (4,7,1), (6,2,3), (6,7,3)]
]

def isValid2SubgroupGL3 (H : List Mat3F2) : Bool :=
  Nat.ble 2 H.length &&
  H.contains mat3Id &&
  isNodupBool_m9 H &&
  H.all (fun x => isGL3F2 x && is2EltGL3 x) &&
  H.all (fun x => H.all (fun y => H.contains (mat3Mul x y)))

def matSetSub (A B : List Mat3F2) : Bool := A.all (fun x => B.contains x)
def matSetStrictSub (A B : List Mat3F2) : Bool := Nat.ble (A.length + 1) B.length && matSetSub A B
def matSetEq (A B : List Mat3F2) : Bool := (A.length == B.length) && matSetSub A B

def c2GL3Subs : List (List Mat3F2) := s2GL3Subgroups.filter (fun H => H.length == 2)
def c4GL3Subs : List (List Mat3F2) := s2GL3Subgroups.filter (fun H => H.length == 4 && H.any (fun x => mat3Mul x x != mat3Id))
def v4GL3Subs : List (List Mat3F2) := s2GL3Subgroups.filter (fun H => H.length == 4 && H.all (fun x => mat3Mul x x == mat3Id))
def d8GL3Subs : List (List Mat3F2) := s2GL3Subgroups.filter (fun H => H.length == 8)

def idx77 : List Nat := List.range 77

def s2GL3ExhaustivenessCert : Bool :=
  let nonId2 := all2EltsGL3.filter (fun x => x != mat3Id)
  let invs := nonId2.filter (fun x => mat3Mul x x == mat3Id)
  let ord4s := nonId2.filter (fun x => mat3Mul x x != mat3Id)
  invs.all (fun x => c2GL3Subs.any (fun C => matSetEq [mat3Id, x] C)) &&
  ord4s.all (fun y =>
    let y2 := mat3Mul y y; let y3 := mat3Mul y2 y
    c4GL3Subs.any (fun C => matSetEq [mat3Id, y, y2, y3] C)) &&
  invs.all (fun x => invs.all (fun b =>
    x == b || mat3Mul (mat3Mul x b) (mat3Mul x b) != mat3Id ||
    v4GL3Subs.any (fun V => matSetSub V [mat3Id, x, b, mat3Mul x b]))) &&
  v4GL3Subs.all (fun V => invs.all (fun c =>
    V.contains c || V.any (fun v => mat3Mul (mat3Mul v c) (mat3Mul v c) != mat3Id))) &&
  c4GL3Subs.all (fun C => nonId2.all (fun c =>
    C.contains c ||
    C.any (fun u => !(is2EltGL3 (mat3Mul u c))) ||
    let gen := C ++ C.map (fun u => mat3Mul u c)
    d8GL3Subs.any (fun D => matSetSub D gen))) &&
  d8GL3Subs.all (fun D => nonId2.all (fun d' =>
    D.contains d' || D.any (fun u => !(is2EltGL3 (mat3Mul u d')))))

/-- HEADLINE EXTENSION THEOREM (`s2_gl3_valid_distinct_and_exhaustive_cert`):
    Zero-axiom kernel verification of all 77 non-trivial 2-subgroups of `GL(3, F_2) ~= PSL(2, 7)`
    (`21 C_2 + 21 C_4 + 14 V_4 + 21 D_8`, contrasting Brown `|S_2| = 77` with Quillen `|A_2| = 35`)
    together with the 3,150-pair subgroup-extension exhaustiveness certificate! -/
theorem s2_gl3_valid_distinct_and_exhaustive_cert :
    s2GL3Subgroups.length = 77 ∧
    c2GL3Subs.length = 21 ∧ c4GL3Subs.length = 21 ∧ v4GL3Subs.length = 14 ∧ d8GL3Subs.length = 21 ∧
    s2GL3Subgroups.all isValid2SubgroupGL3 = true ∧
    idx77.all (fun i => idx77.all (fun j =>
      i == j || !(matSetEq (listGetD s2GL3Subgroups i []) (listGetD s2GL3Subgroups j [])))) = true ∧
    s2GL3ExhaustivenessCert = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

abbrev Simplex := List Nat
abbrev SimpComplex := List Simplex

def simpSign (s : Simplex) : Int :=
  match natEqBool (s.length % 2) 1 with
  | true => 1
  | false => -1

def eulerSum : SimpComplex → Int
  | [] => 0
  | s :: rest => simpSign s + eulerSum rest

inductive RemoveOne (x : Simplex) : SimpComplex → SimpComplex → Prop where
  | head (xs : SimpComplex) : RemoveOne x (x :: xs) xs
  | tail (y : Simplex) {xs ys : SimpComplex} : RemoveOne x xs ys → RemoveOne x (y :: xs) (y :: ys)

theorem removeOne_euler {x : Simplex} {K K' : SimpComplex} (h : RemoveOne x K K') :
    eulerSum K = simpSign x + eulerSum K' := by
  induction h with
  | head _ => rfl
  | tail y _ ih =>
    dsimp only [eulerSum]
    rw [ih]
    exact mpoly_eq [simpSign y, simpSign x, _]
      (.add (.var 0) (.add (.var 1) (.var 2)))
      (.add (.var 1) (.add (.var 0) (.var 2))) rfl

def ElemCollapse (K : SimpComplex) (σ τ : Simplex) (K' : SimpComplex) : Prop :=
  isNodupBool_m9 K = true ∧
  σ.length > 0 ∧
  τ.length = σ.length + 1 ∧
  σ.all (fun v => τ.contains v) = true ∧
  (∀ ρ, ρ ∈ K → σ.all (fun v => ρ.contains v) = true → ρ = σ ∨ ρ = τ) ∧
  ∃ K1, RemoveOne τ K K1 ∧ RemoveOne σ K1 K'

private theorem simpSign_succ_cancel (σ τ : Simplex) (hlen : τ.length = σ.length + 1) :
    simpSign σ + simpSign τ = 0 := by
  dsimp only [simpSign]
  rw [hlen]
  rcases nat_mod_two_step σ.length with ⟨h0, h1⟩ | ⟨h1, h0⟩
  · rw [h0, h1]; rfl
  · rw [h1, h0]; rfl

/-- HEADLINE EXTENSION THEOREM (`elemCollapse_preserves_euler`):
    Every Whitehead elementary collapse `(σ, τ)` (`dim τ = dim σ + 1`) preserves `eulerSum`! -/
theorem elemCollapse_preserves_euler {K : SimpComplex} {σ τ : Simplex} {K' : SimpComplex}
    (hc : ElemCollapse K σ τ K') : eulerSum K' = eulerSum K := by
  rcases hc with ⟨_, _, hlen, _, _, K1, hremT, hremS⟩
  have h1 := removeOne_euler hremT
  have h2 := removeOne_euler hremS
  have hcancel := simpSign_succ_cancel σ τ hlen
  rw [h1, h2]
  have hid : simpSign τ + (simpSign σ + eulerSum K') = (simpSign σ + simpSign τ) + eulerSum K' :=
    mpoly_eq [simpSign σ, simpSign τ, eulerSum K']
      (.add (.var 1) (.add (.var 0) (.var 2)))
      (.add (.add (.var 0) (.var 1)) (.var 2)) rfl
  rw [hid, hcancel, int_zero_add]

inductive CollapsesTo : SimpComplex → SimpComplex → Prop where
  | refl (K : SimpComplex) : CollapsesTo K K
  | step {K K1 K2 : SimpComplex} {σ τ : Simplex} :
      ElemCollapse K σ τ K1 → CollapsesTo K1 K2 → CollapsesTo K K2

/-- HEADLINE EXTENSION THEOREM (`collapsesTo_preserves_euler`):
    Any multi-step Whitehead simplicial collapse sequence preserves `eulerSum`! -/
theorem collapsesTo_preserves_euler {K K' : SimpComplex} (h : CollapsesTo K K') :
    eulerSum K' = eulerSum K := by
  induction h with
  | refl _ => rfl
  | step hc _ ih => rw [ih, elemCollapse_preserves_euler hc]

private def flatMap_m9 {α β : Type} (f : α → List β) : List α → List β
  | [] => []
  | x :: xs => f x ++ flatMap_m9 f xs

private def range_m9 : Nat → List Nat
  | 0 => []
  | n + 1 => range_m9 n ++ [n]

def matTo2EltIdx (m : Mat3F2) : Nat :=
  let rec go : List Mat3F2 → Nat → Nat
    | [], _ => 999
    | x :: xs, idx => if x == m then idx else go xs (idx + 1)
  go all2EltsGL3 0

def insertSortedNat_m9 (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
    match Nat.ble x y with
    | true => x :: y :: ys
    | false => y :: insertSortedNat_m9 x ys

def subToSortedIdxs (H : List Mat3F2) : List Nat :=
  H.foldr (fun m acc => insertSortedNat_m9 (matTo2EltIdx m) acc) []

def s2Masks : List (List Nat) := s2GL3Subgroups.map subToSortedIdxs

def sortedSubFuel_m9 : Nat → List Nat → List Nat → Bool
  | 0, [], _ => true
  | 0, _ :: _, _ => false
  | _ + 1, [], _ => true
  | _ + 1, _ :: _, [] => false
  | fuel + 1, a :: as, b :: bs =>
    match Nat.beq a b with
    | true => sortedSubFuel_m9 fuel as bs
    | false =>
      match Nat.ble a b with
      | true => false
      | false => sortedSubFuel_m9 fuel (a :: as) bs

def maskStrictSub (m1 m2 : List Nat) : Bool :=
  Nat.ble (m1.length + 1) m2.length && sortedSubFuel_m9 20 m1 m2

structure Complex2D where
  verts : List Nat
  edges : List (Nat × Nat)
  tris  : List (Nat × Nat × Nat)

def edgeInTri (e : Nat × Nat) (t : Nat × Nat × Nat) : Bool :=
  let (a, b) := e; let (x, y, z) := t
  (a == x && b == y) || (a == x && b == z) || (a == y && b == z)

def vertInEdge (v : Nat) (e : Nat × Nat) : Bool :=
  v == e.1 || v == e.2

def euler2D (C : Complex2D) : Int :=
  (C.verts.length : Int) - (C.edges.length : Int) + (C.tris.length : Int)

def hasUniqueTri (tris : List (Nat × Nat × Nat)) (e : Nat × Nat) : Bool :=
  let rec count : List (Nat × Nat × Nat) → Nat → Bool
    | [], c => c == 1
    | t :: ts, c =>
      if edgeInTri e t then
        if c == 1 then false else count ts (c + 1)
      else count ts c
  count tris 0

def hasUniqueEdge (edges : List (Nat × Nat)) (v : Nat) : Bool :=
  let rec count : List (Nat × Nat) → Nat → Bool
    | [], c => c == 1
    | e :: es, c =>
      if vertInEdge v e then
        if c == 1 then false else count es (c + 1)
      else count es c
  count edges 0

def validEdgeTriBatch (C : Complex2D) (ps : List ((Nat × Nat) × (Nat × Nat × Nat))) : Bool :=
  isNodupBool_m9 (ps.map Prod.fst) &&
  isNodupBool_m9 (ps.map Prod.snd) &&
  ps.all (fun (e, t) =>
    C.edges.contains e &&
    C.tris.contains t &&
    edgeInTri e t &&
    hasUniqueTri C.tris e)

def applyEdgeTriBatch (C : Complex2D) (ps : List ((Nat × Nat) × (Nat × Nat × Nat))) : Complex2D :=
  let remE := ps.map Prod.fst
  let remT := ps.map Prod.snd
  { verts := C.verts,
    edges := C.edges.filter (fun e => !(remE.contains e)),
    tris  := C.tris.filter  (fun t => !(remT.contains t)) }

def validLeafBatch (C : Complex2D) (ps : List (Nat × (Nat × Nat))) : Bool :=
  C.tris.isEmpty &&
  isNodupBool_m9 (ps.map Prod.fst) &&
  isNodupBool_m9 (ps.map Prod.snd) &&
  ps.all (fun (v, e) =>
    C.verts.contains v &&
    C.edges.contains e &&
    vertInEdge v e &&
    hasUniqueEdge C.edges v)

def applyLeafBatch (C : Complex2D) (ps : List (Nat × (Nat × Nat))) : Complex2D :=
  let remV := ps.map Prod.fst
  let remE := ps.map Prod.snd
  { verts := C.verts.filter (fun v => !(remV.contains v)),
    edges := C.edges.filter (fun e => !(remE.contains e)),
    tris  := C.tris }

theorem maskStrictSub_iff_literal_setStrictSub :
    idx77.all (fun i => idx77.all (fun j =>
      maskStrictSub (listGetD s2Masks i []) (listGetD s2Masks j []) ==
      matSetStrictSub (listGetD s2GL3Subgroups i []) (listGetD s2GL3Subgroups j []))) = true :=
  rfl

def s2Edges : List (Nat × Nat) :=
  flatMap_m9 (fun i =>
    let mi := listGetD s2Masks i []
    (idx77.filter (fun j => maskStrictSub mi (listGetD s2Masks j []))).map (fun j => (i, j))) idx77

def s2Tris : List (Nat × Nat × Nat) :=
  flatMap_m9 (fun (i, j) =>
    let mj := listGetD s2Masks j []
    (idx77.filter (fun k => maskStrictSub mj (listGetD s2Masks k []))).map (fun k => (i, j, k))) s2Edges

def s2Complex0 : Complex2D := { verts := idx77, edges := s2Edges, tris := s2Tris }

def collapseBatch1 : List ((Nat × Nat) × (Nat × Nat × Nat)) := [((0,23), (0,23,56)), ((1,25), (1,25,58)), ((2,27), (2,27,57)), ((3,29), (3,29,60)), ((4,31), (4,31,59)), ((5,33), (5,33,68)), ((6,35), (6,35,67)), ((7,37), (7,37,66)), ((8,39), (8,39,65)), ((9,41), (9,41,64)), ((10,43), (10,43,63)), ((11,49), (11,49,62)), ((12,51), (12,51,61)), ((13,55), (13,55,76)), ((14,44), (14,44,75)), ((15,54), (15,54,74)), ((16,45), (16,45,73)), ((17,53), (17,53,72)), ((18,46), (18,46,71)), ((19,52), (19,52,70)), ((20,47), (20,47,69))]
def collapseBatch2 : List ((Nat × Nat) × (Nat × Nat × Nat)) := [((0,57), (0,21,57)), ((0,58), (0,21,58)), ((0,59), (0,22,59)), ((0,60), (0,22,60)), ((1,56), (1,21,56)), ((1,57), (1,21,57)), ((1,61), (1,24,61)), ((1,62), (1,24,62)), ((2,56), (2,21,56)), ((2,58), (2,21,58)), ((2,63), (2,26,63)), ((2,64), (2,26,64)), ((3,56), (3,22,56)), ((3,59), (3,22,59)), ((3,65), (3,28,65)), ((3,66), (3,28,66)), ((4,56), (4,22,56)), ((4,60), (4,22,60)), ((4,67), (4,30,67)), ((4,68), (4,30,68)), ((5,59), (5,30,59)), ((5,67), (5,30,67)), ((5,69), (5,32,69)), ((5,70), (5,32,70)), ((6,59), (6,30,59)), ((6,68), (6,30,68)), ((6,71), (6,34,71)), ((6,72), (6,34,72)), ((7,60), (7,28,60)), ((7,65), (7,28,65)), ((7,73), (7,36,73)), ((7,74), (7,36,74)), ((8,60), (8,28,60)), ((8,66), (8,28,66)), ((8,75), (8,38,75)), ((8,76), (8,38,76)), ((9,57), (9,26,57)), ((9,63), (9,26,63)), ((9,71), (9,40,71)), ((9,73), (9,40,73)), ((10,57), (10,26,57)), ((10,64), (10,26,64)), ((10,69), (10,42,69)), ((10,75), (10,42,75)), ((11,58), (11,24,58)), ((11,61), (11,24,61)), ((11,70), (11,48,70)), ((11,74), (11,48,74)), ((12,58), (12,24,58)), ((12,62), (12,24,62)), ((12,72), (12,50,72)), ((12,76), (12,50,76)), ((13,61), (13,50,61)), ((13,65), (13,38,65)), ((13,72), (13,50,72)), ((13,75), (13,38,75)), ((14,63), (14,42,63)), ((14,65), (14,38,65)), ((14,69), (14,42,69)), ((14,76), (14,38,76)), ((15,62), (15,48,62)), ((15,66), (15,36,66)), ((15,70), (15,48,70)), ((15,73), (15,36,73)), ((16,64), (16,40,64)), ((16,66), (16,36,66)), ((16,71), (16,40,71)), ((16,74), (16,36,74)), ((17,61), (17,50,61)), ((17,67), (17,34,67)), ((17,71), (17,34,71)), ((17,76), (17,50,76)), ((18,64), (18,40,64)), ((18,67), (18,34,67)), ((18,72), (18,34,72)), ((18,73), (18,40,73)), ((19,62), (19,48,62)), ((19,68), (19,32,68)), ((19,69), (19,32,69)), ((19,74), (19,48,74)), ((20,63), (20,42,63)), ((20,68), (20,32,68)), ((20,70), (20,32,70)), ((20,75), (20,42,75))]
def collapseBatch3 : List ((Nat × Nat) × (Nat × Nat × Nat)) := [((0,21), (0,21,56)), ((0,22), (0,22,56)), ((1,21), (1,21,58)), ((1,24), (1,24,58)), ((2,21), (2,21,57)), ((2,26), (2,26,57)), ((3,22), (3,22,60)), ((3,28), (3,28,60)), ((4,22), (4,22,59)), ((4,30), (4,30,59)), ((5,30), (5,30,68)), ((5,32), (5,32,68)), ((6,30), (6,30,67)), ((6,34), (6,34,67)), ((7,28), (7,28,66)), ((7,36), (7,36,66)), ((8,28), (8,28,65)), ((8,38), (8,38,65)), ((9,26), (9,26,64)), ((9,40), (9,40,64)), ((10,26), (10,26,63)), ((10,42), (10,42,63)), ((11,24), (11,24,62)), ((11,48), (11,48,62)), ((12,24), (12,24,61)), ((12,50), (12,50,61)), ((13,38), (13,38,76)), ((13,50), (13,50,76)), ((14,38), (14,38,75)), ((14,42), (14,42,75)), ((15,36), (15,36,74)), ((15,48), (15,48,74)), ((16,36), (16,36,73)), ((16,40), (16,40,73)), ((17,34), (17,34,72)), ((17,50), (17,50,72)), ((18,34), (18,34,71)), ((18,40), (18,40,71)), ((19,32), (19,32,70)), ((19,48), (19,48,70)), ((20,32), (20,32,69)), ((20,42), (20,42,69))]
def collapseBatch4 : List (Nat × (Nat × Nat)) := [(0, (0,56)), (1, (1,58)), (2, (2,57)), (3, (3,60)), (4, (4,59)), (5, (5,68)), (6, (6,67)), (7, (7,66)), (8, (8,65)), (9, (9,64)), (10, (10,63)), (11, (11,62)), (12, (12,61)), (13, (13,76)), (14, (14,75)), (15, (15,74)), (16, (16,73)), (17, (17,72)), (18, (18,71)), (19, (19,70)), (20, (20,69)), (23, (23,56)), (25, (25,58)), (27, (27,57)), (29, (29,60)), (31, (31,59)), (33, (33,68)), (35, (35,67)), (37, (37,66)), (39, (39,65)), (41, (41,64)), (43, (43,63)), (44, (44,75)), (45, (45,73)), (46, (46,71)), (47, (47,69)), (49, (49,62)), (51, (51,61)), (52, (52,70)), (53, (53,72)), (54, (54,74)), (55, (55,76))]

def fanoDotNat (p l : Nat) : Bool :=
  let pv := p + 1; let lv := l + 1
  (((pv % 2) * (lv % 2) + ((pv / 2) % 2) * ((lv / 2) % 2) + ((pv / 4) % 2) * ((lv / 4) % 2)) % 2) == 0

def heawoodFlags : List (Nat × Nat) :=
  (flatMap_m9 (fun p => (range_m9 7).map (fun l => (p, l))) (range_m9 7)).filter
    (fun (p, l) => fanoDotNat p l)

def subdivHeawoodEdges : List (Nat × Nat) :=
  flatMap_m9 (fun idx =>
    let (p, l) := listGetD heawoodFlags idx (0, 0)
    [(p, 14 + idx), (7 + l, 14 + idx)]) (range_m9 heawoodFlags.length)

def b2ToSubdivMap : List Nat := [999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 3, 7, 999, 8, 999, 9, 999, 1, 999, 5, 999, 12, 999, 13, 999, 10, 999, 11, 999, 2, 999, 6, 999, 999, 999, 999, 999, 0, 999, 4, 999, 999, 999, 999, 999, 23, 25, 24, 29, 17, 26, 14, 32, 20, 19, 18, 31, 30, 34, 16, 22, 28, 21, 15, 33, 27]
def a2ToSubdivMap : List Nat := [23, 24, 25, 17, 29, 30, 31, 18, 19, 20, 32, 14, 26, 27, 33, 15, 21, 28, 22, 16, 34, 3, 7, 999, 8, 999, 9, 999, 1, 999, 5, 999, 12, 999, 13, 999, 10, 999, 11, 999, 2, 999, 6, 999, 999, 999, 999, 999, 0, 999, 4, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999]

def mapEdge2 (mp : List Nat) (e : Nat × Nat) : Nat × Nat :=
  let u := listGetD mp e.1 999
  let v := listGetD mp e.2 999
  if Nat.ble u v then (u, v) else (v, u)

def sameEdgeSet (A B : List (Nat × Nat)) : Bool :=
  (A.length == B.length) && isNodupBool_m9 A && isNodupBool_m9 B && A.all (fun e => B.contains e)

/-- HEADLINE EXTENSION THEOREM (`s2_189_step_whitehead_collapse_to_subdiv_heawood`):
    Executes the explicit 189-step Whitehead simplicial collapse (`21 + 84 + 42 + 42`) of
    `Delta(S_2(GL(3, F_2)))` from `f = (77, 231, 147, 0)` onto the 1-dimensional Bouc radical
    core `Delta(B_2)` with `f = (35, 42, 0)` (`chi = -7`), and certifies an explicit graph
    isomorphism `Delta(B_2) ~= Subdiv(Heawood)` at literal zero axioms (`[]`)! -/
theorem s2_189_step_whitehead_collapse_to_subdiv_heawood :
    let C0 := s2Complex0
    let C1 := applyEdgeTriBatch C0 collapseBatch1
    let C2 := applyEdgeTriBatch C1 collapseBatch2
    let C3 := applyEdgeTriBatch C2 collapseBatch3
    let C4 := applyLeafBatch C3 collapseBatch4
    let mappedV := C4.verts.map (fun v => listGetD b2ToSubdivMap v 999)
    C0.tris.all (fun (_, _, k) =>
      let mk := listGetD s2Masks k []
      idx77.all (fun m => !(maskStrictSub mk (listGetD s2Masks m [])))) = true ∧
    C0.verts.length = 77 ∧ C0.edges.length = 231 ∧ C0.tris.length = 147 ∧
    euler2D C0 = -7 ∧
    collapseBatch1.length = 21 ∧ collapseBatch2.length = 84 ∧
    collapseBatch3.length = 42 ∧ collapseBatch4.length = 42 ∧
    validEdgeTriBatch C0 collapseBatch1 = true ∧
    validEdgeTriBatch C1 collapseBatch2 = true ∧
    validEdgeTriBatch C2 collapseBatch3 = true ∧
    validLeafBatch C3 collapseBatch4 = true ∧
    C4.verts.length = 35 ∧ C4.edges.length = 42 ∧ C4.tris.length = 0 ∧
    euler2D C4 = -7 ∧
    isNodupBool_m9 mappedV = true ∧ mappedV.all (fun x => Nat.ble (x + 1) 35) = true ∧
    sameEdgeSet (C4.edges.map (mapEdge2 b2ToSubdivMap)) subdivHeawoodEdges = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- HEADLINE EXTENSION THEOREM (`quillen_a2_isomorphic_to_subdiv_heawood`):
    Certifies at literal zero axioms (`[]`) that the Quillen elementary-abelian subcomplex
    `Delta(A_2(GL(3, F_2)))` (`21 C_2 + 14 V_4 = 35` vertices, `42` edges, `0` triangles) is
    ALSO isomorphic as a 1D simplicial complex to `Subdiv(Heawood)` (dual via flag meets `C_2`
    to Bouc `Delta(B_2)` via flag joins `D_8`)! -/
theorem quillen_a2_isomorphic_to_subdiv_heawood :
    let a2Idxs := idx77.filter (fun i =>
      (listGetD s2GL3Subgroups i []).all (fun x => mat3Mul x x == mat3Id))
    let a2Edges := s2Edges.filter (fun (i, j) => a2Idxs.contains i && a2Idxs.contains j)
    let mappedV := a2Idxs.map (fun v => listGetD a2ToSubdivMap v 999)
    a2Idxs.length = 35 ∧
    a2Edges.length = 42 ∧
    isNodupBool_m9 mappedV = true ∧ mappedV.all (fun x => Nat.ble (x + 1) 35) = true ∧
    sameEdgeSet (a2Edges.map (mapEdge2 a2ToSubdivMap)) subdivHeawoodEdges = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end COTG
