import ZeroAxiomCore
import BidirectionalForcingChisel

/-!
# Module 6 (COTG Stage I):
# Higher-Rank Lie Type A_2 / {}^2A_2 Ennola Sign Dichotomy,
# Landazuri-Seitz-Zalesskii Bidirectional Chisel Sharpening,
# Exact Algebraic Q(sqrt(5)) Welch Frame-Potential Certificates, and
# Galois Field-of-Definition Obstruction for 2.A_5 vs Valentiner 3.A_6

Literal zero-axiom Lean 4.36.0 formalization (`does not depend on any axioms` —
zero `propext`, zero `Quot.sound`, zero `Classical.choice`, no Mathlib, no Std,
no `sorry`, no `native_decide`, no custom axioms).

Advances COTG Stage I from rank-1 `PSL(2, q)` to rank-2 linear and unitary groups
`PSL(3, q)` (`q = 1 mod 3`) and `PSU(3, q)` (`q = 2 mod 3`), sharpens the Bidirectional
Forcing Chisel via Landazuri-Seitz-Zalesskii (LSZ) dimension floors, and formalizes
exact algebraic number-field Welch frame-potential identities and Galois field-of-definition
obstructions for projective covariant `t`-designs:

  1. Exact Rank-2 Ennola Sign Dichotomy (Tier A exact `Z[q]` polynomial identities;
     Tier A/C Bridge to group character tables via Simpson & Frame 1973, Canad. J. Math. 25):
     - `ennolaRank2Poly`: Canonical degree-11 factored polynomial
       `P_{A_2}(q) = 8 * q * (q + 1)^2 * (q^2 + q + 1)^2 * (4*q^4 - 6*q^3 + 7*q^2 - 6*q + 4)`
       `           = 8 * q * (4 + 10*q + 15*q^2 + 14*q^3 + 8*q^4 + 6*q^5 + 8*q^6 + 14*q^7 + 15*q^8 + 10*q^9 + 4*q^10)`
       representing `9 * Delta S_4(PSL(3, q))`, with `psl3QuarticPoly q = 9 * ennolaRank2Poly q`
       (`81 * Delta S_4`) and `psu3ScaledDiff q 4 = 9 * ennolaRank2Poly (-q)`.
     - `psl3_plancherel_conserved` / `psu3_plancherel_conserved`
     - `psl3_cubic_exact_gain` / `psu3_cubic_exact_drop`
     - `psl3_quartic_exact_gain` / `rank2_ennola_quartic_sign_flip`
  2. Landazuri-Seitz-Zalesskii (LSZ) Monotone Bidirectional Chisel Sharpening:
     - `lsz_tightens_lower_and_class_ceiling` & `lsz_tightens_simplex_upper_jaw`.
  3. Exact Welch / Frame-Potential Lower Bound & Exact `Z[sqrt(5)]` Overlap Certificates:
     - `welch_frame_potential_lower_bound`
     - `cert_exact_zsqrt5_welch_moments_2A5_and_3A6`: Exact `Z[sqrt(5)]` overlap sums proving
       zero `sqrt(5)` residue and exact Welch saturation for `2.A_5` (12-ray 5-design, `t=1..5`,
       `F_6 - 1/7 = 1/2100`) and Valentiner `3.A_6` (45-ray & 36-ray 3-designs, `t=1..3`,
       `F_4 - 1/15 = 1/1440` and `1/2250`).
     - `galois_c10_eigenvalue_obstruction_in_qsqrt5_zeta3`: Zero-axiom proof that the `C_10`
       stabilizer eigenvalue equation `lam^2 - phi * lam + 1 = 0` has NO solution in
       `Q(sqrt(5), zeta_3)` (explaining why the 12-ray `2.A_5` orbit requires `Q(zeta_5)` or
       `Q(zeta_15)` while its squared overlaps descend to `Q(sqrt(5))`, whereas `Q(sqrt(5), zeta_3)`
       realizes the 20-ray dodecahedral 5-design of `2.A_5` and both 45/36-ray 3-designs of `3.A_6`).
-/

namespace COTG

-- =========================================================================
-- 1. Rank-2 A_2 (PSL(3, q)) vs {}^2A_2 (PSU(3, q)) Ennola Sign Dichotomy
-- =========================================================================

/-- Scaled Simpson-Frame polynomial difference modeling 3^k * (S_k(PSL(3,q), alpha_3) - S_k(PSL(3,q), 1))
    over exact Int (Tier A/C Bridge valid for prime powers q = 1 mod 3, q >= 4, generic cover SL(3,q)). -/
def psl3ScaledDiff (q : Int) (k : Nat) : Int :=
  (3 * (q ^ 2 + q + 1)) ^ k +
  (3 * q * (q ^ 2 + q + 1)) ^ k +
  3 * ((q - 1) ^ 2 * (q + 1)) ^ k -
  (3 ^ k +
   (3 * q * (q + 1)) ^ k +
   (3 * q ^ 3) ^ k +
   3 * ((q + 1) * (q ^ 2 + q + 1)) ^ k)

/-- Scaled Simpson-Frame polynomial difference modeling 3^k * (S_k(PSU(3,q), alpha_3) - S_k(PSU(3,q), 1))
    over exact Int (Tier A/C Bridge valid for prime powers q = 2 mod 3, q >= 2; simple for q >= 5). -/
def psu3ScaledDiff (q : Int) (k : Nat) : Int :=
  (3 * (q ^ 2 - q + 1)) ^ k +
  (3 * q * (q ^ 2 - q + 1)) ^ k +
  3 * ((q + 1) ^ 2 * (q - 1)) ^ k -
  (3 ^ k +
   (3 * q * (q - 1)) ^ k +
   (3 * q ^ 3) ^ k +
   3 * ((q - 1) * (q ^ 2 - q + 1)) ^ k)

private def psl3DiffExpr (qE : PolyExpr) (k : Nat) : PolyExpr :=
  let c := PolyExpr.const
  let q2q1 := ((qE.pow 2).add qE).add (c 1)
  let lhs := (((c 3).mul q2q1).pow k)
    |>.add ((((c 3).mul qE).mul q2q1).pow k)
    |>.add ((c 3).mul ((((qE.sub (c 1)).pow 2).mul (qE.add (c 1))).pow k))
  let rhs := ((c 3).pow k)
    |>.add ((((c 3).mul qE).mul (qE.add (c 1))).pow k)
    |>.add (((c 3).mul (qE.pow 3)).pow k)
    |>.add ((c 3).mul (((qE.add (c 1)).mul q2q1).pow k))
  lhs.sub rhs

private def psu3DiffExpr (qE : PolyExpr) (k : Nat) : PolyExpr :=
  let c := PolyExpr.const
  let q2mq1 := ((qE.pow 2).sub qE).add (c 1)
  let lhs := (((c 3).mul q2mq1).pow k)
    |>.add ((((c 3).mul qE).mul q2mq1).pow k)
    |>.add ((c 3).mul ((((qE.add (c 1)).pow 2).mul (qE.sub (c 1))).pow k))
  let rhs := ((c 3).pow k)
    |>.add ((((c 3).mul qE).mul (qE.sub (c 1))).pow k)
    |>.add (((c 3).mul (qE.pow 3)).pow k)
    |>.add ((c 3).mul (((qE.sub (c 1)).mul q2mq1).pow k))
  lhs.sub rhs

/-- HEADLINE THEOREM (Plancherel conservation psl3ScaledDiff q 2 = 0). -/
theorem psl3_plancherel_conserved (q : Int) : psl3ScaledDiff q 2 = 0 :=
  poly1_eq q (psl3DiffExpr .var 2) (.const 0) rfl

/-- HEADLINE THEOREM (Plancherel conservation psu3ScaledDiff q 2 = 0). -/
theorem psu3_plancherel_conserved (q : Int) : psu3ScaledDiff q 2 = 0 :=
  poly1_eq q (psu3DiffExpr .var 2) (.const 0) rfl

private theorem int_add_pos_of_pos_of_nonneg {a b : Int} (ha : a > 0) (hb : 0 ≤ b) :
    a + b > 0 := by
  have h1 : (1 : Int) + 0 ≤ a + b := int_add_le_add ha hb
  rw [int_add_zero] at h1
  exact h1

/-- HEADLINE THEOREM:
    Exact palindromic cubic polynomial psl3ScaledDiff q 3 = 54*q*(1 + 2q + 2q^2 + 2q^5 + 2q^6 + q^7) > 0
    for all q >= 1. -/
private def psl3CubicRhsExpr : PolyExpr :=
  let c := PolyExpr.const; let x := PolyExpr.var
  (((c 54).mul x).mul
    ((((((c 1).add ((c 2).mul x)).add ((c 2).mul (x.pow 2))).add ((c 2).mul (x.pow 5))).add
      ((c 2).mul (x.pow 6))).add (x.pow 7)))

private def psu3CubicInnerExpr (qE : PolyExpr) : PolyExpr :=
  let c := PolyExpr.const
  (((((((c 2).sub ((c 4).mul qE)).add ((c 4).mul (qE.pow 2))).sub ((c 3).mul (qE.pow 3))).add
    ((c 2).mul (qE.pow 5))).sub ((c 2).mul (qE.pow 6))).add (qE.pow 7))

private def psu3CubicShiftedExpr : PolyExpr :=
  let c := PolyExpr.const; let x := PolyExpr.var
  ((((((((c 50).add ((c 200).mul x)).add ((c 338).mul (x.pow 2))).add
      ((c 317).mul (x.pow 3))).add ((c 180).mul (x.pow 4))).add
      ((c 62).mul (x.pow 5))).add ((c 12).mul (x.pow 6))).add (x.pow 7))

theorem psl3_cubic_exact_gain (q : Int) :
    psl3ScaledDiff q 3 =
      54 * q * (1 + 2 * q + 2 * q ^ 2 + 2 * q ^ 5 + 2 * q ^ 6 + q ^ 7) ∧
    (q ≥ 1 → psl3ScaledDiff q 3 > 0) := by
  have hid : psl3ScaledDiff q 3 =
      54 * q * (1 + 2 * q + 2 * q ^ 2 + 2 * q ^ 5 + 2 * q ^ 6 + q ^ 7) :=
    poly1_eq q (psl3DiffExpr .var 3) psl3CubicRhsExpr rfl
  refine ⟨hid, fun hq => ?_⟩
  rw [hid]
  have hq0 : (0 : Int) ≤ q := int_le_trans (int_nonneg_ofNat 1) hq
  have h54q : 54 * q > 0 := int_mul_pos (Int.NonNeg.mk 53) hq
  have hp : 1 + 2 * q + 2 * q ^ 2 + 2 * q ^ 5 + 2 * q ^ 6 + q ^ 7 > 0 :=
    int_add_pos_of_pos_of_nonneg
      (int_add_pos_of_pos_of_nonneg
        (int_add_pos_of_pos_of_nonneg
          (int_add_pos_of_pos_of_nonneg
            (int_add_pos_of_pos_of_nonneg (Int.NonNeg.mk 0)
              (int_mul_nonneg (int_nonneg_ofNat 2) hq0))
            (int_mul_nonneg (int_nonneg_ofNat 2) (int_pow_nonneg_of_nonneg hq0 2)))
          (int_mul_nonneg (int_nonneg_ofNat 2) (int_pow_nonneg_of_nonneg hq0 5)))
        (int_mul_nonneg (int_nonneg_ofNat 2) (int_pow_nonneg_of_nonneg hq0 6)))
      (int_pow_nonneg_of_nonneg hq0 7)
  exact int_mul_pos h54q hp

/-- HEADLINE THEOREM:
    psu3ScaledDiff q 3 = -54 * q * (2 - 4q + 4q^2 - 3q^3 + 2q^5 - 2q^6 + q^7) < 0 for all q >= 2. -/
theorem psu3_cubic_exact_drop (q : Int) :
    psu3ScaledDiff q 3 =
      -54 * q * (2 - 4 * q + 4 * q ^ 2 - 3 * q ^ 3 + 2 * q ^ 5 - 2 * q ^ 6 + q ^ 7) ∧
    (q ≥ 2 → psu3ScaledDiff q 3 < 0) := by
  have hid : psu3ScaledDiff q 3 =
      -54 * q * (2 - 4 * q + 4 * q ^ 2 - 3 * q ^ 3 + 2 * q ^ 5 - 2 * q ^ 6 + q ^ 7) :=
    poly1_eq q (psu3DiffExpr .var 3)
      (((PolyExpr.const (-54)).mul PolyExpr.var).mul (psu3CubicInnerExpr PolyExpr.var)) rfl
  refine ⟨hid, fun hq => ?_⟩
  rw [hid]
  let u : Int := q - 2
  have hu : 0 ≤ u := int_nonneg_of_raw hq
  have hq_eq : q = u + 2 := by
    change q = (q + -2) + 2
    rw [int_add_assoc, int_add_left_neg, int_add_zero]
  have hshift :
      2 - 4 * q + 4 * q ^ 2 - 3 * q ^ 3 + 2 * q ^ 5 - 2 * q ^ 6 + q ^ 7 =
      50 + 200 * u + 338 * u ^ 2 + 317 * u ^ 3 + 180 * u ^ 4 + 62 * u ^ 5 + 12 * u ^ 6 + u ^ 7 := by
    rw [hq_eq]
    exact poly1_eq u (psu3CubicInnerExpr (.add .var (.const 2))) psu3CubicShiftedExpr rfl
  rw [hshift]
  have hpoly :
      50 + 200 * u + 338 * u ^ 2 + 317 * u ^ 3 + 180 * u ^ 4 + 62 * u ^ 5 + 12 * u ^ 6 + u ^ 7 > 0 :=
    int_add_pos_of_pos_of_nonneg
      (int_add_pos_of_pos_of_nonneg
        (int_add_pos_of_pos_of_nonneg
          (int_add_pos_of_pos_of_nonneg
            (int_add_pos_of_pos_of_nonneg
              (int_add_pos_of_pos_of_nonneg
                (int_add_pos_of_pos_of_nonneg (Int.NonNeg.mk 49)
                  (int_mul_nonneg (int_nonneg_ofNat 200) hu))
                (int_mul_nonneg (int_nonneg_ofNat 338) (int_pow_nonneg_of_nonneg hu 2)))
              (int_mul_nonneg (int_nonneg_ofNat 317) (int_pow_nonneg_of_nonneg hu 3)))
            (int_mul_nonneg (int_nonneg_ofNat 180) (int_pow_nonneg_of_nonneg hu 4)))
          (int_mul_nonneg (int_nonneg_ofNat 62) (int_pow_nonneg_of_nonneg hu 5)))
        (int_mul_nonneg (int_nonneg_ofNat 12) (int_pow_nonneg_of_nonneg hu 6)))
      (int_pow_nonneg_of_nonneg hu 7)
  have hq1 : q > 0 := int_le_trans (Int.NonNeg.mk 1) hq
  have h54q : 54 * q > 0 := int_mul_pos (Int.NonNeg.mk 53) hq1
  have hneg_eq : (-54 : Int) * q = -(54 * q) := int_neg_mul 54 q
  rw [hneg_eq]
  exact int_neg_mul_pos_of_pos h54q hpoly

/-- Canonical degree-11 factored Rank-2 Ennola polynomial `P_{A_2}(q) = 9 * Delta S_4(PSL(3, q))`:
    `P_{A_2}(q) = 8 * q * (q + 1)^2 * (q^2 + q + 1)^2 * (4*q^4 - 6*q^3 + 7*q^2 - 6*q + 4)`. -/
def ennolaRank2Poly (q : Int) : Int :=
  8 * q * (q + 1) ^ 2 * (q ^ 2 + q + 1) ^ 2 *
    (4 * q ^ 4 - 6 * q ^ 3 + 7 * q ^ 2 - 6 * q + 4)

/-- Exact degree-11 palindromic quartic polynomial `81 * Delta S_4(PSL(3, q)) = 9 * ennolaRank2Poly q`. -/
def psl3QuarticPoly (q : Int) : Int :=
  72 * q * (4 + 10 * q + 15 * q ^ 2 + 14 * q ^ 3 + 8 * q ^ 4 + 6 * q ^ 5 +
            8 * q ^ 6 + 14 * q ^ 7 + 15 * q ^ 8 + 10 * q ^ 9 + 4 * q ^ 10)

private def psl3QuarticExpr (qE : PolyExpr) : PolyExpr :=
  let c := PolyExpr.const
  let inner := (c 4)
    |>.add ((c 10).mul qE)
    |>.add ((c 15).mul (qE.pow 2))
    |>.add ((c 14).mul (qE.pow 3))
    |>.add ((c 8).mul (qE.pow 4))
    |>.add ((c 6).mul (qE.pow 5))
    |>.add ((c 8).mul (qE.pow 6))
    |>.add ((c 14).mul (qE.pow 7))
    |>.add ((c 15).mul (qE.pow 8))
    |>.add ((c 10).mul (qE.pow 9))
    |>.add ((c 4).mul (qE.pow 10))
  ((c 72).mul qE).mul inner

private def ennolaRank2FactExpr : PolyExpr :=
  let c := PolyExpr.const; let x := PolyExpr.var
  ((((c 8).mul x).mul ((x.add (c 1)).pow 2)).mul ((((x.pow 2).add x).add (c 1)).pow 2)).mul
    (((((c 4).mul (x.pow 4)).sub ((c 6).mul (x.pow 3))).add ((c 7).mul (x.pow 2))).sub
      ((c 6).mul x) |>.add (c 4))

private def ennolaRank2InnerExpr (qE : PolyExpr) : PolyExpr :=
  let c := PolyExpr.const
  (c 4)
    |>.add ((c 10).mul qE)
    |>.add ((c 15).mul (qE.pow 2))
    |>.add ((c 14).mul (qE.pow 3))
    |>.add ((c 8).mul (qE.pow 4))
    |>.add ((c 6).mul (qE.pow 5))
    |>.add ((c 8).mul (qE.pow 6))
    |>.add ((c 14).mul (qE.pow 7))
    |>.add ((c 15).mul (qE.pow 8))
    |>.add ((c 10).mul (qE.pow 9))
    |>.add ((c 4).mul (qE.pow 10))

private def psu3QuarticShiftedExpr : PolyExpr :=
  let c := PolyExpr.const; let x := PolyExpr.var
  (c 1404)
    |>.add ((c 7722).mul x)
    |>.add ((c 19035).mul (x.pow 2))
    |>.add ((c 27810).mul (x.pow 3))
    |>.add ((c 26748).mul (x.pow 4))
    |>.add ((c 17730).mul (x.pow 5))
    |>.add ((c 8212).mul (x.pow 6))
    |>.add ((c 2626).mul (x.pow 7))
    |>.add ((c 555).mul (x.pow 8))
    |>.add ((c 70).mul (x.pow 9))
    |>.add ((c 4).mul (x.pow 10))

/-- Zero-axiom kernel identity locking the degree-11 factored `P_{A_2}(q)` (`ennolaRank2Poly`)
    to its expanded degree-11 palindromic form and to `psl3QuarticPoly = 9 * P_{A_2}(q)`. -/
theorem ennolaRank2Poly_factored_eq_expanded_and_scaled (q : Int) :
    ennolaRank2Poly q =
      8 * q * (4 + 10 * q + 15 * q ^ 2 + 14 * q ^ 3 + 8 * q ^ 4 + 6 * q ^ 5 +
               8 * q ^ 6 + 14 * q ^ 7 + 15 * q ^ 8 + 10 * q ^ 9 + 4 * q ^ 10) ∧
    psl3QuarticPoly q = 9 * ennolaRank2Poly q :=
  ⟨poly1_eq q ennolaRank2FactExpr (((PolyExpr.const 8).mul PolyExpr.var).mul (ennolaRank2InnerExpr PolyExpr.var)) rfl,
   poly1_eq q (psl3QuarticExpr PolyExpr.var) ((PolyExpr.const 9).mul ennolaRank2FactExpr) rfl⟩

/-- HEADLINE THEOREM:
    psl3ScaledDiff q 4 = psl3QuarticPoly q > 0 for all q >= 1. -/
theorem psl3_quartic_exact_gain (q : Int) :
    psl3ScaledDiff q 4 = psl3QuarticPoly q ∧
    (q ≥ 1 → psl3ScaledDiff q 4 > 0) := by
  have hid : psl3ScaledDiff q 4 = psl3QuarticPoly q :=
    poly1_eq q (psl3DiffExpr .var 4) (psl3QuarticExpr .var) rfl
  refine ⟨hid, fun hq => ?_⟩
  rw [hid]
  dsimp only [psl3QuarticPoly]
  have hq0 : (0 : Int) ≤ q := int_le_trans (int_nonneg_ofNat 1) hq
  have h72q : 72 * q > 0 := int_mul_pos (Int.NonNeg.mk 71) hq
  have hp :
      4 + 10 * q + 15 * q ^ 2 + 14 * q ^ 3 + 8 * q ^ 4 + 6 * q ^ 5 +
      8 * q ^ 6 + 14 * q ^ 7 + 15 * q ^ 8 + 10 * q ^ 9 + 4 * q ^ 10 > 0 :=
    int_add_pos_of_pos_of_nonneg
      (int_add_pos_of_pos_of_nonneg
        (int_add_pos_of_pos_of_nonneg
          (int_add_pos_of_pos_of_nonneg
            (int_add_pos_of_pos_of_nonneg
              (int_add_pos_of_pos_of_nonneg
                (int_add_pos_of_pos_of_nonneg
                  (int_add_pos_of_pos_of_nonneg
                    (int_add_pos_of_pos_of_nonneg
                      (int_add_pos_of_pos_of_nonneg (Int.NonNeg.mk 3)
                        (int_mul_nonneg (int_nonneg_ofNat 10) hq0))
                      (int_mul_nonneg (int_nonneg_ofNat 15) (int_pow_nonneg_of_nonneg hq0 2)))
                    (int_mul_nonneg (int_nonneg_ofNat 14) (int_pow_nonneg_of_nonneg hq0 3)))
                  (int_mul_nonneg (int_nonneg_ofNat 8) (int_pow_nonneg_of_nonneg hq0 4)))
                (int_mul_nonneg (int_nonneg_ofNat 6) (int_pow_nonneg_of_nonneg hq0 5)))
              (int_mul_nonneg (int_nonneg_ofNat 8) (int_pow_nonneg_of_nonneg hq0 6)))
            (int_mul_nonneg (int_nonneg_ofNat 14) (int_pow_nonneg_of_nonneg hq0 7)))
          (int_mul_nonneg (int_nonneg_ofNat 15) (int_pow_nonneg_of_nonneg hq0 8)))
        (int_mul_nonneg (int_nonneg_ofNat 10) (int_pow_nonneg_of_nonneg hq0 9)))
      (int_mul_nonneg (int_nonneg_ofNat 4) (int_pow_nonneg_of_nonneg hq0 10))
  exact int_mul_pos h72q hp

private theorem psu3_quartic_shift_id (u : Int) :
    4 + 10 * (-(u + 2)) + 15 * (-(u + 2)) ^ 2 + 14 * (-(u + 2)) ^ 3 +
    8 * (-(u + 2)) ^ 4 + 6 * (-(u + 2)) ^ 5 + 8 * (-(u + 2)) ^ 6 +
    14 * (-(u + 2)) ^ 7 + 15 * (-(u + 2)) ^ 8 + 10 * (-(u + 2)) ^ 9 +
    4 * (-(u + 2)) ^ 10 =
    1404 + 7722 * u + 19035 * u ^ 2 + 27810 * u ^ 3 + 26748 * u ^ 4 + 17730 * u ^ 5 +
    8212 * u ^ 6 + 2626 * u ^ 7 + 555 * u ^ 8 + 70 * u ^ 9 + 4 * u ^ 10 :=
  poly1_eq u (ennolaRank2InnerExpr (.neg (.add .var (.const 2)))) psu3QuarticShiftedExpr rfl

/-- HEADLINE THEOREM (Rank-2 A_2 / {}^2A_2 Exact Ennola Duality & Quartic Sign Flip):
    Replacing q -> -q transforms psl3ScaledDiff q 4 identically into psu3ScaledDiff q 4,
    forcing STRICTLY OPPOSITE SIGNS for every q_1 >= 1 and every q_2 >= 2! -/
theorem rank2_ennola_quartic_sign_flip (q q1 q2 : Int) (hq1 : q1 ≥ 1) (hq2 : q2 ≥ 2) :
    psu3ScaledDiff q 4 = psl3ScaledDiff (-q) 4 ∧
    psl3ScaledDiff q1 4 > 0 ∧
    psu3ScaledDiff q2 4 < 0 := by
  have henn_all : ∀ z : Int, psu3ScaledDiff z 4 = psl3ScaledDiff (-z) 4 := fun z =>
    poly1_eq z (psu3DiffExpr .var 4) (psl3DiffExpr (.neg .var) 4) rfl
  have hpos : psl3ScaledDiff q1 4 > 0 := (psl3_quartic_exact_gain q1).2 hq1
  have hneg : psu3ScaledDiff q2 4 < 0 := by
    rw [henn_all q2, (psl3_quartic_exact_gain (-q2)).1]
    dsimp only [psl3QuarticPoly]
    let u : Int := q2 - 2
    have hu : 0 ≤ u := int_nonneg_of_raw hq2
    have hq_eq : q2 = u + 2 := by
      change q2 = (q2 + -2) + 2
      rw [int_add_assoc, int_add_left_neg, int_add_zero]
    have hshift :
        4 + 10 * (-q2) + 15 * (-q2) ^ 2 + 14 * (-q2) ^ 3 + 8 * (-q2) ^ 4 + 6 * (-q2) ^ 5 +
        8 * (-q2) ^ 6 + 14 * (-q2) ^ 7 + 15 * (-q2) ^ 8 + 10 * (-q2) ^ 9 + 4 * (-q2) ^ 10 =
        1404 + 7722 * u + 19035 * u ^ 2 + 27810 * u ^ 3 + 26748 * u ^ 4 + 17730 * u ^ 5 +
        8212 * u ^ 6 + 2626 * u ^ 7 + 555 * u ^ 8 + 70 * u ^ 9 + 4 * u ^ 10 := by
      rw [hq_eq]
      exact psu3_quartic_shift_id u
    rw [hshift]
    have hpoly :
        1404 + 7722 * u + 19035 * u ^ 2 + 27810 * u ^ 3 + 26748 * u ^ 4 +
        17730 * u ^ 5 + 8212 * u ^ 6 + 2626 * u ^ 7 + 555 * u ^ 8 + 70 * u ^ 9 + 4 * u ^ 10 > 0 :=
      int_add_pos_of_pos_of_nonneg
        (int_add_pos_of_pos_of_nonneg
          (int_add_pos_of_pos_of_nonneg
            (int_add_pos_of_pos_of_nonneg
              (int_add_pos_of_pos_of_nonneg
                (int_add_pos_of_pos_of_nonneg
                  (int_add_pos_of_pos_of_nonneg
                    (int_add_pos_of_pos_of_nonneg
                      (int_add_pos_of_pos_of_nonneg
                        (int_add_pos_of_pos_of_nonneg (Int.NonNeg.mk 1403)
                          (int_mul_nonneg (int_nonneg_ofNat 7722) hu))
                        (int_mul_nonneg (int_nonneg_ofNat 19035) (int_pow_nonneg_of_nonneg hu 2)))
                      (int_mul_nonneg (int_nonneg_ofNat 27810) (int_pow_nonneg_of_nonneg hu 3)))
                    (int_mul_nonneg (int_nonneg_ofNat 26748) (int_pow_nonneg_of_nonneg hu 4)))
                  (int_mul_nonneg (int_nonneg_ofNat 17730) (int_pow_nonneg_of_nonneg hu 5)))
                (int_mul_nonneg (int_nonneg_ofNat 8212) (int_pow_nonneg_of_nonneg hu 6)))
              (int_mul_nonneg (int_nonneg_ofNat 2626) (int_pow_nonneg_of_nonneg hu 7)))
            (int_mul_nonneg (int_nonneg_ofNat 555) (int_pow_nonneg_of_nonneg hu 8)))
          (int_mul_nonneg (int_nonneg_ofNat 70) (int_pow_nonneg_of_nonneg hu 9)))
        (int_mul_nonneg (int_nonneg_ofNat 4) (int_pow_nonneg_of_nonneg hu 10))
    have hq2_pos : q2 > 0 := int_le_trans (Int.NonNeg.mk 1) hq2
    have h72q : 72 * q2 > 0 := int_mul_pos (Int.NonNeg.mk 71) hq2_pos
    have hneg_eq : (72 : Int) * (-q2) = -(72 * q2) := int_mul_neg 72 q2
    rw [hneg_eq]
    exact int_neg_mul_pos_of_pos h72q hpoly
  exact ⟨henn_all q, hpos, hneg⟩

-- =========================================================================
-- 2. Landazuri-Seitz-Zalesskii (LSZ) Monotone Chisel Sharpening
-- =========================================================================

/-- Quartic simplex upper jaw U_4(G, r, d) = (G - (r - 1) * d^2)^2 + (r - 1) * d^4. -/
def simplexUpperJaw4 (G r d : Nat) : Nat :=
  (G - (r - 1) * d ^ 2) ^ 2 + (r - 1) * d ^ 4

/-- HEADLINE THEOREM (LSZ Local Lower Jaw & Class-Ceiling Sharpening). -/
theorem lsz_tightens_lower_and_class_ceiling (ds : List Nat) (m d0 k : Nat)
    (hk : k ≥ 2) (hdm : m ≤ d0) (hfloor : ∀ d, d ∈ ds → d ≥ d0) :
    ds.length * m ^ 2 ≤ ds.length * d0 ^ 2 ∧
    ds.length * d0 ^ 2 ≤ sumSq ds ∧
    sumSq ds * m ^ (k - 2) ≤ sumSq ds * d0 ^ (k - 2) ∧
    sumSq ds * d0 ^ (k - 2) ≤ sumPow ds k :=
  ⟨Nat.mul_le_mul_left ds.length (nat_pow_le_pow_left hdm 2),
   class_count_ceiling ds d0 hfloor,
   Nat.mul_le_mul_left (sumSq ds) (nat_pow_le_pow_left hdm (k - 2)),
   forcing_lower_local_floor ds d0 k hk hfloor⟩

private def lszJawLhsExpr : MPolyExpr :=
  let gI := MPolyExpr.var 0; let tI := MPolyExpr.var 1
  let xI := MPolyExpr.var 2; let yI := MPolyExpr.var 3
  .sub (.add (.pow (.sub gI (.mul tI xI)) 2) (.mul tI (.mul xI xI)))
       (.add (.pow (.sub gI (.mul tI yI)) 2) (.mul tI (.mul yI yI)))

private def lszJawRhsExpr : MPolyExpr :=
  let gI := MPolyExpr.var 0; let tI := MPolyExpr.var 1
  let xI := MPolyExpr.var 2; let yI := MPolyExpr.var 3
  .mul (.mul tI (.sub yI xI))
       (.sub (.mul (.const 2) gI) (.mul (.add tI (.const 1)) (.add xI yI)))

private def lszLinLhsExpr : MPolyExpr :=
  let tI := MPolyExpr.var 0; let xI := MPolyExpr.var 1; let yI := MPolyExpr.var 2
  .sub (.mul (.const 2) (.mul (.add tI (.const 1)) yI))
       (.mul (.add tI (.const 1)) (.add xI yI))

private def lszLinRhsExpr : MPolyExpr :=
  let tI := MPolyExpr.var 0; let xI := MPolyExpr.var 1; let yI := MPolyExpr.var 2
  .mul (.add tI (.const 1)) (.sub yI xI)

private theorem int_pow4_eq_sq_mul_sq (z : Int) : z ^ (4 : Nat) = (z ^ (2 : Nat)) * (z ^ (2 : Nat)) :=
  poly1_eq z (.pow .var 4) (.mul (.pow .var 2) (.pow .var 2)) rfl

/-- HEADLINE THEOREM (LSZ Simplex Upper-Jaw Monotone Tightening). -/
theorem lsz_tightens_simplex_upper_jaw (G r m d0 : Nat)
    (hr : r ≥ 1) (hdm : m ≤ d0) (hfeas : r * d0 ^ 2 ≤ G) :
    simplexUpperJaw4 G r d0 ≤ simplexUpperJaw4 G r m ∧
    (r ≥ 2 → m < d0 → simplexUpperJaw4 G r d0 < simplexUpperJaw4 G r m) := by
  let t : Nat := r - 1
  have hr_eq : r = t + 1 := (nat_sub_add_cancel hr).symm
  have hx_le_y : m ^ 2 ≤ d0 ^ 2 := nat_pow_le_pow_left hdm 2
  have ht1_y_le : (t + 1) * d0 ^ 2 ≤ G := by rw [← hr_eq]; exact hfeas
  have ht_y_le : t * d0 ^ 2 ≤ G :=
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_succ t)) ht1_y_le
  have ht_x_le : t * m ^ 2 ≤ G :=
    Nat.le_trans (Nat.mul_le_mul_left t hx_le_y) ht_y_le
  have hcast_m : ((simplexUpperJaw4 G r m : Nat) : Int) =
      ((G : Int) - (t : Int) * (m : Int) ^ 2) ^ 2 + (t : Int) * (m : Int) ^ 4 := by
    dsimp only [simplexUpperJaw4]
    rw [int_ofNat_add, int_ofNat_pow, show r - 1 = t from rfl,
        int_ofNat_sub ht_x_le, int_ofNat_mul, int_ofNat_pow, int_ofNat_mul, int_ofNat_pow]
  have hcast_d : ((simplexUpperJaw4 G r d0 : Nat) : Int) =
      ((G : Int) - (t : Int) * (d0 : Int) ^ 2) ^ 2 + (t : Int) * (d0 : Int) ^ 4 := by
    dsimp only [simplexUpperJaw4]
    rw [int_ofNat_add, int_ofNat_pow, show r - 1 = t from rfl,
        int_ofNat_sub ht_y_le, int_ofNat_mul, int_ofNat_pow, int_ofNat_mul, int_ofNat_pow]
  have hfactor :
      ((simplexUpperJaw4 G r m : Nat) : Int) - ((simplexUpperJaw4 G r d0 : Nat) : Int) =
      (t : Int) * ((d0 : Int) ^ 2 - (m : Int) ^ 2) *
        (2 * (G : Int) - ((t : Int) + 1) * ((m : Int) ^ 2 + (d0 : Int) ^ 2)) := by
    rw [hcast_m, hcast_d, int_pow4_eq_sq_mul_sq (m : Int), int_pow4_eq_sq_mul_sq (d0 : Int)]
    exact mpoly_eq [(G : Int), (t : Int), (m : Int) ^ 2, (d0 : Int) ^ 2]
      lszJawLhsExpr lszJawRhsExpr rfl
  have hfeas_int : ((t : Int) + 1) * (d0 : Int) ^ 2 ≤ (G : Int) := by
    have h2 : (((t + 1) * d0 ^ 2 : Nat) : Int) ≤ (G : Int) :=
      (nat_le_iff_int_ofNat_le _ _).1 ht1_y_le
    rw [int_ofNat_mul, int_ofNat_add, int_ofNat_pow] at h2
    exact h2
  have hsq_le_int : (m : Int) ^ 2 ≤ (d0 : Int) ^ 2 := by
    have h2 : ((m ^ 2 : Nat) : Int) ≤ ((d0 ^ 2 : Nat) : Int) :=
      (nat_le_iff_int_ofNat_le _ _).1 hx_le_y
    rw [int_ofNat_pow, int_ofNat_pow] at h2
    exact h2
  have hdiff_nonneg : (0 : Int) ≤ (d0 : Int) ^ 2 - (m : Int) ^ 2 :=
    int_nonneg_of_raw hsq_le_int
  have hterm3 : ((t : Int) + 1) * ((d0 : Int) ^ 2 - (m : Int) ^ 2) ≤
      2 * (G : Int) - ((t : Int) + 1) * ((m : Int) ^ 2 + (d0 : Int) ^ 2) := by
    have h2g : 2 * (((t : Int) + 1) * (d0 : Int) ^ 2) ≤ 2 * (G : Int) :=
      int_mul_le_mul_of_nonneg_left hfeas_int (int_nonneg_ofNat 2)
    have hsub := int_add_le_add h2g
      (int_le_refl (-(((t : Int) + 1) * ((m : Int) ^ 2 + (d0 : Int) ^ 2))))
    have hlin : 2 * (((t : Int) + 1) * (d0 : Int) ^ 2) +
                -(((t : Int) + 1) * ((m : Int) ^ 2 + (d0 : Int) ^ 2)) =
                ((t : Int) + 1) * ((d0 : Int) ^ 2 - (m : Int) ^ 2) :=
      mpoly_eq [(t : Int), (m : Int) ^ 2, (d0 : Int) ^ 2]
        lszLinLhsExpr lszLinRhsExpr rfl
    rw [hlin] at hsub
    exact hsub
  have ht1_pos : (t : Int) + 1 > 0 := by
    rw [int_add_comm (t : Int) 1]
    exact int_add_pos_of_pos_of_nonneg (Int.NonNeg.mk 0) (int_nonneg_ofNat t)
  have ht1_nonneg : (0 : Int) ≤ (t : Int) + 1 :=
    int_le_trans (int_nonneg_ofNat 1) ht1_pos
  have h3_nonneg : (0 : Int) ≤ 2 * (G : Int) - ((t : Int) + 1) * ((m : Int) ^ 2 + (d0 : Int) ^ 2) :=
    int_le_trans (int_mul_nonneg ht1_nonneg hdiff_nonneg) hterm3
  have hprod_nonneg :
      (0 : Int) ≤ (t : Int) * ((d0 : Int) ^ 2 - (m : Int) ^ 2) *
        (2 * (G : Int) - ((t : Int) + 1) * ((m : Int) ^ 2 + (d0 : Int) ^ 2)) :=
    int_mul_nonneg (int_mul_nonneg (int_nonneg_ofNat t) hdiff_nonneg) h3_nonneg
  constructor
  · apply (nat_le_iff_int_ofNat_le _ _).2
    change Int.NonNeg (((simplexUpperJaw4 G r m : Nat) : Int) -
                       ((simplexUpperJaw4 G r d0 : Nat) : Int))
    rw [hfactor]
    exact int_raw_of_nonneg hprod_nonneg
  · intro hr2 hlt
    have ht_ge1 : 1 ≤ t := by
      rw [hr_eq] at hr2
      exact Nat.pred_le_pred hr2
    have ht_pos : (t : Int) > 0 := (nat_le_iff_int_ofNat_le 1 t).1 ht_ge1
    have hsq_lt : m ^ 2 < d0 ^ 2 := by
      have hsq : ∀ z : Nat, z ^ 2 = z * z := fun z => by
        change (1 * z) * z = z * z; rw [nat_one_mul]
      rw [hsq m, hsq d0]
      have hd_pos : d0 > 0 := Nat.lt_of_le_of_lt (Nat.zero_le m) hlt
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left m (Nat.le_of_lt hlt))
                               (Nat.mul_lt_mul_of_pos_right hlt hd_pos)
    have hdiff_pos : (d0 : Int) ^ 2 - (m : Int) ^ 2 > 0 := by
      have h1 : m ^ 2 + 1 ≤ d0 ^ 2 := hsq_lt
      have h2 : (((m ^ 2 + 1 : Nat) : Int)) ≤ ((d0 ^ 2 : Nat) : Int) :=
        (nat_le_iff_int_ofNat_le _ _).1 h1
      rw [int_ofNat_add, int_ofNat_pow, int_ofNat_pow] at h2
      have h3 := int_add_le_add h2 (int_le_refl (-((m : Int) ^ 2)))
      have hL : ((m : Int) ^ 2 + 1) + -((m : Int) ^ 2) = 1 := by
        rw [int_add_comm ((m : Int) ^ 2) 1, int_add_assoc, int_add_right_neg, int_add_zero]
      change ((m : Int) ^ 2 + 1) + -((m : Int) ^ 2) ≤ (d0 : Int) ^ 2 + -((m : Int) ^ 2) at h3
      rw [hL] at h3
      exact h3
    have h3_pos : 2 * (G : Int) - ((t : Int) + 1) * ((m : Int) ^ 2 + (d0 : Int) ^ 2) > 0 :=
      int_le_trans (int_mul_pos ht1_pos hdiff_pos) hterm3
    have hstrict :
        (1 : Int) ≤ ((simplexUpperJaw4 G r m : Nat) : Int) -
                    ((simplexUpperJaw4 G r d0 : Nat) : Int) := by
      rw [hfactor]
      exact int_mul_pos (int_mul_pos ht_pos hdiff_pos) h3_pos
    apply (nat_le_iff_int_ofNat_le (simplexUpperJaw4 G r d0 + 1) (simplexUpperJaw4 G r m)).2
    rw [int_ofNat_add]
    have hadd := int_add_le_add hstrict (int_le_refl ((simplexUpperJaw4 G r d0 : Nat) : Int))
    have hR : (((simplexUpperJaw4 G r m : Nat) : Int) - ((simplexUpperJaw4 G r d0 : Nat) : Int)) +
              ((simplexUpperJaw4 G r d0 : Nat) : Int) =
              ((simplexUpperJaw4 G r m : Nat) : Int) := by
      change (_ + -_) + _ = _
      rw [int_add_assoc, int_add_left_neg, int_add_zero]
    rw [hR, int_add_comm 1] at hadd
    exact hadd

-- =========================================================================
-- 3. Exact Welch / Frame-Potential Lower Bound for Projective t-Designs
-- =========================================================================

/-- HEADLINE THEOREM (Universal Exact Welch / Frame-Potential Lower Bound). -/
theorem welch_frame_potential_lower_bound (evals : List Nat) :
    (sumList evals) ^ 2 ≤ evals.length * sumSq evals ∧
    ((sumList evals) ^ 2 = evals.length * sumSq evals ↔
      ∀ a b : Nat, a ∈ evals → b ∈ evals → a = b) := by
  refine ⟨sumList_sq_le_len_mul_sumSq evals, ?_⟩
  constructor
  · intro heq a b ha hb
    cases (inferInstance : Decidable (a = b)) with
    | isTrue hab => exact hab
    | isFalse hab =>
      have hlt := sumSq_strict_of_distinct evals a b ha hb hab
      rw [heq] at hlt
      exact False.elim (nat_lt_irrefl _ hlt)
  · intro hconst
    cases evals with
    | nil => rfl
    | cons x rest =>
      have hall : ∀ y, y ∈ x :: rest → y = x := fun y hy => hconst y x hy (.head _)
      have h1 : sumList (x :: rest) = (x :: rest).length * x := by
        rw [← sumPow_one_eq_sumList, sumPow_of_const (x :: rest) x 1 hall]
        have hx1 : x ^ 1 = x := nat_one_mul x
        rw [hx1]
      have h2 : sumSq (x :: rest) = (x :: rest).length * x ^ 2 :=
        sumPow_of_const (x :: rest) x 2 hall
      rw [h1, h2]
      let v := NatPolyExpr.var
      exact nat_mpoly_eq [(x :: rest).length, x]
        (.pow (.mul (v 0) (v 1)) 2)
        (.mul (v 0) (.mul (v 0) (.pow (v 1) 2))) rfl

-- =========================================================================
-- 4. Exact Algebraic Number-Field `Z[sqrt(5)]` Welch Certificates &
--    Galois Field-of-Definition Obstruction in `Q(sqrt(5), zeta_3)` (Step 3!)
-- =========================================================================

/-- Exact quadratic integer ring `Z[sqrt(5)] = { re + im5 * sqrt(5) : re, im5 in Z }`. -/
structure ZSqrt5 where
  re  : Int
  im5 : Int

def ZSqrt5.add (x y : ZSqrt5) : ZSqrt5 := ⟨x.re + y.re, x.im5 + y.im5⟩
def ZSqrt5.mul (x y : ZSqrt5) : ZSqrt5 :=
  ⟨x.re * y.re + 5 * x.im5 * y.im5, x.re * y.im5 + x.im5 * y.re⟩
def ZSqrt5.scale (c : Int) (x : ZSqrt5) : ZSqrt5 := ⟨c * x.re, c * x.im5⟩

def ZSqrt5.pow (x : ZSqrt5) : Nat → ZSqrt5
  | 0 => ⟨1, 0⟩
  | n + 1 => ZSqrt5.mul (ZSqrt5.pow x n) x

/-- Sum of `m_i * (z_i)^t` in `Z[sqrt(5)]` over a weighted overlap distribution `[(mult, z), ...]`. -/
def zsqrt5MomentSum (dist : List (Int × ZSqrt5)) (t : Nat) : ZSqrt5 :=
  dist.foldl (fun acc item => ZSqrt5.add acc (ZSqrt5.scale item.1 (ZSqrt5.pow item.2 t))) ⟨0, 0⟩

/-- Exact scaled squared-overlap distribution `10 * |<v_0 | v_j>|^2` in `Z[sqrt(5)]`
    for the 12-ray icosahedral orbit of `2.A_5` in `CP^1`:
    `1 * (10) + 1 * (0) + 5 * (5 + sqrt(5)) + 5 * (5 - sqrt(5))`. -/
def design2A5_12RayOverlaps10 : List (Int × ZSqrt5) :=
  [(1, ⟨10, 0⟩), (1, ⟨0, 0⟩), (5, ⟨5, 1⟩), (5, ⟨5, -1⟩)]

/-- Exact scaled squared-overlap distribution `8 * |<v_0 | v_j>|^2` in `Z[sqrt(5)]`
    for the 45-ray Valentiner orbit of `3.A_6` in `CP^2`:
    `1*(8) + 4*(0) + 8*(4) + 16*(2) + 8*(3 + sqrt(5)) + 8*(3 - sqrt(5))`. -/
def design3A6_45RayOverlaps8 : List (Int × ZSqrt5) :=
  [(1, ⟨8, 0⟩), (4, ⟨0, 0⟩), (8, ⟨4, 0⟩), (16, ⟨2, 0⟩), (8, ⟨3, 1⟩), (8, ⟨3, -1⟩)]

/-- Exact scaled squared-overlap distribution `10 * |<v_0 | v_j>|^2` in `Z[sqrt(5)]`
    for the 36-ray Valentiner orbit of `3.A_6` in `CP^2`:
    `1*(10) + 10*(2) + 5*(6) + 10*(3 + sqrt(5)) + 10*(3 - sqrt(5))`. -/
def design3A6_36RayOverlaps10 : List (Int × ZSqrt5) :=
  [(1, ⟨10, 0⟩), (10, ⟨2, 0⟩), (5, ⟨6, 0⟩), (10, ⟨3, 1⟩), (10, ⟨3, -1⟩)]

/-- HEADLINE EXTENSION THEOREM (Exact Algebraic `Z[sqrt(5)]` Welch Moments — Zero Floats!):
    Certifies directly in `Z[sqrt(5)]` inside the zero-axiom Lean kernel that:
      (1) `2.A_5` 12-ray orbit in `C^2` (`D_t = t + 1`) has ZERO `sqrt(5)` residue for `t = 1..6`,
          saturates the Welch bound `F_t = 1/(t+1)` for `t = 1, 2, 3, 4, 5` (exact 5-design!),
          and breaks down at `t = 6` with exact gap `F_6 - 1/7 = 43/300 - 1/7 = 1/2100`;
      (2) `3.A_6` 45-ray Valentiner orbit in `C^3` (`D_t = (t+1)(t+2)/2`) has ZERO `sqrt(5)` residue,
          saturates Welch `F_t = 1/D_t` for `t = 1, 2, 3` (exact 3-design!), and has exact `t = 4`
          gap `F_4 - 1/15 = 97/1440 - 1/15 = 1/1440`;
      (3) `3.A_6` 36-ray Valentiner orbit in `C^3` has ZERO `sqrt(5)` residue, saturates Welch for
          `t = 1, 2, 3` (exact 3-design!), and has exact `t = 4` gap `F_4 - 1/15 = 151/2250 - 1/15 = 1/2250`. -/
theorem cert_exact_zsqrt5_welch_moments_2A5_and_3A6 :
    -- (1) 2.A_5 12-ray exact 5-design (t = 1..5) and t = 6 gap 1/2100:
    (zsqrt5MomentSum design2A5_12RayOverlaps10 1 = ⟨60, 0⟩ ∧ 2 * 60 = 12 * (10 : Int) ^ 1) ∧
    (zsqrt5MomentSum design2A5_12RayOverlaps10 2 = ⟨400, 0⟩ ∧ 3 * 400 = 12 * (10 : Int) ^ 2) ∧
    (zsqrt5MomentSum design2A5_12RayOverlaps10 3 = ⟨3000, 0⟩ ∧ 4 * 3000 = 12 * (10 : Int) ^ 3) ∧
    (zsqrt5MomentSum design2A5_12RayOverlaps10 4 = ⟨24000, 0⟩ ∧ 5 * 24000 = 12 * (10 : Int) ^ 4) ∧
    (zsqrt5MomentSum design2A5_12RayOverlaps10 5 = ⟨200000, 0⟩ ∧ 6 * 200000 = 12 * (10 : Int) ^ 5) ∧
    (zsqrt5MomentSum design2A5_12RayOverlaps10 6 = ⟨1720000, 0⟩ ∧
     2100 * (7 * 1720000 - 12 * (10 : Int) ^ 6) = 7 * 12 * (10 : Int) ^ 6) ∧
    -- (2) 3.A_6 45-ray exact 3-design (t = 1..3) and t = 4 gap 1/1440:
    (zsqrt5MomentSum design3A6_45RayOverlaps8 1 = ⟨120, 0⟩ ∧ 3 * 120 = 45 * (8 : Int) ^ 1) ∧
    (zsqrt5MomentSum design3A6_45RayOverlaps8 2 = ⟨480, 0⟩ ∧ 6 * 480 = 45 * (8 : Int) ^ 2) ∧
    (zsqrt5MomentSum design3A6_45RayOverlaps8 3 = ⟨2304, 0⟩ ∧ 10 * 2304 = 45 * (8 : Int) ^ 3) ∧
    (zsqrt5MomentSum design3A6_45RayOverlaps8 4 = ⟨12416, 0⟩ ∧
     1440 * (15 * 12416 - 45 * (8 : Int) ^ 4) = 15 * 45 * (8 : Int) ^ 4) ∧
    -- (3) 3.A_6 36-ray exact 3-design (t = 1..3) and t = 4 gap 1/2250:
    (zsqrt5MomentSum design3A6_36RayOverlaps10 1 = ⟨120, 0⟩ ∧ 3 * 120 = 36 * (10 : Int) ^ 1) ∧
    (zsqrt5MomentSum design3A6_36RayOverlaps10 2 = ⟨600, 0⟩ ∧ 6 * 600 = 36 * (10 : Int) ^ 2) ∧
    (zsqrt5MomentSum design3A6_36RayOverlaps10 3 = ⟨3600, 0⟩ ∧ 10 * 3600 = 36 * (10 : Int) ^ 3) ∧
    (zsqrt5MomentSum design3A6_36RayOverlaps10 4 = ⟨24160, 0⟩ ∧
     2250 * (15 * 24160 - 36 * (10 : Int) ^ 4) = 15 * 36 * (10 : Int) ^ 4) :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
   ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
   ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- Constructive mod-5 division decomposition: every `u : Nat` is `5*q + r` with `r in {0..4}`. -/
private theorem nat_mod5_decomp : ∀ u : Nat,
    (∃ q, u = 5 * q) ∨ (∃ q, u = 5 * q + 1) ∨ (∃ q, u = 5 * q + 2) ∨
    (∃ q, u = 5 * q + 3) ∨ (∃ q, u = 5 * q + 4)
  | 0 => Or.inl ⟨0, rfl⟩
  | u + 1 =>
    match nat_mod5_decomp u with
    | Or.inl ⟨q, hq⟩ => Or.inr (Or.inl ⟨q, congrArg Nat.succ hq⟩)
    | Or.inr (Or.inl ⟨q, hq⟩) => Or.inr (Or.inr (Or.inl ⟨q, congrArg Nat.succ hq⟩))
    | Or.inr (Or.inr (Or.inl ⟨q, hq⟩)) => Or.inr (Or.inr (Or.inr (Or.inl ⟨q, congrArg Nat.succ hq⟩)))
    | Or.inr (Or.inr (Or.inr (Or.inl ⟨q, hq⟩))) => Or.inr (Or.inr (Or.inr (Or.inr ⟨q, congrArg Nat.succ hq⟩)))
    | Or.inr (Or.inr (Or.inr (Or.inr ⟨q, hq⟩))) =>
      Or.inl ⟨q + 1, by rw [hq]; rfl⟩

private def mod5Rem : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | n + 5 => mod5Rem n

private theorem mod5Rem_add_five : ∀ a q : Nat, mod5Rem (5 * q + a) = mod5Rem a
  | a, 0 => by rw [Nat.zero_add]
  | a, q + 1 => by
    have h : 5 * (q + 1) + a = (5 * q + a) + 5 :=
      nat_mpoly_eq [q, a]
        (.add (.mul (.const 5) (.add (.var 0) (.const 1))) (.var 1))
        (.add (.add (.mul (.const 5) (.var 0)) (.var 1)) (.const 5)) rfl
    rw [h]
    change mod5Rem (5 * q + a) = mod5Rem a
    exact mod5Rem_add_five a q

private theorem mul_five_cancel_nat : ∀ {a b : Nat}, 5 * a = 5 * b → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Nat.noConfusion h
  | _ + 1, 0, h => Nat.noConfusion h
  | a + 1, b + 1, h => by
    have hstep : 5 * a + 5 = 5 * b + 5 := h
    exact congrArg Nat.succ (mul_five_cancel_nat
      (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hstep))))))

/-- Constructive zero-axiom proof that `sqrt(5)` is irrational (`u^2 != 5 * v^2` for all `v > 0`). -/
theorem sqrt5_irrational_nat : ∀ u v : Nat, v > 0 → u * u ≠ 5 * (v * v) := by
  apply nat_strong_ind (fun u => ∀ v : Nat, v > 0 → u * u ≠ 5 * (v * v))
  intro u ih v hv heq
  let vp := NatPolyExpr.var; let cp := NatPolyExpr.const
  have hrem0 : mod5Rem (5 * (v * v)) = 0 := by
    have h := mod5Rem_add_five 0 (v * v)
    rw [Nat.add_zero] at h
    exact h
  rcases nat_mod5_decomp u with ⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨q, rfl⟩
  · cases q with
    | zero =>
      cases v with
      | zero => exact nat_not_lt_zero 0 hv
      | succ v' =>
        have hpos : 5 * ((v' + 1) * (v' + 1)) = 5 * ((v' + 1) * v' + v') + 5 := rfl
        rw [hpos] at heq
        exact Nat.noConfusion heq
    | succ q' =>
      let q := q' + 1
      have hsq : (5 * q) * (5 * q) = 5 * (5 * (q * q)) :=
        nat_mpoly_eq [q] (.mul (.mul (cp 5) (vp 0)) (.mul (cp 5) (vp 0)))
                         (.mul (cp 5) (.mul (cp 5) (.mul (vp 0) (vp 0)))) rfl
      rw [hsq] at heq
      have hvv : v * v = 5 * (q * q) := (mul_five_cancel_nat heq).symm
      have hv_rem0 : mod5Rem (5 * (q * q)) = 0 := by
        have h := mod5Rem_add_five 0 (q * q); rw [Nat.add_zero] at h; exact h
      rcases nat_mod5_decomp v with ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩
      · have hvr : (5 * r) * (5 * r) = 5 * (5 * (r * r)) :=
          nat_mpoly_eq [r] (.mul (.mul (cp 5) (vp 0)) (.mul (cp 5) (vp 0)))
                           (.mul (cp 5) (.mul (cp 5) (.mul (vp 0) (vp 0)))) rfl
        rw [hvr] at hvv
        have hqq : q * q = 5 * (r * r) := (mul_five_cancel_nat hvv).symm
        have hr_pos : r > 0 := by
          cases r with
          | zero => exact False.elim (nat_not_lt_zero 0 hv)
          | succ r' => exact Nat.succ_pos r'
        have hq_lt : q < 5 * q := by
          have h5q : 5 * q = (q + 1) + (3 * q + (q - 1)) := by
            dsimp only [q]
            exact nat_mpoly_eq [q']
              (.mul (cp 5) (.add (vp 0) (cp 1)))
              (.add (.add (.add (vp 0) (cp 1)) (cp 1))
                    (.add (.mul (cp 3) (.add (vp 0) (cp 1))) (vp 0))) rfl
          rw [h5q]
          exact nat_le_add_right (q + 1) _
        exact ih q hq_lt r hr_pos hqq
      · have hs : (5 * r + 1) * (5 * r + 1) = 5 * (5 * r * r + 2 * r) + 1 :=
          nat_mpoly_eq [r] (.mul (.add (.mul (cp 5) (vp 0)) (cp 1)) (.add (.mul (cp 5) (vp 0)) (cp 1)))
            (.add (.mul (cp 5) (.add (.mul (.mul (cp 5) (vp 0)) (vp 0)) (.mul (cp 2) (vp 0)))) (cp 1)) rfl
        have hm := congrArg mod5Rem hvv
        rw [hs, mod5Rem_add_five, hv_rem0] at hm; exact Nat.noConfusion hm
      · have hs : (5 * r + 2) * (5 * r + 2) = 5 * (5 * r * r + 4 * r) + 4 :=
          nat_mpoly_eq [r] (.mul (.add (.mul (cp 5) (vp 0)) (cp 2)) (.add (.mul (cp 5) (vp 0)) (cp 2)))
            (.add (.mul (cp 5) (.add (.mul (.mul (cp 5) (vp 0)) (vp 0)) (.mul (cp 4) (vp 0)))) (cp 4)) rfl
        have hm := congrArg mod5Rem hvv
        rw [hs, mod5Rem_add_five, hv_rem0] at hm; exact Nat.noConfusion hm
      · have hs : (5 * r + 3) * (5 * r + 3) = 5 * (5 * r * r + 6 * r + 1) + 4 :=
          nat_mpoly_eq [r] (.mul (.add (.mul (cp 5) (vp 0)) (cp 3)) (.add (.mul (cp 5) (vp 0)) (cp 3)))
            (.add (.mul (cp 5) (.add (.add (.mul (.mul (cp 5) (vp 0)) (vp 0)) (.mul (cp 6) (vp 0))) (cp 1))) (cp 4)) rfl
        have hm := congrArg mod5Rem hvv
        rw [hs, mod5Rem_add_five, hv_rem0] at hm; exact Nat.noConfusion hm
      · have hs : (5 * r + 4) * (5 * r + 4) = 5 * (5 * r * r + 8 * r + 3) + 1 :=
          nat_mpoly_eq [r] (.mul (.add (.mul (cp 5) (vp 0)) (cp 4)) (.add (.mul (cp 5) (vp 0)) (cp 4)))
            (.add (.mul (cp 5) (.add (.add (.mul (.mul (cp 5) (vp 0)) (vp 0)) (.mul (cp 8) (vp 0))) (cp 3))) (cp 1)) rfl
        have hm := congrArg mod5Rem hvv
        rw [hs, mod5Rem_add_five, hv_rem0] at hm; exact Nat.noConfusion hm
  · have hs : (5 * q + 1) * (5 * q + 1) = 5 * (5 * q * q + 2 * q) + 1 :=
      nat_mpoly_eq [q] (.mul (.add (.mul (cp 5) (vp 0)) (cp 1)) (.add (.mul (cp 5) (vp 0)) (cp 1)))
        (.add (.mul (cp 5) (.add (.mul (.mul (cp 5) (vp 0)) (vp 0)) (.mul (cp 2) (vp 0)))) (cp 1)) rfl
    have hm := congrArg mod5Rem heq
    rw [hs, mod5Rem_add_five, hrem0] at hm; exact Nat.noConfusion hm
  · have hs : (5 * q + 2) * (5 * q + 2) = 5 * (5 * q * q + 4 * q) + 4 :=
      nat_mpoly_eq [q] (.mul (.add (.mul (cp 5) (vp 0)) (cp 2)) (.add (.mul (cp 5) (vp 0)) (cp 2)))
        (.add (.mul (cp 5) (.add (.mul (.mul (cp 5) (vp 0)) (vp 0)) (.mul (cp 4) (vp 0)))) (cp 4)) rfl
    have hm := congrArg mod5Rem heq
    rw [hs, mod5Rem_add_five, hrem0] at hm; exact Nat.noConfusion hm
  · have hs : (5 * q + 3) * (5 * q + 3) = 5 * (5 * q * q + 6 * q + 1) + 4 :=
      nat_mpoly_eq [q] (.mul (.add (.mul (cp 5) (vp 0)) (cp 3)) (.add (.mul (cp 5) (vp 0)) (cp 3)))
        (.add (.mul (cp 5) (.add (.add (.mul (.mul (cp 5) (vp 0)) (vp 0)) (.mul (cp 6) (vp 0))) (cp 1))) (cp 4)) rfl
    have hm := congrArg mod5Rem heq
    rw [hs, mod5Rem_add_five, hrem0] at hm; exact Nat.noConfusion hm
  · have hs : (5 * q + 4) * (5 * q + 4) = 5 * (5 * q * q + 8 * q + 3) + 1 :=
      nat_mpoly_eq [q] (.mul (.add (.mul (cp 5) (vp 0)) (cp 4)) (.add (.mul (cp 5) (vp 0)) (cp 4)))
        (.add (.mul (cp 5) (.add (.add (.mul (.mul (cp 5) (vp 0)) (vp 0)) (.mul (cp 8) (vp 0))) (cp 3))) (cp 1)) rfl
    have hm := congrArg mod5Rem heq
    rw [hs, mod5Rem_add_five, hrem0] at hm; exact Nat.noConfusion hm

private def intNatAbs : Int → Nat
  | .ofNat n => n
  | .negSucc n => n + 1

private theorem int_sq_eq_ofNat_natAbs_sq : ∀ z : Int,
    z * z = Int.ofNat (intNatAbs z * intNatAbs z)
  | .ofNat _ => rfl
  | .negSucc _ => rfl

private def qsqrt5NormProdLhs : MPolyExpr :=
  .mul (.sub (.mul (.var 0) (.var 0)) (.mul (.const 5) (.mul (.var 1) (.var 1))))
       (.sub (.mul (.var 2) (.var 2)) (.mul (.const 5) (.mul (.var 3) (.var 3))))

private def qsqrt5NormProdRhs : MPolyExpr :=
  .sub (.pow (.add (.mul (.var 0) (.var 2)) (.mul (.const 5) (.mul (.var 1) (.var 3)))) 2)
       (.mul (.const 5) (.pow (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) 2))

private def qsqrt5Norm80Lhs : MPolyExpr :=
  .pow (.mul (.const 3) (.sub (.mul (.var 0) (.var 0)) (.mul (.const 5) (.mul (.var 1) (.var 1))))) 2

private def qsqrt5Norm80Rhs : MPolyExpr :=
  .sub (.pow (.sub (.const 0) (.mul (.const 3) (.add (.mul (.var 0) (.var 0)) (.mul (.const 5) (.mul (.var 1) (.var 1)))))) 2)
       (.mul (.const 5) (.pow (.sub (.const 0) (.mul (.const 6) (.mul (.var 0) (.var 1)))) 2))

private theorem int_eq_zero_of_sq_eq_zero : ∀ {z : Int}, z * z = 0 → z = 0
  | .ofNat 0, _ => rfl
  | .ofNat (_ + 1), h => nomatch h
  | .negSucc _, h => nomatch h

/-- HEADLINE EXTENSION THEOREM (Galois Field-of-Definition Obstruction in `Q(sqrt(5), zeta_3)`):
    In `K = Q(sqrt(5), zeta_3) = Q(sqrt(5))(sqrt(-3))`, any root `lam` of the `C_10` stabilizer
    eigenvalue polynomial `lam^2 - phi * lam + 1 = 0` (`phi = (1 + sqrt(5))/2`) would give
    `z = (4 * lam - 2 * phi)` satisfying `z^2 = -10 + 2 * sqrt(5)`. Writing
    `D * z = (a + b * sqrt(5)) + (c + d * sqrt(5)) * sqrt(-3)` for integers `a, b, c, d` and
    denominator `D > 0` yields NO SOLUTION!
    (Hence no rank-1 projector in `M_2(Q(sqrt(5), zeta_3))` has a 12-ray `2.A_5` orbit;
    realizing the 12-ray orbit requires adjoining `zeta_5`, while its squared overlaps lie in `Q(sqrt(5))`!) -/
theorem galois_c10_eigenvalue_obstruction_in_qsqrt5_zeta3
    (a b c d : Int) (D : Nat) (hD : D > 0)
    -- $\{1, \sqrt{5}, \sqrt{-3}, \sqrt{5}\sqrt{-3}\}$ coordinates of $(D \cdot z)^2 = D^2 (-10 + 2\sqrt{5})$:
    (h_re  : (a * a + 5 * b * b) - 3 * (c * c + 5 * d * d) = -10 * (D : Int) * (D : Int))
    (h_s5  : 2 * a * b - 6 * c * d = 2 * (D : Int) * (D : Int))
    (h_im3 : 2 * (a * c + 5 * b * d) = 0)
    (h_both: 2 * (a * d + b * c) = 0) : False := by
  have him3_0 : a * c + 5 * b * d = 0 := by
    have h0 : 2 * (a * c + 5 * b * d) = 2 * 0 := h_im3
    have hassoc : 5 * (b * d) = 5 * b * d := (int_mul_assoc 5 b d).symm
    exact int_two_mul_cancel h0
  have hboth_0 : a * d + b * c = 0 :=
    int_two_mul_cancel (h_both : 2 * (a * d + b * c) = 2 * 0)
  -- `Q(sqrt(5))`-norm multiplicativity `(a^2 - 5*b^2)*(c^2 - 5*d^2) = (a*c + 5*b*d)^2 - 5*(a*d + b*c)^2`:
  have hcross_norm :
      (a * a - 5 * (b * b)) * (c * c - 5 * (d * d)) =
      (a * c + 5 * (b * d)) ^ (2 : Nat) - 5 * ((a * d + b * c) ^ (2 : Nat)) :=
    mpoly_eq [a, b, c, d] qsqrt5NormProdLhs qsqrt5NormProdRhs rfl
  rw [← int_mul_assoc 5 b d, him3_0, hboth_0] at hcross_norm
  have hzero_rhs : (0 : Int) ^ (2 : Nat) - 5 * ((0 : Int) ^ (2 : Nat)) = 0 := rfl
  rw [hzero_rhs] at hcross_norm
  -- Either `a^2 - 5*b^2 = 0` (forcing `a = b = 0`) OR `c^2 - 5*d^2 = 0` (forcing `c = d = 0`):
  have hzero_ab_or_cd : (a = 0 ∧ b = 0) ∨ (c = 0 ∧ d = 0) := by
    cases ha0 : isIntZero (a * a - 5 * (b * b)) with
    | true =>
      have hab0 : a * a = 5 * (b * b) := int_eq_of_sub_eq_zero (int_eq_of_isIntZero ha0)
      cases hb_abs : intNatAbs b with
      | zero =>
        have hb0 : b = 0 := by
          cases b with
          | ofNat n => dsimp [intNatAbs] at hb_abs; subst hb_abs; rfl
          | negSucc n => dsimp [intNatAbs] at hb_abs; exact Nat.noConfusion hb_abs
        rw [hb0] at hab0
        exact Or.inl ⟨int_eq_zero_of_sq_eq_zero hab0, hb0⟩
      | succ bn =>
        rw [int_sq_eq_ofNat_natAbs_sq a, int_sq_eq_ofNat_natAbs_sq b, hb_abs] at hab0
        exact False.elim (sqrt5_irrational_nat (intNatAbs a) (bn + 1) (Nat.succ_pos bn)
          (Int.ofNat.inj hab0))
    | false =>
      have hna : a * a - 5 * (b * b) ≠ 0 := fun h => by rw [h] at ha0; exact Bool.noConfusion ha0
      have hcd0 : c * c - 5 * (d * d) = 0 := by
        cases hcd_z : isIntZero (c * c - 5 * (d * d)) with
        | true => exact int_eq_of_isIntZero hcd_z
        | false =>
          have hnc : c * c - 5 * (d * d) ≠ 0 := fun h => by
            rw [h] at hcd_z; exact Bool.noConfusion hcd_z
          exact False.elim (int_mul_ne_zero hna hnc hcross_norm)
      have hcd_eq : c * c = 5 * (d * d) := int_eq_of_sub_eq_zero hcd0
      cases hd_abs : intNatAbs d with
      | zero =>
        have hd0 : d = 0 := by
          cases d with
          | ofNat n => dsimp [intNatAbs] at hd_abs; subst hd_abs; rfl
          | negSucc n => dsimp [intNatAbs] at hd_abs; exact Nat.noConfusion hd_abs
        rw [hd0] at hcd_eq
        exact Or.inr ⟨int_eq_zero_of_sq_eq_zero hcd_eq, hd0⟩
      | succ dn =>
        rw [int_sq_eq_ofNat_natAbs_sq c, int_sq_eq_ofNat_natAbs_sq d, hd_abs] at hcd_eq
        exact False.elim (sqrt5_irrational_nat (intNatAbs c) (dn + 1) (Nat.succ_pos dn)
          (Int.ofNat.inj hcd_eq))
  rcases hzero_ab_or_cd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- `a = 0, b = 0`: `3*(c^2 + 5*d^2) = 10*D^2` and `-6*c*d = 2*D^2`, so `(3*(c^2 - 5*d^2))^2 = 5*(4*D^2)^2`!
    have hnorm80 :
        (3 * (c * c - 5 * (d * d))) ^ (2 : Nat) =
        ((0 * 0 + 5 * 0 * 0) - 3 * (c * c + 5 * (d * d))) ^ (2 : Nat) -
        5 * ((2 * 0 * 0 - 6 * (c * d)) ^ (2 : Nat)) :=
      mpoly_eq [c, d] qsqrt5Norm80Lhs qsqrt5Norm80Rhs rfl
    rw [← int_mul_assoc 5 d d, ← int_mul_assoc 6 c d, h_re, h_s5] at hnorm80
    have hrhs80 :
        (-10 * (D : Int) * (D : Int)) ^ (2 : Nat) -
        5 * ((2 * (D : Int) * (D : Int)) ^ (2 : Nat)) =
        Int.ofNat (5 * ((4 * (D * D)) * (4 * (D * D)))) := by
      have hcast : Int.ofNat (5 * ((4 * (D * D)) * (4 * (D * D)))) =
                   5 * ((4 * ((D : Int) * (D : Int))) * (4 * ((D : Int) * (D : Int)))) := rfl
      rw [hcast]
      exact poly1_eq (D : Int)
        (.sub (.pow (.mul (.mul (.const (-10)) .var) .var) 2)
              (.mul (.const 5) (.pow (.mul (.mul (.const 2) .var) .var) 2)))
        (.mul (.const 5) (.mul (.mul (.const 4) (.mul .var .var))
                               (.mul (.const 4) (.mul .var .var)))) rfl
    have hpow2_sq : ∀ z : Int, z ^ (2 : Nat) = z * z := fun z =>
      poly1_eq z (.pow .var 2) (.mul .var .var) rfl
    rw [hrhs80, hpow2_sq, int_sq_eq_ofNat_natAbs_sq (3 * (c * c - 5 * d * d))] at hnorm80
    have h4D_pos : 4 * (D * D) > 0 :=
      Nat.mul_pos (Nat.succ_pos 3) (Nat.mul_pos hD hD)
    exact sqrt5_irrational_nat (intNatAbs (3 * (c * c - 5 * d * d))) (4 * (D * D))
      h4D_pos (Int.ofNat.inj hnorm80)
  · -- `c = 0, d = 0`: `a^2 + 5*b^2 = -10*D^2`, contradicting `a^2 + 5*b^2 >= 0` and `-10*D^2 < 0`!
    have hnonneg : (0 : Int) ≤ (a * a + 5 * b * b) - 3 * (0 * 0 + 5 * 0 * 0) := by
      have hsimp : (a * a + 5 * b * b) - 3 * (0 * 0 + 5 * 0 * 0) = a * a + 5 * (b * b) := by
        have h0 : 3 * (0 * 0 + 5 * 0 * 0) = (0 : Int) := rfl
        rw [h0]
        change (a * a + 5 * b * b) + 0 = a * a + 5 * (b * b)
        rw [int_add_zero, int_mul_assoc 5 b b]
      rw [hsimp, ← int_add_zero 0]
      exact int_add_le_add (int_nonneg_sq a)
        (int_mul_nonneg (int_nonneg_ofNat 5) (int_nonneg_sq b))
    rw [h_re] at hnonneg
    have hD_int_pos : (D : Int) > 0 := (nat_le_iff_int_ofNat_le 1 D).1 hD
    have hneg : -10 * (D : Int) * (D : Int) < 0 := by
      have h10D : 10 * ((D : Int) * (D : Int)) > 0 :=
        int_mul_pos (Int.NonNeg.mk 9) (int_mul_pos hD_int_pos hD_int_pos)
      have heq : -10 * (D : Int) * (D : Int) = -(10 * ((D : Int) * (D : Int))) :=
        poly1_eq (D : Int)
          (.mul (.mul (.const (-10)) .var) .var)
          (.neg (.mul (.const 10) (.mul .var .var))) rfl
      rw [heq, ← int_mul_one (-(10 * ((D : Int) * (D : Int))))]
      exact int_neg_mul_pos_of_pos h10D (Int.NonNeg.mk 0)
    exact int_not_lt_of_le hnonneg hneg

-- =========================================================================
-- 5. Stage I Exact Arithmetic Certificates
-- =========================================================================

theorem cert_psu3_2_first_principles_matches_ennola :
    let d_untw : List Nat := [1, 1, 1, 1, 2, 8]
    let d_tw : List Nat := [3, 3, 3, 3, 6]
    sumSq d_untw = 72 ∧ sumSq d_tw = 72 ∧
    (sumPow d_tw 3 : Int) - (sumPow d_untw 3 : Int) = -200 ∧
    (sumPow d_tw 4 : Int) - (sumPow d_untw 4 : Int) = -2496 ∧
    psu3ScaledDiff 2 3 = 27 * (-200) ∧
    psu3ScaledDiff 2 4 = 81 * (-2496) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem cert_psl3_4_and_psu3_5_ennola_sign_flip :
    psl3ScaledDiff 4 3 = 27 * 213320 ∧
    psl3ScaledDiff 4 4 = 81 * 28694400 ∧
    psu3ScaledDiff 5 3 = 27 * (-528320) ∧
    psu3ScaledDiff 5 4 = 81 * (-108474240) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem cert_stage1_projective_t_designs :
    (sumList [2, 2, 2, 2, 2, 2]) ^ 2 = 6 * sumSq [2, 2, 2, 2, 2, 2] ∧
    (sumList [9, 9, 9, 9, 9, 9, 9, 9, 9, 9]) ^ 2 = 10 * sumSq [9, 9, 9, 9, 9, 9, 9, 9, 9, 9] ∧
    (sumList [18, 18, 18, 18, 18, 18, 18, 18, 18, 18]) ^ 2 =
      10 * sumSq [18, 18, 18, 18, 18, 18, 18, 18, 18, 18] :=
  ⟨rfl, rfl, rfl⟩

end COTG
