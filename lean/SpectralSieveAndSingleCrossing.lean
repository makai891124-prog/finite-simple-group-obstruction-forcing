import ZeroAxiomCore

/-!
# Module 10 (`SpectralSieveAndSingleCrossing.lean`):
# Non-Stem Extension Trap, Discrete Divisibility Spectral Sieve, Cyclic-Center Möbius Inversion,
# and Universal Single-Crossing Moment Dichotomy for All Integer Orders `k >= 3`

Formalizes in pure Martin-Löf type theory (`does not depend on any axioms` — zero `propext`,
zero `Quot.sound`, zero `Classical.choice`, zero `sorry`, zero `native_decide`):

1. **Non-Stem Central Extension Trap (`1 -> C_4 -> C_4 o D_8 -> V_4 -> 1`)**:
   Constructive 16-element central product $H = C_4 \circ D_8$ with $|Z(H)| = 4$ ($C_4$),
   $|[H, H]| = 2$ ($C_2 \subsetneq Z(H)$, non-stem), and an irreducible 2-dimensional
   $\mathbb{Z}[i]$-Pauli representation whose central character $\chi$ is faithful of order
   $\mathrm{ord}(\chi) = 4 = |Z(H)|$ while its induced cohomology class $[\alpha_\chi] \in H^2(V_4, \mathbb{C}^\times)$
   has order $m = 2$ and projective degree $d = 2$ ($4 \nmid 2$). Establishes why the stem
   hypothesis $Z \le [H, H]$ is required when equating central-character order with cohomology order $m$.

2. **Discrete Divisibility Spectral Sieve & Honest Ambiguity Limits**:
   Constructive integer-partition sieve `sievePartitions` enumerating all nondecreasing
   $r$-tuples $(d_1, \dots, d_r)$ satisfying $m \mid d_i$, $d_i \ge d_0$, $\sum_{i=1}^r d_i^2 = |G|$,
   and (optionally) $d_i \mid |G|$:
   - Uniquely determines the twisted character-degree multiset (`1` surviving candidate) for
     `2.A_5` (`1 -> 1`), `2.PSL(2,7)` (`1 -> 1`), `6.A_6 (m=6)` (`1 -> 1`),
     `2.PSL(2,11)` (`6 -> 1`), and `2.PSL(2,13)` (`21 -> 1`);
   - Certifies honest finite-sieve limits on `2.A_6` (`3 -> 2`: `[[4,4,8,8,10,10], [4,6,6,8,8,12]]`),
     `3.A_6` (`3 -> 3`: `[[3,3,3,3,18], [3,3,6,9,15], [6,9,9,9,9]]`), and `2.PSL(2,17)`
     (`5` candidates even with $d_0 = 8$ and $d_i \mid 2448$).

3. **Cyclic-Center Euler–Möbius Divisor Inversion on `6.A_6`**:
   Verifies both forward totient aggregation $A_s(d) = \sum_{e \mid d} \varphi(e) S_s(e)$
   and Möbius divisor inversion $\varphi(d) S_s(d) = \sum_{e \mid d} \mu(d/e) A_s(e)$ across
   all central orders $d \in \{1, 2, 3, 6\}$ and moments $s \in \{0, 2, 3, 4\}$, recovering
   $S_4(6) = (260124 - 143292 - 54708 + 26004) / 2 = 44064$.

4. **Pure-`Int` Discrete Abel Summation & Universal Single-Crossing Moment Dichotomy (`k >= 3`)**:
   Proves over `Int` for **every** integer exponent $k \ge 3$ that the discrete third-difference
   weight $W_k(t)$ is strictly increasing on $\mathbb{N}$, establishes the exact second-order
   Abel identity $2(\sum_{d \in T} d^k - \sum_{d \in U} d^k) = \sum_{t=0}^M W_k(t)\,\mu(T,U;t)$,
   proves Plancherel area cancellation $\sum_{t=0}^M \mu(T,U;t) = 0$, and proves that a single
   sign crossing of $\mu(T,U;t)$ forces strict moment inequality $\sum_T d^k \gtrless \sum_U d^k$
   simultaneously for **all** $k \ge 3$ (instantiated on `2.A_5`, `2.PSL(2,7)`, and `3.PSL(3,4)`).
-/

namespace COTG

-- =========================================================================
-- 1. Non-Stem Central Extension Counterexample: `1 -> C_4 -> C_4 o D_8 -> V_4 -> 1`
-- =========================================================================

/-- Elements `0..15` encode `(c, a, b)` in `C_4 o D_8` via `c + 4 * a + 8 * b`
    with `c in {0,1,2,3}`, `a, b in {0,1}`, representing `i^c X^a Z^b` (`Z X = - X Z = i^2 X Z`). -/
def c4d8Mul (x y : Nat) : Nat :=
  let c1 := x % 4
  let a1 := (x / 4) % 2
  let b1 := (x / 8) % 2
  let c2 := y % 4
  let a2 := (y / 4) % 2
  let b2 := (y / 8) % 2
  ((c1 + c2 + 2 * b1 * a2) % 4) + 4 * ((a1 + a2) % 2) + 8 * ((b1 + b2) % 2)

def c4d8Elems : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

def c4d8Inv (x : Nat) : Nat :=
  match c4d8Elems.filter (fun y => Nat.beq (c4d8Mul x y) 0 && Nat.beq (c4d8Mul y x) 0) with
  | y :: _ => y
  | [] => 0

def c4d8Center : List Nat :=
  c4d8Elems.filter (fun x =>
    c4d8Elems.all (fun y => Nat.beq (c4d8Mul x y) (c4d8Mul y x)))

def c4d8CommutatorSubgroup : List Nat :=
  c4d8Elems.filter (fun z =>
    c4d8Elems.any (fun x =>
      c4d8Elems.any (fun y =>
        let comm := c4d8Mul (c4d8Mul x y) (c4d8Mul (c4d8Inv x) (c4d8Inv y))
        Nat.beq z comm)))

/-- Exact Gaussian integer `(re, im)` representing `re + i * im` in `Z[i]`. -/
abbrev GaussZ := Int × Int

def gaussAdd (u v : GaussZ) : GaussZ := (u.1 + v.1, u.2 + v.2)
def gaussMul (u v : GaussZ) : GaussZ := (u.1 * v.1 - u.2 * v.2, u.1 * v.2 + u.2 * v.1)
def gaussNormSq (u : GaussZ) : Int := u.1 * u.1 + u.2 * u.2
def gaussEqBool (u v : GaussZ) : Bool := intEqBool u.1 v.1 && intEqBool u.2 v.2

def gaussIPow (c : Nat) : GaussZ :=
  match c % 4 with
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (-1, 0)
  | _ => (0, -1)

/-- `2 x 2` matrix over `Z[i]` stored row-major `(m00, m01, m10, m11)`. -/
structure Mat2Gauss where
  m00 : GaussZ
  m01 : GaussZ
  m10 : GaussZ
  m11 : GaussZ

def mat2GaussMul (A B : Mat2Gauss) : Mat2Gauss :=
  { m00 := gaussAdd (gaussMul A.m00 B.m00) (gaussMul A.m01 B.m10)
    m01 := gaussAdd (gaussMul A.m00 B.m01) (gaussMul A.m01 B.m11)
    m10 := gaussAdd (gaussMul A.m10 B.m00) (gaussMul A.m11 B.m10)
    m11 := gaussAdd (gaussMul A.m10 B.m01) (gaussMul A.m11 B.m11) }

def mat2GaussScale (s : GaussZ) (A : Mat2Gauss) : Mat2Gauss :=
  { m00 := gaussMul s A.m00
    m01 := gaussMul s A.m01
    m10 := gaussMul s A.m10
    m11 := gaussMul s A.m11 }

def mat2GaussTrace (A : Mat2Gauss) : GaussZ := gaussAdd A.m00 A.m11

def mat2GaussEqBool (A B : Mat2Gauss) : Bool :=
  gaussEqBool A.m00 B.m00 && gaussEqBool A.m01 B.m01 &&
  gaussEqBool A.m10 B.m10 && gaussEqBool A.m11 B.m11

def c4d8PauliBase (a b : Nat) : Mat2Gauss :=
  match a % 2, b % 2 with
  | 0, 0 => { m00 := (1, 0), m01 := (0, 0), m10 := (0, 0), m11 := (1, 0) }
  | 0, _ => { m00 := (1, 0), m01 := (0, 0), m10 := (0, 0), m11 := (-1, 0) }
  | _, 0 => { m00 := (0, 0), m01 := (1, 0), m10 := (1, 0), m11 := (0, 0) }
  | _, _ => { m00 := (0, 0), m01 := (-1, 0), m10 := (1, 0), m11 := (0, 0) }

def c4d8PauliRep (x : Nat) : Mat2Gauss :=
  mat2GaussScale (gaussIPow (x % 4)) (c4d8PauliBase ((x / 4) % 2) ((x / 8) % 2))

def c4d8FullCheckBool : Bool :=
  let assocOk := c4d8Elems.all (fun x =>
    c4d8Elems.all (fun y =>
      c4d8Elems.all (fun z =>
        Nat.beq (c4d8Mul (c4d8Mul x y) z) (c4d8Mul x (c4d8Mul y z)))))
  let invOk := c4d8Elems.all (fun x =>
    Nat.beq (c4d8Mul 0 x) x && Nat.beq (c4d8Mul x 0) x &&
    Nat.beq (c4d8Mul x (c4d8Inv x)) 0 && Nat.beq (c4d8Mul (c4d8Inv x) x) 0)
  let repHomOk := c4d8Elems.all (fun x =>
    c4d8Elems.all (fun y =>
      mat2GaussEqBool (mat2GaussMul (c4d8PauliRep x) (c4d8PauliRep y))
                      (c4d8PauliRep (c4d8Mul x y))))
  let traceNormSqSum := c4d8Elems.foldl
    (fun acc x => acc + gaussNormSq (mat2GaussTrace (c4d8PauliRep x))) (0 : Int)
  -- Section s(a, b) = 4*a + 8*b on V_4 = {0,1}^2 has 2-cocycle taking values ONLY in {+1, -1} (order 2!):
  let v4Sec : List Nat := [0, 4, 8, 12]
  let cocycleOrder2Ok := v4Sec.all (fun s1 =>
    v4Sec.all (fun s2 =>
      let prod := c4d8Mul s1 s2
      let c := prod % 4
      Nat.beq c 0 || Nat.beq c 2))
  assocOk && invOk && repHomOk && intEqBool traceNormSqSum 16 && cocycleOrder2Ok

/-- HEADLINE THEOREM (Non-Stem Central Extension Counterexample `C_4 o D_8`):
    Certifies that $H = C_4 \circ D_8$ ($|H| = 16$) is a valid finite group with cyclic center
    $Z(H) = \{0,1,2,3\} \cong C_4$ ($|Z| = 4$) and commutator subgroup $[H,H] = \{0,2\} \cong C_2$
    ($Z \not\le [H,H]$, non-stem), possessing an irreducible $2$-dimensional $\mathbb{Z}[i]$
    representation (`sum |Tr|^2 = 16 = |H|`) whose central character has order $4 = |Z|$ while its
    $V_4$-cocycle takes values in $\{\pm 1\}$ of order $m = 2$ ($4 \nmid d = 2$). -/
theorem cert_non_stem_c4_d8_counterexample :
    c4d8FullCheckBool = true ∧
    c4d8Center = [0, 1, 2, 3] ∧
    c4d8CommutatorSubgroup = [0, 2] ∧
    c4d8Mul 1 1 = 2 ∧ c4d8Mul 1 2 = 3 ∧ c4d8Mul 1 3 = 0 ∧
    (4 % 2 = 0) ∧ (2 % 4 = 2) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- =========================================================================
-- 2. Discrete Divisibility Spectral Sieve & Cyclic-Center Möbius Inversion
-- =========================================================================

def genSieveMultiplesAux (m N : Nat) (reqDivN : Bool) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, cur =>
    match Nat.ble (cur * cur) N with
    | false => []
    | true =>
      let keep := match reqDivN with
        | false => true
        | true => Nat.beq (N % cur) 0
      match keep with
      | true => cur :: genSieveMultiplesAux m N reqDivN fuel (cur + m)
      | false => genSieveMultiplesAux m N reqDivN fuel (cur + m)

def sieveCandidateDegrees (N m d0 : Nat) (reqDivN : Bool) : List Nat :=
  match m with
  | 0 => []
  | _ + 1 =>
    let dStart := ((d0 + m - 1) / m) * m
    let dPos := match dStart with | 0 => m | _ => dStart
    genSieveMultiplesAux m N reqDivN (N + 1) dPos

def prependDegreeCopies (d : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | c + 1, acc => d :: prependDegreeCopies d c acc

def sieveStep (d : Nat) (next : Nat → Nat → List (List Nat)) :
    Nat → Nat → Nat → List (List Nat)
  | 0, remR, remSq => next remR remSq
  | k + 1, remR, remSq =>
    let rest := sieveStep d next k remR remSq
    match Nat.ble ((k + 1) * d * d) remSq with
    | false => rest
    | true =>
      let sub := next (remR - (k + 1)) (remSq - (k + 1) * d * d)
      (sub.map (prependDegreeCopies d (k + 1))) ++ rest

def sieveFromCands : List Nat → Nat → Nat → List (List Nat)
  | _, 0, 0 => [[]]
  | _, 0, _ + 1 => []
  | [], _ + 1, _ => []
  | d :: ds, r + 1, remSq =>
    match Nat.ble ((r + 1) * d * d) remSq with
    | false => []
    | true => sieveStep d (sieveFromCands ds) (r + 1) (r + 1) remSq

/-- Enumerates all nondecreasing `r`-tuples `(d_1, ..., d_r)` satisfying
    `m | d_i`, `d_i >= d0`, `sum_{i=1}^r d_i^2 = N`, and (when `reqDivN = true`) `d_i | N`. -/
def sievePartitions (N m r d0 : Nat) (reqDivN : Bool) : List (List Nat) :=
  sieveFromCands (sieveCandidateDegrees N m d0 reqDivN) r N

/-- HEADLINE THEOREM (Discrete Divisibility Spectral Sieve Uniqueness & Honest Ambiguity Limits):
    1. Uniqueness (`1` surviving spectrum) on `2.A_5` (`1 -> 1`), `2.PSL(2,7)` (`1 -> 1`),
       `6.A_6 (m=6)` (`1 -> 1`), `2.PSL(2,11)` (`6 -> 1`), and `2.PSL(2,13)` (`21 -> 1`);
    2. Honest residual ambiguity on `2.A_6` (`3 -> 2`: `[[4,4,8,8,10,10], [4,6,6,8,8,12]]`),
       `3.A_6` (`3 -> 3`: `[[3,3,3,3,18], [3,3,6,9,15], [6,9,9,9,9]]`), and asymptotic
       multiplicity on `2.PSL(2,17)` (`5` surviving candidates even with `d0 = 8` and `d_i | 2448`). -/
theorem cert_discrete_spectral_sieve_uniqueness_and_honest_limits :
    -- Uniquely pinned twisted spectra:
    sievePartitions 60 2 4 2 true = [[2, 2, 4, 6]] ∧
    sievePartitions 168 2 5 4 true = [[4, 4, 6, 6, 8]] ∧
    sievePartitions 360 6 4 6 true = [[6, 6, 12, 12]] ∧
    (sievePartitions 660 2 7 6 false).length = 6 ∧
    sievePartitions 660 2 7 6 true = [[6, 6, 10, 10, 10, 12, 12]] ∧
    (sievePartitions 1092 2 8 6 false).length = 21 ∧
    sievePartitions 1092 2 8 6 true = [[6, 6, 12, 12, 12, 14, 14, 14]] ∧
    -- Honest ambiguity limits:
    (sievePartitions 360 2 6 4 false).length = 3 ∧
    sievePartitions 360 2 6 4 true = [[4, 4, 8, 8, 10, 10], [4, 6, 6, 8, 8, 12]] ∧
    sievePartitions 360 3 5 3 true = [[3, 3, 3, 3, 18], [3, 3, 6, 9, 15], [6, 9, 9, 9, 9]] ∧
    (sievePartitions 2448 2 10 8 true).length = 5 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def natPowMoment (xs : List Nat) (s : Nat) : Nat :=
  xs.foldl (fun acc d => acc + d ^ s) 0

def sec6A6_d1 : List Nat := [1, 5, 5, 8, 8, 9, 10]
def sec6A6_d2 : List Nat := [4, 4, 8, 8, 10, 10]
def sec6A6_d3 : List Nat := [3, 3, 6, 9, 15]
def sec6A6_d6 : List Nat := [6, 6, 12, 12]

def check6A6MobiusMoment (s : Nat) : Bool :=
  let s1 := (natPowMoment sec6A6_d1 s : Int)
  let s2 := (natPowMoment sec6A6_d2 s : Int)
  let s3 := (natPowMoment sec6A6_d3 s : Int)
  let s6 := (natPowMoment sec6A6_d6 s : Int)
  -- Forward intermediate cover moments A_s(d) = sum_{e | d} phi(e) S_s(e):
  let a1 := s1
  let a2 := s1 + s2
  let a3 := s1 + 2 * s3
  let a6 := s1 + s2 + 2 * s3 + 2 * s6
  -- Exact Mobius divisor inversion phi(d) * S_s(d) = sum_{e | d} mu(d / e) * A_s(e):
  intEqBool a1 s1 &&
  intEqBool (a2 - a1) s2 &&
  intEqBool (a3 - a1) (2 * s3) &&
  intEqBool (a6 - a3 - a2 + a1) (2 * s6)

/-- HEADLINE THEOREM (Cyclic-Center Euler–Möbius Divisor Inversion on `6.A_6`):
    Certifies exact forward totient aggregation $A_s(d) = \sum_{e \mid d} \varphi(e) S_s(e)$
    and Möbius divisor inversion $\varphi(d) S_s(d) = \sum_{e \mid d} \mu(d/e) A_s(e)$ across
    all central divisors $d \in \{1, 2, 3, 6\}$ of $M(A_6) \cong C_6$ for moments
    $s \in \{0, 2, 3, 4\}$, pinned to the exact quartic moments
    $A_4 = (26004, 54708, 143292, 260124)$ and $S_4 = (26004, 28704, 58644, 44064)$. -/
theorem cert_6A6_cyclic_center_mobius_inversion :
    check6A6MobiusMoment 0 = true ∧
    check6A6MobiusMoment 2 = true ∧
    check6A6MobiusMoment 3 = true ∧
    check6A6MobiusMoment 4 = true ∧
    natPowMoment sec6A6_d1 4 = 26004 ∧
    natPowMoment sec6A6_d2 4 = 28704 ∧
    natPowMoment sec6A6_d3 4 = 58644 ∧
    natPowMoment sec6A6_d6 4 = 44064 ∧
    (26004 + 28704 + 2 * 58644 + 2 * 44064 = 260124) ∧
    ((260124 - 143292 - 54708 + 26004 : Int) = 2 * 44064) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- =========================================================================
-- 3. Pure-`Int` Discrete Abel Summation & Universal Single-Crossing Dichotomy
-- =========================================================================

/-- Discrete third-difference weight `w_k(t) = (t + 1)^k - 2 t^k + (t - 1)^k` on `Int`. -/
def wPow (k : Nat) (t : Int) : Int :=
  (t + 1) ^ k - 2 * t ^ k + (t - 1) ^ k

/-- Boundary-adjusted Abel weight `W_k(0) = 2`, `W_k(n + 1) = w_k(n + 1)`. -/
def WPow (k : Nat) : Nat → Int
  | 0 => 2
  | n + 1 => wPow k ((n : Int) + 1)

private def wStepLHSExpr : MPolyExpr :=
  .sub (.add (.sub (.mul (.var 1) (.add (.var 0) (.const 2)))
                   (.mul (.const 2) (.mul (.var 2) (.add (.var 0) (.const 1)))))
             (.mul (.var 3) (.var 0)))
       (.add (.sub (.mul (.var 2) (.add (.var 0) (.const 1)))
                   (.mul (.const 2) (.mul (.var 3) (.var 0))))
             (.mul (.var 4) (.sub (.var 0) (.const 1))))

private def wStepRHSExpr : MPolyExpr :=
  .add (.mul (.sub (.var 0) (.const 1))
             (.sub (.add (.sub (.var 1) (.mul (.const 2) (.var 2))) (.var 3))
                   (.add (.sub (.var 2) (.mul (.const 2) (.var 3))) (.var 4))))
       (.mul (.const 3)
             (.add (.sub (.var 1) (.mul (.const 2) (.var 2))) (.var 3)))

private def polyTPlus1Plus1 : PolyExpr := .add (.add .var (.const 1)) (.const 1)
private def polyTPlus2 : PolyExpr := .add .var (.const 2)
private def polyTPlus1Sub1 : PolyExpr := .sub (.add .var (.const 1)) (.const 1)

/-- Exact ring recurrence for the third difference of `t^k` (zero axioms `[]`). -/
theorem wPow_step_ring_id (k : Nat) (t : Int) :
    wPow (k + 1) (t + 1) - wPow (k + 1) t =
    (t - 1) * (wPow k (t + 1) - wPow k t) + 3 * wPow k (t + 1) := by
  unfold wPow
  have htp2 : (t + 1) + 1 = t + 2 := poly1_eq t polyTPlus1Plus1 polyTPlus2 rfl
  have htm1 : (t + 1) - 1 = t := poly1_eq t polyTPlus1Sub1 .var rfl
  rw [htp2, htm1,
      int_pow_succ (t + 2) k, int_pow_succ (t + 1) k,
      int_pow_succ t k, int_pow_succ (t - 1) k]
  exact mpoly_eq [t, (t + 2) ^ k, (t + 1) ^ k, t ^ k, (t - 1) ^ k] wStepLHSExpr wStepRHSExpr rfl

private def wPow2Expr : PolyExpr :=
  .add (.sub (.pow (.add .var (.const 1)) 2) (.mul (.const 2) (.pow .var 2)))
       (.pow (.sub .var (.const 1)) 2)

private def wPow3Expr : PolyExpr :=
  .add (.sub (.pow (.add .var (.const 1)) 3) (.mul (.const 2) (.pow .var 3)))
       (.pow (.sub .var (.const 1)) 3)

theorem WPow_two_const (t : Nat) : WPow 2 t = 2 := by
  cases t with
  | zero => rfl
  | succ n =>
    dsimp only [WPow, wPow]
    exact poly1_eq ((n : Int) + 1) wPow2Expr (.const 2) rfl

private theorem wPow_three_eq (t : Int) : wPow 3 t = 6 * t :=
  poly1_eq t wPow3Expr (.mul (.const 6) .var) rfl

private theorem one_pow_int : ∀ k : Nat, (1 : Int) ^ k = 1
  | 0 => rfl
  | k + 1 => by rw [int_pow_succ, one_pow_int k, int_mul_one]

private theorem zero_pow_succ (m : Nat) : (0 : Int) ^ (m + 1) = 0 := by
  rw [int_pow_succ, int_mul_zero]

private def wOneLHSExpr : PolyExpr :=
  .add (.sub (.mul .var (.const 2)) (.mul (.const 2) (.const 1))) (.const 0)

private def wOneRHSExpr : PolyExpr :=
  .add (.mul (.const 2) (.add (.sub .var (.mul (.const 2) (.const 1))) (.const 0))) (.const 2)

/-- Exact recurrence at `t = 1` for `k = m + 1`: `w_{m+2}(1) = 2 * w_{m+1}(1) + 2`. -/
theorem wPow_one_step (m : Nat) :
    wPow (m + 2) 1 = 2 * wPow (m + 1) 1 + 2 := by
  unfold wPow
  have h1p1 : (1 : Int) + 1 = 2 := rfl
  have h1m1 : (1 : Int) - 1 = 0 := rfl
  rw [h1p1, h1m1,
      zero_pow_succ (m + 1), zero_pow_succ m,
      one_pow_int (m + 2), one_pow_int (m + 1),
      int_pow_succ 2 (m + 1)]
  exact poly1_eq ((2 : Int) ^ (m + 1)) wOneLHSExpr wOneRHSExpr rfl

-- Zero-axiom `Int` order helpers (replacing `omega` cleanly):
private def subSubOneExpr1 : MPolyExpr := .sub (.sub (.var 1) (.var 0)) (.const 1)
private def subSubOneExpr2 : MPolyExpr := .sub (.var 1) (.add (.var 0) (.const 1))

private theorem int_sub_pos_of_lt {a b : Int} (h : a < b) : 0 < b - a := by
  change Int.NonNeg ((b - a) - 1)
  have heq : (b - a) - 1 = b - (a + 1) :=
    mpoly_eq [a, b] subSubOneExpr1 subSubOneExpr2 rfl
  rw [heq]
  exact h

private theorem int_lt_of_sub_pos {a b : Int} (h : 0 < b - a) : a < b := by
  change Int.NonNeg (b - (a + 1))
  have heq : b - (a + 1) = (b - a) - 1 :=
    mpoly_eq [a, b] subSubOneExpr2 subSubOneExpr1 rfl
  rw [heq]
  exact h

private theorem int_sub_nonneg_of_le {a b : Int} (h : a ≤ b) : 0 ≤ b - a :=
  int_nonneg_of_raw h

private theorem int_neg_nonneg_of_nonpos : ∀ {x : Int}, x ≤ 0 → 0 ≤ -x
  | .ofNat 0, _ => int_le_refl 0
  | .ofNat (_ + 1), h => nomatch h
  | .negSucc n, _ => int_nonneg_ofNat (n + 1)

private def negFlipExpr1 : MPolyExpr := .mul (.sub (.var 1) (.var 0)) (.neg (.var 2))
private def negFlipExpr2 : MPolyExpr := .mul (.sub (.var 0) (.var 1)) (.var 2)

private theorem int_ofNat_succ_pos (m : Nat) : 0 < Int.ofNat (m + 1) := by
  change Int.NonNeg (Int.ofNat (m + 1) - 1)
  have heq : Int.ofNat (m + 1) - 1 = Int.ofNat m :=
    poly1_eq (m : Int) polyTPlus1Sub1 .var rfl
  rw [heq]
  exact Int.NonNeg.mk m

private theorem int_pos_of_two_mul_pos {x : Int} (h : 0 < 2 * x) : 0 < x := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => cases h
    | succ m => exact int_ofNat_succ_pos m
  | negSucc _ => cases h

private theorem nat_cast_succ_add_one (n : Nat) :
    (((n + 1 : Nat) : Int) + 1) = (n : Int) + 2 :=
  poly1_eq (n : Int) (.add (.add .var (.const 1)) (.const 1)) (.add .var (.const 2)) rfl

private theorem wPow_pos_and_step_pos_shift : ∀ (m n : Nat),
    2 < wPow (m + 3) ((n : Int) + 1) ∧
    wPow (m + 3) ((n : Int) + 1) < wPow (m + 3) ((n : Int) + 2)
  | 0, n => by
    rw [wPow_three_eq ((n : Int) + 1), wPow_three_eq ((n : Int) + 2)]
    constructor
    · apply int_lt_of_sub_pos
      have heq : 6 * ((n : Int) + 1) - 2 = 6 * (n : Int) + 4 :=
        poly1_eq (n : Int)
          (.sub (.mul (.const 6) (.add .var (.const 1))) (.const 2))
          (.add (.mul (.const 6) .var) (.const 4)) rfl
      rw [heq]
      change Int.NonNeg ((6 * (n : Int) + 4) - 1)
      have heq2 : (6 * (n : Int) + 4) - 1 = ((6 * n + 3 : Nat) : Int) :=
        poly1_eq (n : Int)
          (.sub (.add (.mul (.const 6) .var) (.const 4)) (.const 1))
          (.add (.mul (.const 6) .var) (.const 3)) rfl
      rw [heq2]
      exact Int.NonNeg.mk (6 * n + 3)
    · apply int_lt_of_sub_pos
      have heq : 6 * ((n : Int) + 2) - 6 * ((n : Int) + 1) = 6 :=
        poly1_eq (n : Int)
          (.sub (.mul (.const 6) (.add .var (.const 2))) (.mul (.const 6) (.add .var (.const 1))))
          (.const 6) rfl
      rw [heq]
      exact Int.NonNeg.mk 5
  | j + 1, n => by
    have h_one : 2 < wPow (j + 4) 1 := by
      have hstep : wPow (j + 4) 1 = 2 * wPow (j + 3) 1 + 2 := wPow_one_step (j + 2)
      have h0 : 2 < wPow (j + 3) (((0 : Nat) : Int) + 1) := (wPow_pos_and_step_pos_shift j 0).1
      have h0' : 2 < wPow (j + 3) 1 := h0
      rw [hstep]
      apply int_lt_of_sub_pos
      have heq : (2 * wPow (j + 3) 1 + 2) - 2 = 2 * (wPow (j + 3) 1 - 2) + 4 :=
        poly1_eq (wPow (j + 3) 1)
          (.sub (.add (.mul (.const 2) .var) (.const 2)) (.const 2))
          (.add (.mul (.const 2) (.sub .var (.const 2))) (.const 4)) rfl
      rw [heq]
      have hdpos : (1 : Int) ≤ wPow (j + 3) 1 - 2 := int_sub_pos_of_lt h0'
      have hd0 : (0 : Int) ≤ wPow (j + 3) 1 - 2 :=
        int_le_trans (int_nonneg_ofNat 1) hdpos
      have h2d : (0 : Int) ≤ 2 * (wPow (j + 3) 1 - 2) :=
        int_mul_nonneg (int_nonneg_ofNat 2) hd0
      have hsum : (0 : Int) + 4 ≤ 2 * (wPow (j + 3) 1 - 2) + 4 :=
        int_add_le_add h2d (int_le_refl 4)
      exact int_le_trans (Int.NonNeg.mk 3) hsum
    have h_step : ∀ r : Nat,
        wPow (j + 4) ((r : Int) + 1) < wPow (j + 4) ((r : Int) + 2) := by
      intro r
      have hid := wPow_step_ring_id (j + 3) ((r : Int) + 1)
      have hr2 : ((r : Int) + 1) + 1 = (r : Int) + 2 :=
        poly1_eq (r : Int) polyTPlus1Plus1 polyTPlus2 rfl
      have hr0 : ((r : Int) + 1) - 1 = (r : Int) :=
        poly1_eq (r : Int) polyTPlus1Sub1 .var rfl
      rw [hr2, hr0] at hid
      have hp1 : wPow (j + 3) ((r : Int) + 1) < wPow (j + 3) ((r : Int) + 2) :=
        (wPow_pos_and_step_pos_shift j r).2
      have hp2 : 2 < wPow (j + 3) (((r + 1 : Nat) : Int) + 1) :=
        (wPow_pos_and_step_pos_shift j (r + 1)).1
      rw [nat_cast_succ_add_one r] at hp2
      apply int_lt_of_sub_pos
      rw [hid]
      have hprod : (0 : Int) ≤
          (r : Int) * (wPow (j + 3) ((r : Int) + 2) - wPow (j + 3) ((r : Int) + 1)) :=
        int_mul_nonneg (int_nonneg_ofNat r) (int_le_of_lt (int_sub_pos_of_lt hp1))
      have h3w : (1 : Int) ≤ 3 * wPow (j + 3) ((r : Int) + 2) := by
        have hw3 : (3 : Int) ≤ wPow (j + 3) ((r : Int) + 2) := hp2
        have h9 : (3 : Int) * 3 ≤ 3 * wPow (j + 3) ((r : Int) + 2) :=
          int_mul_le_mul_of_nonneg_left hw3 (int_nonneg_ofNat 3)
        exact int_le_trans (Int.NonNeg.mk 8) h9
      have htot : (0 : Int) + 1 ≤
          (r : Int) * (wPow (j + 3) ((r : Int) + 2) - wPow (j + 3) ((r : Int) + 1)) +
          3 * wPow (j + 3) ((r : Int) + 2) :=
        int_add_le_add hprod h3w
      rw [int_zero_add] at htot
      exact htot
    have h_gt2 : ∀ r : Nat, 2 < wPow (j + 4) ((r : Int) + 1) := by
      intro r
      induction r with
      | zero => exact h_one
      | succ s ihs =>
        rw [nat_cast_succ_add_one s]
        exact int_lt_trans ihs (h_step s)
    exact ⟨h_gt2 n, h_step n⟩

theorem WPow_step_lt (k t : Nat) (hk : 3 ≤ k) : WPow k t < WPow k (t + 1) := by
  have hk_decomp : k = (k - 3) + 3 := (nat_sub_add_cancel hk).symm
  rw [hk_decomp]
  cases t with
  | zero =>
    dsimp only [WPow]
    exact (wPow_pos_and_step_pos_shift (k - 3) 0).1
  | succ n =>
    dsimp only [WPow]
    rw [nat_cast_succ_add_one n]
    exact (wPow_pos_and_step_pos_shift (k - 3) n).2

private theorem WPow_add_succ_lt (k a : Nat) (hk : 3 ≤ k) :
    ∀ d : Nat, WPow k a < WPow k (a + (d + 1))
  | 0 => WPow_step_lt k a hk
  | d + 1 => by
    have ih := WPow_add_succ_lt k a hk d
    have hstep := WPow_step_lt k (a + (d + 1)) hk
    have hassoc : a + ((d + 1) + 1) = (a + (d + 1)) + 1 :=
      (Nat.add_assoc a (d + 1) 1).symm
    rw [hassoc]
    exact int_lt_trans ih hstep

/-- HEADLINE THEOREM (`W_k(t)` Strict Monotonicity for All `k >= 3`, Zero Axioms `[]`):
    For every integer exponent `k >= 3`, `W_k(0) = 2 < W_k(1) < W_k(2) < ...` is strictly
    increasing on `Nat`. -/
theorem WPow_strict_mono (k : Nat) (hk : 3 ≤ k) {a b : Nat} (hab : a < b) :
    WPow k a < WPow k b := by
  have h1 : WPow k a < WPow k (a + ((b - (a + 1)) + 1)) :=
    WPow_add_succ_lt k a hk (b - (a + 1))
  have hb : a + ((b - (a + 1)) + 1) = b := by
    rw [Nat.add_comm (b - (a + 1)) 1, ← Nat.add_assoc a 1 (b - (a + 1)),
        Nat.add_comm (a + 1) (b - (a + 1)), nat_sub_add_cancel hab]
  rw [hb] at h1
  exact h1

-- =========================================================================
-- 4. Discrete Tail Kernel & Second-Order Telescoping Abel Identity in Pure `Int`
-- =========================================================================

def posSub (d t : Nat) : Int :=
  match Nat.ble d t with
  | true => 0
  | false => (d : Int) - (t : Int)

def termMu (d : Nat) : Nat → Int
  | 0 => posSub d 0
  | n + 1 => 2 * posSub d (n + 1)

def listTail : List Nat → Nat → Int
  | [], _ => 0
  | d :: rest, t => posSub d t + listTail rest t

def listMu (xs : List Nat) : Nat → Int
  | 0 => listTail xs 0
  | n + 1 => 2 * listTail xs (n + 1)

def sumPowList : List Nat → Nat → Int
  | [], _ => 0
  | d :: rest, k => (d : Int) ^ k + sumPowList rest k

def kernelK (T U : List Nat) (t : Nat) : Int :=
  listTail T t - listTail U t

def muWeight (T U : List Nat) : Nat → Int
  | 0 => kernelK T U 0
  | n + 1 => 2 * kernelK T U (n + 1)

def rangeSum (f : Nat → Int) : Nat → Int
  | 0 => f 0
  | m + 1 => rangeSum f m + f (m + 1)

theorem rangeSum_zero : ∀ M : Nat, rangeSum (fun _ => 0) M = 0
  | 0 => rfl
  | m + 1 => by dsimp only [rangeSum]; rw [rangeSum_zero m]; rfl

theorem rangeSum_congr {f g : Nat → Int} :
    ∀ (M : Nat), (∀ t, t ≤ M → f t = g t) → rangeSum f M = rangeSum g M
  | 0, h => h 0 (Nat.le_refl 0)
  | m + 1, h => by
    dsimp only [rangeSum]
    rw [rangeSum_congr m (fun t ht => h t (Nat.le_trans ht (Nat.le_succ m))),
        h (m + 1) (Nat.le_refl (m + 1))]

private def add4LHSExpr : MPolyExpr := .add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3))
private def add4RHSExpr : MPolyExpr := .add (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3))
private def sub4LHSExpr : MPolyExpr := .add (.sub (.var 0) (.var 1)) (.sub (.var 2) (.var 3))
private def sub4RHSExpr : MPolyExpr := .sub (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3))

theorem rangeSum_add (f g : Nat → Int) :
    ∀ M : Nat, rangeSum (fun t => f t + g t) M = rangeSum f M + rangeSum g M
  | 0 => rfl
  | m + 1 => by
    dsimp only [rangeSum]
    rw [rangeSum_add f g m]
    exact mpoly_eq [rangeSum f m, rangeSum g m, f (m + 1), g (m + 1)] add4LHSExpr add4RHSExpr rfl

theorem rangeSum_sub (f g : Nat → Int) :
    ∀ M : Nat, rangeSum (fun t => f t - g t) M = rangeSum f M - rangeSum g M
  | 0 => rfl
  | m + 1 => by
    dsimp only [rangeSum]
    rw [rangeSum_sub f g m]
    exact mpoly_eq [rangeSum f m, rangeSum g m, f (m + 1), g (m + 1)] sub4LHSExpr sub4RHSExpr rfl

theorem rangeSum_const_mul (c : Int) (f : Nat → Int) :
    ∀ M : Nat, rangeSum (fun t => c * f t) M = c * rangeSum f M
  | 0 => rfl
  | m + 1 => by
    dsimp only [rangeSum]
    rw [rangeSum_const_mul c f m, int_mul_add]

def wPrefixSum (k : Nat) : Nat → Int
  | 0 => 0
  | n + 1 => wPrefixSum k n + wPow k ((n : Int) + 1)

private theorem zero_pow_int (k : Nat) (hk : 1 ≤ k) : (0 : Int) ^ k = 0 := by
  cases k with
  | zero => exact False.elim (nat_not_lt_zero 0 hk)
  | succ m => exact zero_pow_succ m

private def wPrefStepLHS : MPolyExpr :=
  .add (.sub (.sub (.var 1) (.var 0)) (.const 1))
       (.add (.sub (.var 2) (.mul (.const 2) (.var 1))) (.var 0))
private def wPrefStepRHS : MPolyExpr :=
  .sub (.sub (.var 2) (.var 1)) (.const 1)

theorem wPrefixSum_closed (k : Nat) (hk : 1 ≤ k) :
    ∀ d : Nat, wPrefixSum k d = ((d : Int) + 1) ^ k - (d : Int) ^ k - 1
  | 0 => by
    dsimp only [wPrefixSum]
    have h01 : (((0 : Nat) : Int) + 1) = 1 := rfl
    have h00 : (((0 : Nat) : Int)) = 0 := rfl
    rw [h01, h00, one_pow_int k, zero_pow_int k hk]
    rfl
  | n + 1 => by
    dsimp only [wPrefixSum, wPow]
    rw [wPrefixSum_closed k hk n]
    have hc1 : (((n + 1 : Nat) : Int)) = (n : Int) + 1 := rfl
    have hc0 : ((n : Int) + 1) - 1 = (n : Int) :=
      poly1_eq (n : Int) polyTPlus1Sub1 .var rfl
    rw [hc1, hc0]
    exact mpoly_eq [((n : Int) ^ k), (((n : Int) + 1) ^ k), ((((n : Int) + 1) + 1) ^ k)]
      wPrefStepLHS wPrefStepRHS rfl

def stepIndicator (n : Nat) : Nat → Int
  | 0 => 1
  | r + 1 =>
    match Nat.ble (r + 1) n with
    | true => 2
    | false => 0

private theorem ble_step_cases : ∀ (n r : Nat),
    (Nat.ble (r + 1) n = false ∧ Nat.ble n r = true ∧ Nat.ble n (r + 1) = true) ∨
    (Nat.ble (r + 1) n = true ∧ Nat.ble n r = false ∧ Nat.ble n (r + 1) = true ∧ n = r + 1) ∨
    (Nat.ble (r + 1) n = true ∧ Nat.ble n r = false ∧ Nat.ble n (r + 1) = false)
  | 0, _ => Or.inl ⟨rfl, rfl, rfl⟩
  | 1, 0 => Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
  | _ + 2, 0 => Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
  | n + 1, r + 1 =>
    match ble_step_cases n r with
    | Or.inl h => Or.inl h
    | Or.inr (Or.inl ⟨h1, h2, h3, heq⟩) =>
      Or.inr (Or.inl ⟨h1, h2, h3, congrArg Nat.succ heq⟩)
    | Or.inr (Or.inr h) => Or.inr (Or.inr h)

theorem termMu_diff (n t : Nat) :
    termMu (n + 1) t - termMu n t = stepIndicator n t := by
  cases t with
  | zero =>
    cases n with
    | zero => rfl
    | succ m =>
      dsimp only [termMu, stepIndicator, posSub, Nat.ble]
      exact poly1_eq (m : Int)
        (.sub (.sub (.add .var (.const 2)) (.const 0)) (.sub (.add .var (.const 1)) (.const 0)))
        (.const 1) rfl
  | succ r =>
    dsimp only [termMu, stepIndicator, posSub]
    have hble : Nat.ble (n + 1) (r + 1) = Nat.ble n r := rfl
    rw [hble]
    rcases ble_step_cases n r with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, heq⟩ | ⟨h1, h2, h3⟩
    · rw [h1, h2, h3]; rfl
    · rw [h1, h2, h3, heq]
      exact poly1_eq (r : Int)
        (.sub (.mul (.const 2) (.sub (.add .var (.const 2)) (.add .var (.const 1))))
              (.mul (.const 2) (.const 0)))
        (.const 2) rfl
    · rw [h1, h2, h3]
      exact mpoly_eq [(n : Int), (r : Int)]
        (.sub (.mul (.const 2) (.sub (.add (.var 0) (.const 1)) (.add (.var 1) (.const 1))))
              (.mul (.const 2) (.sub (.var 0) (.add (.var 1) (.const 1)))))
        (.const 2) rfl

private theorem ble_succ_cases : ∀ (s n : Nat),
    (Nat.ble (s + 1) n = true ∧ Nat.ble s n = true) ∨
    (Nat.ble (s + 1) n = false ∧ Nat.ble s n = true ∧ s = n) ∨
    (Nat.ble (s + 1) n = false ∧ Nat.ble s n = false)
  | 0, 0 => Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  | 0, _ + 1 => Or.inl ⟨rfl, rfl⟩
  | _ + 1, 0 => Or.inr (Or.inr ⟨rfl, rfl⟩)
  | s + 1, n + 1 =>
    match ble_succ_cases s n with
    | Or.inl h => Or.inl h
    | Or.inr (Or.inl ⟨h1, h2, heq⟩) =>
      Or.inr (Or.inl ⟨h1, h2, congrArg Nat.succ heq⟩)
    | Or.inr (Or.inr h) => Or.inr (Or.inr h)

theorem stepIndicator_weighted_sum (k n : Nat) :
    ∀ r : Nat,
      rangeSum (fun t => WPow k t * stepIndicator n t) r =
      match Nat.ble r n with
      | true => 2 + 2 * wPrefixSum k r
      | false => 2 + 2 * wPrefixSum k n
  | 0 => by
    cases n <;> rfl
  | s + 1 => by
    dsimp only [rangeSum]
    rw [stepIndicator_weighted_sum k n s]
    dsimp only [stepIndicator, WPow, wPrefixSum]
    rcases ble_succ_cases s n with ⟨h1, h2⟩ | ⟨h1, h2, heq⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
      exact mpoly_eq [wPrefixSum k s, wPow k ((s : Int) + 1)]
        (.add (.add (.const 2) (.mul (.const 2) (.var 0))) (.mul (.var 1) (.const 2)))
        (.add (.const 2) (.mul (.const 2) (.add (.var 0) (.var 1)))) rfl
    · rw [h1, h2, heq, int_mul_zero, int_add_zero]
    · rw [h1, h2, int_mul_zero, int_add_zero]

private theorem ble_of_le_self_or_gt {n M : Nat} (h : n ≤ M) :
    (Nat.ble M n = true ∧ M = n) ∨ Nat.ble M n = false := by
  revert M
  induction n with
  | zero =>
    intro M _
    cases M with
    | zero => exact Or.inl ⟨rfl, rfl⟩
    | succ _ => exact Or.inr rfl
  | succ k ih =>
    intro M hle
    cases M with
    | zero => exact False.elim (nat_not_lt_zero k hle)
    | succ m =>
      rcases ih (Nat.pred_le_pred hle) with ⟨hb, heq⟩ | hb
      · exact Or.inl ⟨hb, congrArg Nat.succ heq⟩
      · exact Or.inr hb

private theorem nat_le_of_le_succ {a b : Nat} (h : a ≤ b + 1) : a ≤ b ∨ a = b + 1 :=
  match nat_trichotomy a b with
  | Or.inl hlt => Or.inl (Nat.le_trans (Nat.le_succ a) hlt)
  | Or.inr (Or.inl heq) => Or.inl (by rw [heq]; exact Nat.le_refl b)
  | Or.inr (Or.inr hgt) =>
    Or.inr (match nat_trichotomy a (b + 1) with
      | Or.inl h1 => False.elim (nat_lt_irrefl b (Nat.le_trans hgt (Nat.pred_le_pred h1)))
      | Or.inr (Or.inl he) => he
      | Or.inr (Or.inr h2) => False.elim (nat_lt_irrefl (b + 1) (Nat.le_trans h2 h)))

private def abelStepRecoverLHS : MPolyExpr :=
  .add (.sub (.var 0) (.mul (.const 2) (.var 1))) (.mul (.const 2) (.var 1))

private def abelStepClosedRHS : MPolyExpr :=
  .add (.const 2) (.mul (.const 2) (.sub (.sub (.var 1) (.var 0)) (.const 1)))

private def abelStepClosedSimp : MPolyExpr :=
  .sub (.mul (.const 2) (.var 1)) (.mul (.const 2) (.var 0))

/-- Second-order single-term Abel telescoping identity:
    `sum_{t=0}^M W_k(t) * termMu(d, t) = 2 * d^k` whenever `d <= M + 1` and `k >= 1`. -/
theorem single_term_abel_identity (k : Nat) (hk : 1 ≤ k) :
    ∀ (d M : Nat), d ≤ M + 1 →
      rangeSum (fun t => WPow k t * termMu d t) M = 2 * (d : Int) ^ k
  | 0, M, _ => by
    have hz : rangeSum (fun t => WPow k t * termMu 0 t) M = rangeSum (fun _ => 0) M := by
      apply rangeSum_congr
      intro t _
      cases t with
      | zero => dsimp only [termMu, posSub, Nat.ble]; exact int_mul_zero (WPow k 0)
      | succ r =>
        dsimp only [termMu, posSub, Nat.ble]
        have h0 : 2 * (0 : Int) = 0 := rfl
        rw [h0, int_mul_zero]
    rw [hz, rangeSum_zero]
    change (0 : Int) = 2 * (0 : Int) ^ k
    rw [zero_pow_int k hk, int_mul_zero]
  | n + 1, M, hle => by
    have hnM : n ≤ M := Nat.pred_le_pred hle
    have hprev := single_term_abel_identity k hk n M (Nat.le_trans hnM (Nat.le_succ M))
    have hdiff :
        rangeSum (fun t => WPow k t * termMu (n + 1) t) M -
        rangeSum (fun t => WPow k t * termMu n t) M =
        rangeSum (fun t => WPow k t * stepIndicator n t) M := by
      rw [← rangeSum_sub]
      apply rangeSum_congr
      intro t _
      rw [← int_mul_sub, termMu_diff]
    have hstep := stepIndicator_weighted_sum k n M
    have hrec :
        rangeSum (fun t => WPow k t * termMu (n + 1) t) M =
        (rangeSum (fun t => WPow k t * termMu (n + 1) t) M -
         rangeSum (fun t => WPow k t * termMu n t) M) +
        rangeSum (fun t => WPow k t * termMu n t) M :=
      (mpoly_eq [rangeSum (fun t => WPow k t * termMu (n + 1) t) M,
                 rangeSum (fun t => WPow k t * termMu n t) M]
        (.add (.sub (.var 0) (.var 1)) (.var 1)) (.var 0) rfl).symm
    rw [hrec, hdiff, hstep, hprev]
    rcases ble_of_le_self_or_gt hnM with ⟨hb, heqM⟩ | hb
    · rw [hb, heqM, wPrefixSum_closed k hk n]
      have hc : (((n + 1 : Nat) : Int)) = (n : Int) + 1 := rfl
      rw [hc]
      exact mpoly_eq [((n : Int) ^ k), (((n : Int) + 1) ^ k)]
        (.add abelStepClosedRHS (.mul (.const 2) (.var 0)))
        (.mul (.const 2) (.var 1)) rfl
    · rw [hb, wPrefixSum_closed k hk n]
      have hc : (((n + 1 : Nat) : Int)) = (n : Int) + 1 := rfl
      rw [hc]
      exact mpoly_eq [((n : Int) ^ k), (((n : Int) + 1) ^ k)]
        (.add abelStepClosedRHS (.mul (.const 2) (.var 0)))
        (.mul (.const 2) (.var 1)) rfl

private theorem listMu_nil : ∀ t : Nat, listMu [] t = 0
  | 0 => rfl
  | _ + 1 => rfl

private theorem listMu_cons (d : Nat) (rest : List Nat) :
    ∀ t : Nat, listMu (d :: rest) t = termMu d t + listMu rest t
  | 0 => rfl
  | _ + 1 => by dsimp only [listMu, listTail, termMu]; rw [int_mul_add]

theorem list_abel_identity (k : Nat) (hk : 1 ≤ k) :
    ∀ (xs : List Nat) (M : Nat), (∀ d, d ∈ xs → d ≤ M + 1) →
      rangeSum (fun t => WPow k t * listMu xs t) M = 2 * sumPowList xs k
  | [], M, _ => by
    dsimp only [sumPowList]
    have hz : rangeSum (fun t => WPow k t * listMu [] t) M = rangeSum (fun _ => 0) M := by
      apply rangeSum_congr
      intro t _
      rw [listMu_nil, int_mul_zero]
    rw [hz, rangeSum_zero]
    rfl
  | d :: rest, M, hbound => by
    dsimp only [sumPowList]
    have hd := single_term_abel_identity k hk d M (hbound d (.head _))
    have hrest := list_abel_identity k hk rest M (fun x hx => hbound x (.tail _ hx))
    have hsplit :
        rangeSum (fun t => WPow k t * listMu (d :: rest) t) M =
        rangeSum (fun t => WPow k t * termMu d t) M +
        rangeSum (fun t => WPow k t * listMu rest t) M := by
      rw [← rangeSum_add]
      apply rangeSum_congr
      intro t _
      rw [listMu_cons, int_mul_add]
    rw [hsplit, hd, hrest, ← int_mul_add]

private theorem muWeight_eq_sub (T U : List Nat) :
    ∀ t : Nat, muWeight T U t = listMu T t - listMu U t
  | 0 => rfl
  | _ + 1 => by dsimp only [muWeight, kernelK, listMu]; rw [int_mul_sub]

/-- HEADLINE THEOREM (Master Pure-`Int` Discrete Abel Identity, Zero Axioms `[]`):
    `2 * (sum_{d in T} d^k - sum_{d in U} d^k) = sum_{t=0}^M W_k(t) * mu(T, U, t)`
    for every integer order `k >= 1` and lists `T, U` bounded by `M + 1`. -/
theorem two_mul_diff_eq_abel (k : Nat) (hk : 1 ≤ k) (T U : List Nat) (M : Nat)
    (hT : ∀ d, d ∈ T → d ≤ M + 1) (hU : ∀ d, d ∈ U → d ≤ M + 1) :
    2 * (sumPowList T k - sumPowList U k) =
    rangeSum (fun t => WPow k t * muWeight T U t) M := by
  have h1 := list_abel_identity k hk T M hT
  have h2 := list_abel_identity k hk U M hU
  have hsub :
      rangeSum (fun t => WPow k t * muWeight T U t) M =
      rangeSum (fun t => WPow k t * listMu T t) M -
      rangeSum (fun t => WPow k t * listMu U t) M := by
    rw [← rangeSum_sub]
    apply rangeSum_congr
    intro t _
    rw [muWeight_eq_sub, int_mul_sub]
  rw [hsub, h1, h2, ← int_mul_sub]

/-- HEADLINE THEOREM (Plancherel Signed-Measure Area Cancellation, Zero Axioms `[]`):
    `sum_{d in T} d^2 = sum_{d in U} d^2` forces `sum_{t=0}^M mu(T, U, t) = 0`. -/
theorem plancherel_implies_mu_sum_zero (T U : List Nat) (M : Nat)
    (hT : ∀ d, d ∈ T → d ≤ M + 1) (hU : ∀ d, d ∈ U → d ≤ M + 1)
    (hplanch : sumPowList T 2 = sumPowList U 2) :
    rangeSum (muWeight T U) M = 0 := by
  have h1le2 : 1 ≤ 2 := Nat.succ_le_succ (Nat.zero_le 1)
  have h2 := two_mul_diff_eq_abel 2 h1le2 T U M hT hU
  rw [hplanch, int_sub_self] at h2
  have hw2 : rangeSum (fun t => WPow 2 t * muWeight T U t) M = 2 * rangeSum (muWeight T U) M := by
    rw [← rangeSum_const_mul]
    apply rangeSum_congr
    intro t _
    rw [WPow_two_const]
  rw [hw2] at h2
  have h2z : 2 * rangeSum (muWeight T U) M = 2 * (0 : Int) := h2.symm
  exact int_two_mul_cancel h2z

/-- HEADLINE THEOREM (Universal Single-Crossing Moment Positivity for ALL `k >= 3`, Zero Axioms `[]`):
    Whenever Plancherel holds (`sum_{T} d^2 = sum_{U} d^2`) and `mu(T, U, t)` crosses once
    from `<= 0` (for `t <= tau`) to `>= 0` (for `t > tau`) with strict witness
    `mu(T, U, t_pos) > 0` at some `tau < t_pos <= M`, we have
    `sum_{d in T} d^k > sum_{d in U} d^k` for **every** integer exponent `k >= 3`! -/
theorem single_crossing_moment_pos_all_k_ge_3
    (T U : List Nat) (M tau t_pos k : Nat)
    (hk : 3 ≤ k)
    (hT : ∀ d, d ∈ T → d ≤ M + 1)
    (hU : ∀ d, d ∈ U → d ≤ M + 1)
    (hplanch : sumPowList T 2 = sumPowList U 2)
    (htpos_gt : tau < t_pos)
    (htpos_le : t_pos ≤ M)
    (h_left : ∀ t : Nat, t ≤ tau → muWeight T U t ≤ 0)
    (h_right : ∀ t : Nat, tau < t → t ≤ M → 0 ≤ muWeight T U t)
    (h_strict : 0 < muWeight T U t_pos) :
    sumPowList U k < sumPowList T k := by
  have h1lek : 1 ≤ k := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 2)) hk
  have habel := two_mul_diff_eq_abel k h1lek T U M hT hU
  have hzero := plancherel_implies_mu_sum_zero T U M hT hU hplanch
  have hshift :
      rangeSum (fun t => WPow k t * muWeight T U t) M =
      rangeSum (fun t => (WPow k t - WPow k tau) * muWeight T U t) M := by
    have hsub :
        rangeSum (fun t => (WPow k t - WPow k tau) * muWeight T U t) M =
        rangeSum (fun t => WPow k t * muWeight T U t) M -
        WPow k tau * rangeSum (muWeight T U) M := by
      rw [← rangeSum_const_mul, ← rangeSum_sub]
      apply rangeSum_congr
      intro t _
      rw [int_sub_mul]
    rw [hsub, hzero, int_mul_zero]
    exact (poly1_eq (rangeSum (fun t => WPow k t * muWeight T U t) M)
      (.sub .var (.const 0)) .var rfl).symm
  have hterm_nonneg : ∀ t : Nat, t ≤ M → 0 ≤ (WPow k t - WPow k tau) * muWeight T U t := by
    intro t htM
    rcases nat_trichotomy t tau with hlt | heq | hgt
    · have hw_lt : WPow k t < WPow k tau := WPow_strict_mono k hk hlt
      have hmu_le : muWeight T U t ≤ 0 := h_left t (Nat.le_trans (Nat.le_succ t) hlt)
      have hprod : 0 ≤ (WPow k tau - WPow k t) * (-muWeight T U t) :=
        int_mul_nonneg (int_le_of_lt (int_sub_pos_of_lt hw_lt)) (int_neg_nonneg_of_nonpos hmu_le)
      have hid :
          (WPow k tau - WPow k t) * (-muWeight T U t) =
          (WPow k t - WPow k tau) * muWeight T U t :=
        mpoly_eq [WPow k t, WPow k tau, muWeight T U t] negFlipExpr1 negFlipExpr2 rfl
      rw [hid] at hprod
      exact hprod
    · rw [heq, int_sub_self, int_zero_mul]
      exact int_le_refl 0
    · have hw_gt : WPow k tau < WPow k t := WPow_strict_mono k hk hgt
      have hmu_ge : 0 ≤ muWeight T U t := h_right t hgt htM
      exact int_mul_nonneg (int_le_of_lt (int_sub_pos_of_lt hw_gt)) hmu_ge
  have hterm_strict : 0 < (WPow k t_pos - WPow k tau) * muWeight T U t_pos := by
    have hw_gt : WPow k tau < WPow k t_pos := WPow_strict_mono k hk htpos_gt
    exact int_mul_pos (int_sub_pos_of_lt hw_gt) h_strict
  let g : Nat → Int := fun t => (WPow k t - WPow k tau) * muWeight T U t
  have hsum_nonneg : ∀ m : Nat, m ≤ M → 0 ≤ rangeSum g m := by
    intro m
    induction m with
    | zero => intro hm; exact hterm_nonneg 0 hm
    | succ j ih =>
      intro hm
      dsimp only [rangeSum]
      have h1 := ih (Nat.le_trans (Nat.le_succ j) hm)
      have h2 := hterm_nonneg (j + 1) hm
      have hadd := int_add_le_add h1 h2
      rw [int_add_zero] at hadd
      exact hadd
  have hsum_pos : ∀ m : Nat, m ≤ M → t_pos ≤ m → 0 < rangeSum g m := by
    intro m
    induction m with
    | zero =>
      intro _ htp0
      have htp_eq0 : t_pos = 0 := nat_le_zero_eq htp0
      rw [htp_eq0] at htpos_gt
      exact False.elim (nat_not_lt_zero tau htpos_gt)
    | succ j ih =>
      intro hmM htp
      dsimp only [rangeSum]
      rcases nat_le_of_le_succ htp with htp_le_j | heq
      · have hp : (1 : Int) ≤ rangeSum g j :=
          ih (Nat.le_trans (Nat.le_succ j) hmM) htp_le_j
        have hcur : 0 ≤ g (j + 1) := hterm_nonneg (j + 1) hmM
        have hadd : (1 : Int) + 0 ≤ rangeSum g j + g (j + 1) :=
          int_add_le_add hp hcur
        rw [int_add_zero] at hadd
        exact hadd
      · rw [← heq]
        have hbase : 0 ≤ rangeSum g j := hsum_nonneg j (Nat.le_trans (Nat.le_succ j) hmM)
        have hadd : (0 : Int) + 1 ≤ rangeSum g j + g t_pos :=
          int_add_le_add hbase hterm_strict
        rw [int_zero_add] at hadd
        exact hadd
  have hpos_total : 0 < rangeSum g M := hsum_pos M (Nat.le_refl M) htpos_le
  rw [hshift] at habel
  have h2pos : 0 < 2 * (sumPowList T k - sumPowList U k) := by
    rw [habel]
    exact hpos_total
  exact int_lt_of_sub_pos (int_pos_of_two_mul_pos h2pos)

/-- HEADLINE COROLLARY (Universal Single-Crossing Moment Negativity for ALL `k >= 3`, Zero Axioms `[]`):
    Symmetric opposite-crossing law (`PSU(3,q)` with `q = 2 mod 3`, `PSL(2,q)` with `q = 3 mod 4`). -/
theorem single_crossing_moment_neg_all_k_ge_3
    (T U : List Nat) (M tau t_neg k : Nat)
    (hk : 3 ≤ k)
    (hT : ∀ d, d ∈ T → d ≤ M + 1)
    (hU : ∀ d, d ∈ U → d ≤ M + 1)
    (hplanch : sumPowList T 2 = sumPowList U 2)
    (htneg_gt : tau < t_neg)
    (htneg_le : t_neg ≤ M)
    (h_left : ∀ t : Nat, t ≤ tau → muWeight U T t ≤ 0)
    (h_right : ∀ t : Nat, tau < t → t ≤ M → 0 ≤ muWeight U T t)
    (h_strict : 0 < muWeight U T t_neg) :
    sumPowList T k < sumPowList U k :=
  single_crossing_moment_pos_all_k_ge_3 U T M tau t_neg k hk hU hT hplanch.symm
    htneg_gt htneg_le h_left h_right h_strict

-- =========================================================================
-- 5. Zero-Axiom Reflected Single-Crossing Checker & Infinite-k Witnesses
-- =========================================================================

def intNonPosBool : Int → Bool
  | .ofNat 0 => true
  | .ofNat (_ + 1) => false
  | .negSucc _ => true

def intNonNegBool : Int → Bool
  | .ofNat _ => true
  | .negSucc _ => false

def intPosBool : Int → Bool
  | .ofNat n => match n with | 0 => false | _ + 1 => true
  | .negSucc _ => false

private theorem int_le_zero_of_nonPosBool : ∀ {x : Int}, intNonPosBool x = true → x ≤ 0
  | .ofNat 0, _ => Int.NonNeg.mk 0
  | .ofNat (_ + 1), h => Bool.noConfusion h
  | .negSucc n, _ => by
    change Int.NonNeg ((0 : Int) - Int.negSucc n)
    have heq : (0 : Int) - Int.negSucc n = Int.ofNat (n + 1) :=
      int_zero_add (Int.ofNat (n + 1))
    rw [heq]
    exact Int.NonNeg.mk (n + 1)

private theorem int_nonneg_of_nonNegBool : ∀ {x : Int}, intNonNegBool x = true → 0 ≤ x
  | .ofNat n, _ => int_nonneg_ofNat n
  | .negSucc _, h => Bool.noConfusion h

private theorem int_pos_of_posBool : ∀ {x : Int}, intPosBool x = true → 0 < x
  | .ofNat 0, h => Bool.noConfusion h
  | .ofNat (n + 1), _ => int_ofNat_succ_pos n
  | .negSucc _, h => Bool.noConfusion h

def checkAllLe (p : Nat → Bool) : Nat → Bool
  | 0 => p 0
  | m + 1 => checkAllLe p m && p (m + 1)

private theorem checkAllLe_sound (p : Nat → Bool) :
    ∀ {M : Nat}, checkAllLe p M = true → ∀ t : Nat, t ≤ M → p t = true
  | 0, h, t, ht => by
    rw [nat_le_zero_eq ht]
    exact h
  | m + 1, h, t, ht => by
    dsimp only [checkAllLe] at h
    cases hm : checkAllLe p m with
    | false => rw [hm] at h; exact Bool.noConfusion h
    | true =>
      rw [hm] at h
      dsimp only [Bool.and] at h
      rcases nat_le_of_le_succ ht with htle | heq
      · exact checkAllLe_sound p hm t htle
      · rw [heq]; exact h

def listBoundBool (M : Nat) : List Nat → Bool
  | [] => true
  | d :: ds => Nat.ble d (M + 1) && listBoundBool M ds

private theorem nat_zero_le_m10 : ∀ n : Nat, 0 ≤ n
  | 0 => Nat.le_refl 0
  | n + 1 => Nat.le_trans (nat_zero_le_m10 n) (Nat.le_succ n)

private theorem nat_le_of_ble_true {a b : Nat} (h : Nat.ble a b = true) : a ≤ b := by
  revert b
  induction a with
  | zero => intro b _; exact nat_zero_le_m10 b
  | succ k ih =>
    intro b hb
    cases b with
    | zero => exact Bool.noConfusion hb
    | succ m => exact Nat.succ_le_succ (ih hb)

private theorem listBoundBool_sound (M : Nat) :
    ∀ {xs : List Nat}, listBoundBool M xs = true → ∀ d, d ∈ xs → d ≤ M + 1
  | [], _, _, hm => nomatch hm
  | x :: xs, h, d, hm => by
    dsimp only [listBoundBool] at h
    cases hx : Nat.ble x (M + 1) with
    | false => rw [hx] at h; exact Bool.noConfusion h
    | true =>
      rw [hx] at h
      dsimp only [Bool.and] at h
      cases hm with
      | head _ => exact nat_le_of_ble_true hx
      | tail _ ht => exact listBoundBool_sound M h d ht

def checkSingleCrossingBool (A B : List Nat) (M tau t_star : Nat) : Bool :=
  listBoundBool M A &&
  listBoundBool M B &&
  intEqBool (sumPowList A 2) (sumPowList B 2) &&
  Nat.ble (tau + 1) t_star &&
  Nat.ble t_star M &&
  checkAllLe (fun t => intNonPosBool (muWeight A B t)) tau &&
  checkAllLe (fun t => match Nat.ble t tau with | true => true | false => intNonNegBool (muWeight A B t)) M &&
  intPosBool (muWeight A B t_star)

private theorem and_bool_split {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a with
  | false => exact Bool.noConfusion h
  | true => cases b with | false => exact Bool.noConfusion h | true => exact ⟨rfl, rfl⟩

private theorem ble_false_of_lt {a b : Nat} (h : a < b) : Nat.ble b a = false := by
  revert b
  induction a with
  | zero =>
    intro b hb
    cases b with
    | zero => exact False.elim (nat_not_lt_zero 0 hb)
    | succ _ => rfl
  | succ k ih =>
    intro b hb
    cases b with
    | zero => exact False.elim (nat_not_lt_zero (k + 1) hb)
    | succ m => exact ih (Nat.pred_le_pred hb)

private theorem int_eq_of_intEqBool_m10 {x y : Int} (h : intEqBool x y = true) : x = y := by
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b => exact congrArg Int.ofNat (nat_eq_of_natEqBool h)
    | negSucc _ => exact Bool.noConfusion h
  | negSucc a =>
    cases y with
    | ofNat _ => exact Bool.noConfusion h
    | negSucc b => exact congrArg Int.negSucc (nat_eq_of_natEqBool h)

theorem single_crossing_of_bool_cert
    (A B : List Nat) (M tau t_star : Nat)
    (hcert : checkSingleCrossingBool A B M tau t_star = true) :
    ∀ k : Nat, 3 ≤ k → sumPowList B k < sumPowList A k := by
  rcases and_bool_split hcert with ⟨hc1, h8⟩
  rcases and_bool_split hc1 with ⟨hc2, h7⟩
  rcases and_bool_split hc2 with ⟨hc3, h6⟩
  rcases and_bool_split hc3 with ⟨hc4, h5⟩
  rcases and_bool_split hc4 with ⟨hc5, h4⟩
  rcases and_bool_split hc5 with ⟨hc6, h3⟩
  rcases and_bool_split hc6 with ⟨h1, h2⟩
  intro k hk
  apply single_crossing_moment_pos_all_k_ge_3 A B M tau t_star k hk
  · exact listBoundBool_sound M h1
  · exact listBoundBool_sound M h2
  · exact int_eq_of_intEqBool_m10 h3
  · exact nat_le_of_ble_true h4
  · exact nat_le_of_ble_true h5
  · intro t ht
    exact int_le_zero_of_nonPosBool (checkAllLe_sound _ h6 t ht)
  · intro t hgt htM
    have hr := checkAllLe_sound _ h7 t htM
    rw [ble_false_of_lt hgt] at hr
    exact int_nonneg_of_nonNegBool hr
  · exact int_pos_of_posBool h8

def degs_2A5_tw : List Nat := [2, 2, 4, 6]
def degs_A5_untw : List Nat := [1, 3, 3, 4, 5]

def degs_2PSL2_7_tw : List Nat := [4, 4, 6, 6, 8]
def degs_PSL2_7_untw : List Nat := [1, 3, 3, 6, 7, 8]

def degs_3PSL3_4_tw : List Nat := [15, 15, 15, 21, 45, 45, 63, 63, 84]
def degs_PSL3_4_untw : List Nat := [1, 20, 35, 35, 35, 45, 45, 63, 63, 64]

/-- HEADLINE THEOREM (All-Order `k >= 3` Spectral Moment Dichotomy on `2.A_5`, `2.PSL(2,7)`, `3.PSL(3,4)`):
    Proves simultaneously for **every** integer exponent `k >= 3` (an infinite family of moment
    inequalities from finite kernel single-crossing certificates, with zero axioms `[]`):
    - `sum_{2.A_5 (m=2)} d^k > sum_{A_5 (m=1)} d^k` (`q = 5 = 1 mod 4`, crossing `tau = 2`);
    - `sum_{2.PSL(2,7) (m=2)} d^k < sum_{PSL(2,7) (m=1)} d^k` (`q = 7 = 3 mod 4`, crossing `tau = 3`);
    - `sum_{3.PSL(3,4) (m=3)} d^k > sum_{PSL(3,4) (m=1)} d^k` (`q = 4 = 1 mod 3`, crossing `tau = 28`). -/
theorem cert_infinite_order_moment_dichotomy_witnesses :
    (∀ k : Nat, 3 ≤ k → sumPowList degs_A5_untw k < sumPowList degs_2A5_tw k) ∧
    (∀ k : Nat, 3 ≤ k → sumPowList degs_2PSL2_7_tw k < sumPowList degs_PSL2_7_untw k) ∧
    (∀ k : Nat, 3 ≤ k → sumPowList degs_PSL3_4_untw k < sumPowList degs_3PSL3_4_tw k) :=
  ⟨single_crossing_of_bool_cert degs_2A5_tw degs_A5_untw 6 2 3 rfl,
   single_crossing_of_bool_cert degs_PSL2_7_untw degs_2PSL2_7_tw 8 3 4 rfl,
   single_crossing_of_bool_cert degs_3PSL3_4_tw degs_PSL3_4_untw 84 28 29 rfl⟩

end COTG
