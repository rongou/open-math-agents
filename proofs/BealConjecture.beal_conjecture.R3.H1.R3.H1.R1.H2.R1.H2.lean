import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R3_H1_R1_H2_R1
import Mathlib

-- Proof BealConjecture.beal_conjecture.R3.H1.R3.H1.R1.H2.R1.H2
-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

/-!
Complete Clean-Room Unconditional Proof of
`BealConjecture.beal_conjecture.R3.H1.R3.H1.R1.H2.R1.H2`:
Every unit `u` in `ℤ[2^{1/5}]` (witnessed by `u * v = 1`) lies in one of the 8 square cosets
`{±1, ±e₁, ±e₂, ±e₁ e₂} · (ℤ[2^{1/5}]^×)^2`, where `e₁ = 1 + 2α - α^3 - α^4`, `e₂ = -1 + α`,
and `e₁ e₂ = -3 - α + 2α^2 + α^3`.

Proof Architecture (Zero `Complex`, Zero `Real.rpow`, Zero `Real.sqrt`, Zero `log`/`exp` Approximations):
1. Pure-`ℤ` ring arithmetic on 5-tuples `Z5 := ℤ × ℤ × ℤ × ℤ × ℤ` (`α^5 = 2`), integer powers
   `z5ZPow`, unimodular LLL-reduced unit basis `u₁ = e₁⁻¹ e₂² = (-1, 0, 1, -1, 1)` and
   `u₂ = e₂⁻¹ = (1, 1, 1, 1, 1)`, and exact 26-monomial norm `z5Norm`.
2. Existence of `α, r : ℝ` with `α^5 = 2`, `r^2 = 5`, `287/250 < α < 1149/1000`, and
   `559/250 < r < 2237/1000` via `intermediate_value_Icc`.
3. Pure-`ℝ` Brahmagupta-Fibonacci embeddings `S₀, T₁, T₂` with exact multiplicative laws,
   quadratic integer splitting `2 * T(x, s) = S₀(cVec x) + s * S₀(dVec x)`, diagonal Parseval
   identity `S₀(x)^2 + 2 * T₁(x) + 2 * T₂(x) = 5 * (x₀^2 + α^2 x₁^2 + α^4 x₂^2 + 2α x₃^2 + 2α^3 x₄^2)`,
   and exact norm product `S₀(x) * T₁(x) * T₂(x) = z5Norm x`.
4. Pure-`nlinarith` rational enclosures for `u₁, u₂`, sign-only regulator positivity `det > 0`,
   integer lattice shift `(k₁, k₂)` into `[-1/2, 1/2]^2`, and 4-corner bilinear `convexOn_exp`
   bound giving `S₀(u')^2 + 2 * T₁(u') + 2 * T₂(u') < 20`.
5. Parseval forces `x₀^2 + x₁^2 + x₂^2 + x₃^2 + x₄^2 ≤ 3`; exhaustive `by decide` over `(Fin 3)^5`
   classifies all `z5Norm = 1` solutions to 4 explicit words in `⟨e₁, e₂⟩`, immediately yielding
   all 8 square cosets of `H2`.
-/

section CertJHelpers

private abbrev Z5 := ℤ × ℤ × ℤ × ℤ × ℤ

private def z5One : Z5 := (1, 0, 0, 0, 0)

private def z5Neg (x : Z5) : Z5 := (-x.1, -x.2.1, -x.2.2.1, -x.2.2.2.1, -x.2.2.2.2)

private def z5Mul (x y : Z5) : Z5 :=
  (x.1 * y.1 + 2 * (x.2.1 * y.2.2.2.2 + x.2.2.1 * y.2.2.2.1 + x.2.2.2.1 * y.2.2.1 + x.2.2.2.2 * y.2.1),
   x.1 * y.2.1 + x.2.1 * y.1 + 2 * (x.2.2.1 * y.2.2.2.2 + x.2.2.2.1 * y.2.2.2.1 + x.2.2.2.2 * y.2.2.1),
   x.1 * y.2.2.1 + x.2.1 * y.2.1 + x.2.2.1 * y.1 + 2 * (x.2.2.2.1 * y.2.2.2.2 + x.2.2.2.2 * y.2.2.2.1),
   x.1 * y.2.2.2.1 + x.2.1 * y.2.2.1 + x.2.2.1 * y.2.1 + x.2.2.2.1 * y.1 + 2 * (x.2.2.2.2 * y.2.2.2.2),
   x.1 * y.2.2.2.2 + x.2.1 * y.2.2.2.1 + x.2.2.1 * y.2.2.1 + x.2.2.2.1 * y.2.1 + x.2.2.2.2 * y.1)

private def z5Sub (x y : Z5) : Z5 :=
  (x.1 - y.1, x.2.1 - y.2.1, x.2.2.1 - y.2.2.1, x.2.2.2.1 - y.2.2.2.1, x.2.2.2.2 - y.2.2.2.2)

private def z5Scale (c : ℤ) (x : Z5) : Z5 :=
  (c * x.1, c * x.2.1, c * x.2.2.1, c * x.2.2.2.1, c * x.2.2.2.2)

private def z5Pow (x : Z5) : ℕ → Z5
  | 0 => z5One
  | n + 1 => z5Mul (z5Pow x n) x

private def z5ZPow (x xi : Z5) : ℤ → Z5
  | Int.ofNat n => z5Pow x n
  | Int.negSucc n => z5Pow xi (n + 1)

private def e1 : Z5 := (1, 2, 0, -1, -1)
private def e1i : Z5 := (5, 4, 4, 3, 3)
private def e2 : Z5 := (-1, 1, 0, 0, 0)
private def e2i : Z5 := (1, 1, 1, 1, 1)
private def u1 : Z5 := (-1, 0, 1, -1, 1)
private def u1i : Z5 := (-1, 0, 1, 1, 0)
private def u2 : Z5 := (1, 1, 1, 1, 1)
private def u2i : Z5 := (-1, 1, 0, 0, 0)

private def z5Norm (x : Z5) : ℤ :=
  let x0 := x.1; let x1 := x.2.1; let x2 := x.2.2.1; let x3 := x.2.2.2.1; let x4 := x.2.2.2.2
  x0 ^ 5 - 10 * x0 ^ 3 * x1 * x4 - 10 * x0 ^ 3 * x2 * x3 + 10 * x0 ^ 2 * x1 ^ 2 * x3 +
    10 * x0 ^ 2 * x1 * x2 ^ 2 + 20 * x0 ^ 2 * x2 * x4 ^ 2 + 20 * x0 ^ 2 * x3 ^ 2 * x4 -
    10 * x0 * x1 ^ 3 * x2 + 20 * x0 * x1 ^ 2 * x4 ^ 2 - 20 * x0 * x1 * x2 * x3 * x4 -
    20 * x0 * x1 * x3 ^ 3 - 20 * x0 * x2 ^ 3 * x4 + 20 * x0 * x2 ^ 2 * x3 ^ 2 -
    40 * x0 * x3 * x4 ^ 3 + 2 * x1 ^ 5 - 20 * x1 ^ 3 * x3 * x4 + 20 * x1 ^ 2 * x2 ^ 2 * x4 +
    20 * x1 ^ 2 * x2 * x3 ^ 2 - 20 * x1 * x2 ^ 3 * x3 - 40 * x1 * x2 * x4 ^ 3 +
    40 * x1 * x3 ^ 2 * x4 ^ 2 + 4 * x2 ^ 5 + 40 * x2 ^ 2 * x3 * x4 ^ 2 -
    40 * x2 * x3 ^ 3 * x4 + 8 * x3 ^ 5 + 16 * x4 ^ 5

private def cVec (x : Z5) : Z5 :=
  let x0 := x.1; let x1 := x.2.1; let x2 := x.2.2.1; let x3 := x.2.2.2.1; let x4 := x.2.2.2.2
  (2 * x0 ^ 2 - 2 * x1 * x4 - 2 * x2 * x3,
   -x0 * x1 - 2 * x2 * x4 + 4 * x3 ^ 2,
   -x0 * x2 + 2 * x1 ^ 2 - 2 * x3 * x4,
   -x0 * x3 - x1 * x2 + 4 * x4 ^ 2,
   -x0 * x4 - x1 * x3 + 2 * x2 ^ 2)

private def dVec (x : Z5) : Z5 :=
  let x0 := x.1; let x1 := x.2.1; let x2 := x.2.2.1; let x3 := x.2.2.2.1; let x4 := x.2.2.2.2
  (-2 * x1 * x4 + 2 * x2 * x3,
   x0 * x1 - 2 * x2 * x4,
   -x0 * x2 + 2 * x3 * x4,
   -x0 * x3 + x1 * x2,
   x0 * x4 - x1 * x3)

private def z5Adj4 (x : Z5) : Z5 :=
  z5Sub (z5Mul (cVec x) (cVec x)) (z5Scale 5 (z5Mul (dVec x) (dVec x)))

private theorem z5Mul_comm (x y : Z5) : z5Mul x y = z5Mul y x := by
  rcases x with ⟨a0, a1, a2, a3, a4⟩
  rcases y with ⟨b0, b1, b2, b3, b4⟩
  simp only [z5Mul, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring, by ring⟩

private theorem z5Mul_assoc (x y z : Z5) : z5Mul (z5Mul x y) z = z5Mul x (z5Mul y z) := by
  rcases x with ⟨a0, a1, a2, a3, a4⟩
  rcases y with ⟨b0, b1, b2, b3, b4⟩
  rcases z with ⟨c0, c1, c2, c3, c4⟩
  simp only [z5Mul, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring, by ring⟩

private theorem z5One_mul (x : Z5) : z5Mul z5One x = x := by
  rcases x with ⟨a0, a1, a2, a3, a4⟩
  simp only [z5Mul, z5One, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring, by ring⟩

private theorem z5Mul_one (x : Z5) : z5Mul x z5One = x := by
  rw [z5Mul_comm, z5One_mul]

private theorem z5Neg_mul (x y : Z5) : z5Mul (z5Neg x) y = z5Neg (z5Mul x y) := by
  rcases x with ⟨a0, a1, a2, a3, a4⟩
  rcases y with ⟨b0, b1, b2, b3, b4⟩
  simp only [z5Mul, z5Neg, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring, by ring⟩

private theorem z5Neg_neg (x : Z5) : z5Neg (z5Neg x) = x := by
  rcases x with ⟨a0, a1, a2, a3, a4⟩
  simp only [z5Neg, neg_neg]

private theorem z5Neg_mul_neg (x y : Z5) : z5Mul (z5Neg x) (z5Neg y) = z5Mul x y := by
  rw [z5Neg_mul, z5Mul_comm, z5Neg_mul, z5Neg_neg, z5Mul_comm]

private theorem z5Mul_four (a b c d : Z5) :
    z5Mul (z5Mul a b) (z5Mul c d) = z5Mul (z5Mul a c) (z5Mul b d) := by
  calc z5Mul (z5Mul a b) (z5Mul c d)
      = z5Mul a (z5Mul b (z5Mul c d)) := z5Mul_assoc a b (z5Mul c d)
    _ = z5Mul a (z5Mul (z5Mul b c) d) := by rw [← z5Mul_assoc b c d]
    _ = z5Mul a (z5Mul (z5Mul c b) d) := by rw [z5Mul_comm b c]
    _ = z5Mul a (z5Mul c (z5Mul b d)) := by rw [z5Mul_assoc c b d]
    _ = z5Mul (z5Mul a c) (z5Mul b d) := (z5Mul_assoc a c (z5Mul b d)).symm

private theorem e1_mul_inv : z5Mul e1 e1i = z5One := by decide
private theorem e2_mul_inv : z5Mul e2 e2i = z5One := by decide
private theorem u1_mul_inv : z5Mul u1 u1i = z5One := by decide
private theorem u2_mul_inv : z5Mul u2 u2i = z5One := by decide
private theorem u1_eq_e : u1 = z5Mul e1i (z5Mul e2 e2) := by decide
private theorem u1i_eq_e : u1i = z5Mul e1 (z5Mul e2i e2i) := by decide

private theorem z5ZPow_succ {x xi : Z5} (h : z5Mul x xi = z5One) (n : ℤ) :
    z5ZPow x xi (n + 1) = z5Mul (z5ZPow x xi n) x := by
  cases n with
  | ofNat k => rfl
  | negSucc k =>
    cases k with
    | zero =>
      change z5Pow x 0 = z5Mul (z5Mul z5One xi) x
      rw [z5One_mul, z5Mul_comm, h]; rfl
    | succ m =>
      change z5Pow xi (m + 1) = z5Mul (z5Mul (z5Pow xi (m + 1)) xi) x
      rw [z5Mul_assoc, z5Mul_comm xi x, h, z5Mul_one]

private theorem z5ZPow_sub_one {x xi : Z5} (h : z5Mul x xi = z5One) (n : ℤ) :
    z5ZPow x xi (n - 1) = z5Mul (z5ZPow x xi n) xi := by
  cases n with
  | ofNat k =>
    cases k with
    | zero =>
      change z5Pow xi 1 = z5Mul z5One xi
      rfl
    | succ m =>
      rw [show (Int.ofNat (m + 1) - 1 : ℤ) = Int.ofNat m by
        simp only [Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]]
      simp only [z5ZPow, z5Pow]
      rw [z5Mul_assoc, h, z5Mul_one]
  | negSucc k =>
    change z5Pow xi (k + 2) = z5Mul (z5Pow xi (k + 1)) xi
    rfl

private theorem z5ZPow_add_nat {x xi : Z5} (h : z5Mul x xi = z5One) (m : ℤ) (k : ℕ) :
    z5ZPow x xi (m + (k : ℤ)) = z5Mul (z5ZPow x xi m) (z5Pow x k) := by
  induction k with
  | zero => simp only [Nat.cast_zero, add_zero, z5Pow, z5Mul_one]
  | succ j ih =>
    rw [show m + ((j + 1 : ℕ) : ℤ) = (m + (j : ℤ)) + 1 by push_cast; ring,
      z5ZPow_succ h, ih, z5Pow, z5Mul_assoc]

private theorem z5ZPow_sub_nat {x xi : Z5} (h : z5Mul x xi = z5One) (m : ℤ) (k : ℕ) :
    z5ZPow x xi (m - (k : ℤ)) = z5Mul (z5ZPow x xi m) (z5Pow xi k) := by
  induction k with
  | zero => simp only [Nat.cast_zero, sub_zero, z5Pow, z5Mul_one]
  | succ j ih =>
    rw [show m - ((j + 1 : ℕ) : ℤ) = (m - (j : ℤ)) - 1 by push_cast; ring,
      z5ZPow_sub_one h, ih, z5Pow, z5Mul_assoc]

private theorem z5ZPow_add {x xi : Z5} (h : z5Mul x xi = z5One) (m n : ℤ) :
    z5ZPow x xi (m + n) = z5Mul (z5ZPow x xi m) (z5ZPow x xi n) := by
  cases n with
  | ofNat k => exact z5ZPow_add_nat h m k
  | negSucc k =>
    rw [show m + Int.negSucc k = m - ((k + 1 : ℕ) : ℤ) by rw [Int.negSucc_eq]; push_cast; ring]
    exact z5ZPow_sub_nat h m (k + 1)

private theorem z5ZPow_u1 (k : ℤ) :
    z5ZPow u1 u1i k = z5Mul (z5ZPow e1 e1i (-k)) (z5ZPow e2 e2i (2 * k)) := by
  have hpos : ∀ n : ℕ,
      z5Pow u1 n = z5Mul (z5ZPow e1 e1i (-(n : ℤ))) (z5ZPow e2 e2i (2 * (n : ℤ))) := by
    intro n
    induction n with
    | zero => decide
    | succ j ih =>
      rw [z5Pow, ih, u1_eq_e, Nat.cast_succ,
        show -((j : ℤ) + 1) = -(j : ℤ) - 1 by ring,
        show 2 * ((j : ℤ) + 1) = (2 * (j : ℤ) + 1) + 1 by ring,
        z5ZPow_sub_one e1_mul_inv, z5ZPow_succ e2_mul_inv, z5ZPow_succ e2_mul_inv]
      rw [z5Mul_four, ← z5Mul_assoc (z5ZPow e2 e2i (2 * (j : ℤ)))]
  have hneg : ∀ n : ℕ,
      z5Pow u1i n = z5Mul (z5ZPow e1 e1i (n : ℤ)) (z5ZPow e2 e2i (-(2 * (n : ℤ)))) := by
    intro n
    induction n with
    | zero => decide
    | succ j ih =>
      rw [z5Pow, ih, u1i_eq_e, Nat.cast_succ,
        show -(2 * ((j : ℤ) + 1)) = (-(2 * (j : ℤ)) - 1) - 1 by ring,
        z5ZPow_succ e1_mul_inv, z5ZPow_sub_one e2_mul_inv, z5ZPow_sub_one e2_mul_inv]
      rw [z5Mul_four, ← z5Mul_assoc (z5ZPow e2 e2i (-(2 * (j : ℤ))))]
  cases k with
  | ofNat n => exact hpos n
  | negSucc n =>
    change z5Pow u1i (n + 1) = _
    rw [show -(Int.negSucc n) = ((n + 1 : ℕ) : ℤ) by rw [Int.negSucc_eq]; push_cast; ring,
      show 2 * Int.negSucc n = -(2 * ((n + 1 : ℕ) : ℤ)) by rw [Int.negSucc_eq]; push_cast; ring]
    exact hneg (n + 1)

private theorem z5ZPow_u2 (k : ℤ) : z5ZPow u2 u2i k = z5ZPow e2 e2i (-k) := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ m =>
      change z5Pow e2i (m + 1) = z5ZPow e2 e2i (Int.negSucc m)
      rfl
  | negSucc n =>
    change z5Pow e2 (n + 1) = z5ZPow e2 e2i (Int.ofNat (n + 1))
    rfl

private theorem z5Mul_adj4_0 (x : Z5) : (z5Mul x (z5Adj4 x)).1 = 4 * z5Norm x := by
  rcases x with ⟨x0, x1, x2, x3, x4⟩
  simp only [z5Mul, z5Adj4, z5Sub, z5Scale, cVec, dVec, z5Norm]; ring

private theorem z5Mul_adj4_1 (x : Z5) : (z5Mul x (z5Adj4 x)).2.1 = 0 := by
  rcases x with ⟨x0, x1, x2, x3, x4⟩
  simp only [z5Mul, z5Adj4, z5Sub, z5Scale, cVec, dVec]; ring

private theorem z5Mul_adj4_2 (x : Z5) : (z5Mul x (z5Adj4 x)).2.2.1 = 0 := by
  rcases x with ⟨x0, x1, x2, x3, x4⟩
  simp only [z5Mul, z5Adj4, z5Sub, z5Scale, cVec, dVec]; ring

private theorem z5Mul_adj4_3 (x : Z5) : (z5Mul x (z5Adj4 x)).2.2.2.1 = 0 := by
  rcases x with ⟨x0, x1, x2, x3, x4⟩
  simp only [z5Mul, z5Adj4, z5Sub, z5Scale, cVec, dVec]; ring

private theorem z5Mul_adj4_4 (x : Z5) : (z5Mul x (z5Adj4 x)).2.2.2.2 = 0 := by
  rcases x with ⟨x0, x1, x2, x3, x4⟩
  simp only [z5Mul, z5Adj4, z5Sub, z5Scale, cVec, dVec]; ring

private theorem z5Mul_adj4 (x : Z5) : z5Mul x (z5Adj4 x) = (4 * z5Norm x, 0, 0, 0, 0) := by
  refine Prod.ext (z5Mul_adj4_0 x) (Prod.ext (z5Mul_adj4_1 x)
    (Prod.ext (z5Mul_adj4_2 x) (Prod.ext (z5Mul_adj4_3 x) (z5Mul_adj4_4 x))))

-- Real roots α = 2^(1/5) and r = √5 via intermediate_value_Icc (zero Real.rpow / Real.sqrt)
private theorem exists_alpha :
    ∃ a : ℝ, (287 / 250 : ℝ) < a ∧ a < (1149 / 1000 : ℝ) ∧ a ^ 5 = 2 := by
  have hcont : ContinuousOn (fun x : ℝ => x ^ 5) (Set.Icc (287 / 250) (1149 / 1000)) :=
    (continuous_pow 5).continuousOn
  have hmem : (2 : ℝ) ∈ Set.Icc ((287 / 250 : ℝ) ^ 5) ((1149 / 1000 : ℝ) ^ 5) := by
    constructor <;> norm_num
  obtain ⟨a, ⟨hlo, hhi⟩, ha5⟩ := intermediate_value_Icc (by norm_num) hcont hmem
  refine ⟨a, lt_of_le_of_ne hlo ?_, lt_of_le_of_ne hhi ?_, ha5⟩
  · intro h; rw [← h] at ha5; norm_num at ha5
  · intro h; rw [h] at ha5; norm_num at ha5

private theorem exists_sqrt5 :
    ∃ r : ℝ, (559 / 250 : ℝ) < r ∧ r < (2237 / 1000 : ℝ) ∧ r ^ 2 = 5 := by
  have hcont : ContinuousOn (fun x : ℝ => x ^ 2) (Set.Icc (559 / 250) (2237 / 1000)) :=
    (continuous_pow 2).continuousOn
  have hmem : (5 : ℝ) ∈ Set.Icc ((559 / 250 : ℝ) ^ 2) ((2237 / 1000 : ℝ) ^ 2) := by
    constructor <;> norm_num
  obtain ⟨r, ⟨hlo, hhi⟩, hr2⟩ := intermediate_value_Icc (by norm_num) hcont hmem
  refine ⟨r, lt_of_le_of_ne hlo ?_, lt_of_le_of_ne hhi ?_, hr2⟩
  · intro h; rw [← h] at hr2; norm_num at hr2
  · intro h; rw [h] at hr2; norm_num at hr2

-- Pure-ℝ Brahmagupta-Fibonacci embeddings
private noncomputable def S0 (a : ℝ) (x : Z5) : ℝ :=
  (x.1 : ℝ) + (x.2.1 : ℝ) * a + (x.2.2.1 : ℝ) * a ^ 2 +
    (x.2.2.2.1 : ℝ) * a ^ 3 + (x.2.2.2.2 : ℝ) * a ^ 4

private noncomputable def Aemb (a s : ℝ) (x : Z5) : ℝ :=
  (x.1 : ℝ) + ((s - 1) / 4) * ((x.2.1 : ℝ) * a + (x.2.2.2.2 : ℝ) * a ^ 4) +
    ((-s - 1) / 4) * ((x.2.2.1 : ℝ) * a ^ 2 + (x.2.2.2.1 : ℝ) * a ^ 3)

private noncomputable def Bemb (a s : ℝ) (x : Z5) : ℝ :=
  ((x.2.1 : ℝ) * a - (x.2.2.2.2 : ℝ) * a ^ 4) +
    ((s - 1) / 2) * ((x.2.2.1 : ℝ) * a ^ 2 - (x.2.2.2.1 : ℝ) * a ^ 3)

private noncomputable def Temb (a s : ℝ) (x : Z5) : ℝ :=
  (Aemb a s x) ^ 2 + ((5 + s) / 8) * (Bemb a s x) ^ 2

private theorem S0_one (a : ℝ) : S0 a z5One = 1 := by
  simp only [S0, z5One, Int.cast_one, Int.cast_zero]; ring

private theorem S0_neg (a : ℝ) (x : Z5) : S0 a (z5Neg x) = -S0 a x := by
  rcases x with ⟨x0, x1, x2, x3, x4⟩
  simp only [S0, z5Neg, Int.cast_neg]; ring

private theorem S0_sub (a : ℝ) (x y : Z5) : S0 a (z5Sub x y) = S0 a x - S0 a y := by
  rcases x with ⟨x0, x1, x2, x3, x4⟩
  rcases y with ⟨y0, y1, y2, y3, y4⟩
  simp only [S0, z5Sub, Int.cast_sub]; ring

private theorem S0_scale (a : ℝ) (c : ℤ) (x : Z5) : S0 a (z5Scale c x) = (c : ℝ) * S0 a x := by
  rcases x with ⟨x0, x1, x2, x3, x4⟩
  simp only [S0, z5Scale, Int.cast_mul]; ring

private theorem S0_mul {a : ℝ} (ha5 : a ^ 5 = 2) (x y : Z5) :
    S0 a (z5Mul x y) = S0 a x * S0 a y := by
  rcases x with ⟨x0, x1, x2, x3, x4⟩
  rcases y with ⟨y0, y1, y2, y3, y4⟩
  simp only [S0, z5Mul]; push_cast
  linear_combination
    -(((x1 : ℝ) * y4 + x2 * y3 + x3 * y2 + x4 * y1) +
      (x2 * y4 + x3 * y3 + x4 * y2) * a +
      (x3 * y4 + x4 * y3) * a ^ 2 + x4 * y4 * a ^ 3) * ha5

private theorem Temb_one (a s : ℝ) : Temb a s z5One = 1 := by
  simp only [Temb, Aemb, Bemb, z5One, Int.cast_one, Int.cast_zero]; ring

private theorem Temb_nonneg {a s : ℝ} (hs : -5 ≤ s) (x : Z5) : 0 ≤ Temb a s x := by
  dsimp only [Temb]
  have h1 : 0 ≤ (Aemb a s x) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (5 + s) / 8 := by linarith
  have h3 : 0 ≤ (Bemb a s x) ^ 2 := sq_nonneg _
  nlinarith

private theorem Aemb_mul {a s : ℝ} (ha5 : a ^ 5 = 2) (hs2 : s ^ 2 = 5) (x y : Z5) :
    Aemb a s (z5Mul x y) = Aemb a s x * Aemb a s y - ((5 + s) / 8) * Bemb a s x * Bemb a s y := by
  rcases x with ⟨x0, x1, x2, x3, x4⟩
  rcases y with ⟨y0, y1, y2, y3, y4⟩
  simp only [Aemb, Bemb, z5Mul]; push_cast
  linear_combination
    (-(x1 : ℝ) * y4 - x2 * y3 - (1 / 4) * x2 * y4 * a * s + (1 / 4) * x2 * y4 * a - x3 * y2 -
      (1 / 4) * x3 * y3 * a * s + (1 / 4) * x3 * y3 * a + (1 / 4) * x3 * y4 * a ^ 2 * s +
      (1 / 4) * x3 * y4 * a ^ 2 - x4 * y1 - (1 / 4) * x4 * y2 * a * s + (1 / 4) * x4 * y2 * a +
      (1 / 4) * x4 * y3 * a ^ 2 * s + (1 / 4) * x4 * y3 * a ^ 2 + (1 / 4) * x4 * y4 * a ^ 3 * s +
      (1 / 4) * x4 * y4 * a ^ 3) * ha5 +
    (-(1 / 16) * (x1 : ℝ) * y1 * a ^ 2 + (1 / 8) * x1 * y2 * a ^ 3 - (1 / 16) * x1 * y4 * a ^ 5 +
      (1 / 8) * x2 * y1 * a ^ 3 + (1 / 32) * x2 * y2 * a ^ 4 * s + (1 / 32) * x2 * y2 * a ^ 4 -
      (1 / 32) * x2 * y3 * a ^ 5 * s - (5 / 32) * x2 * y3 * a ^ 5 -
      (1 / 32) * x3 * y2 * a ^ 5 * s - (5 / 32) * x3 * y2 * a ^ 5 +
      (1 / 32) * x3 * y3 * a ^ 6 * s + (1 / 32) * x3 * y3 * a ^ 6 +
      (1 / 8) * x3 * y4 * a ^ 7 - (1 / 16) * x4 * y1 * a ^ 5 + (1 / 8) * x4 * y3 * a ^ 7 -
      (1 / 16) * x4 * y4 * a ^ 8) * hs2

private theorem Bemb_mul {a s : ℝ} (ha5 : a ^ 5 = 2) (hs2 : s ^ 2 = 5) (x y : Z5) :
    Bemb a s (z5Mul x y) = Aemb a s x * Bemb a s y + Bemb a s x * Aemb a s y := by
  rcases x with ⟨x0, x1, x2, x3, x4⟩
  rcases y with ⟨y0, y1, y2, y3, y4⟩
  simp only [Aemb, Bemb, z5Mul]; push_cast
  linear_combination
    (-(x2 : ℝ) * y4 * a - x3 * y3 * a - (1 / 2) * x3 * y4 * a ^ 2 * s +
      (1 / 2) * x3 * y4 * a ^ 2 - x4 * y2 * a - (1 / 2) * x4 * y3 * a ^ 2 * s +
      (1 / 2) * x4 * y3 * a ^ 2 + (1 / 2) * x4 * y4 * a ^ 3 * s -
      (1 / 2) * x4 * y4 * a ^ 3) * ha5 +
    (-(1 / 8) * (x1 : ℝ) * y2 * a ^ 3 + (1 / 8) * x1 * y3 * a ^ 4 - (1 / 8) * x2 * y1 * a ^ 3 +
      (1 / 4) * x2 * y2 * a ^ 4 - (1 / 8) * x2 * y4 * a ^ 6 + (1 / 8) * x3 * y1 * a ^ 4 -
      (1 / 4) * x3 * y3 * a ^ 6 + (1 / 8) * x3 * y4 * a ^ 7 - (1 / 8) * x4 * y2 * a ^ 6 +
      (1 / 8) * x4 * y3 * a ^ 7) * hs2

private theorem Temb_mul {a s : ℝ} (ha5 : a ^ 5 = 2) (hs2 : s ^ 2 = 5) (x y : Z5) :
    Temb a s (z5Mul x y) = Temb a s x * Temb a s y := by
  dsimp only [Temb]
  rw [Aemb_mul ha5 hs2, Bemb_mul ha5 hs2]
  ring

private theorem two_mul_Temb {a s : ℝ} (ha5 : a ^ 5 = 2) (hs2 : s ^ 2 = 5) (x : Z5) :
    2 * Temb a s x = S0 a (cVec x) + s * S0 a (dVec x) := by
  rcases x with ⟨x0, x1, x2, x3, x4⟩
  simp only [Temb, Aemb, Bemb, S0, cVec, dVec]; push_cast
  linear_combination
    (-(x1 : ℝ) * x4 * s - x1 * x4 + x2 * x3 * s - x2 * x3 - x2 * x4 * a * s - x2 * x4 * a +
      2 * x3 ^ 2 * a + x3 * x4 * a ^ 2 * s - x3 * x4 * a ^ 2 + 2 * x4 ^ 2 * a ^ 3) * ha5 +
    ((1 / 8) * (x1 : ℝ) ^ 2 * a ^ 2 - (1 / 2) * x1 * x3 * a ^ 4 + (1 / 4) * x1 * x4 * a ^ 5 +
      (1 / 16) * x2 ^ 2 * a ^ 4 * s + (5 / 16) * x2 ^ 2 * a ^ 4 -
      (1 / 8) * x2 * x3 * a ^ 5 * s - (1 / 8) * x2 * x3 * a ^ 5 - (1 / 2) * x2 * x4 * a ^ 6 +
      (1 / 16) * x3 ^ 2 * a ^ 6 * s + (5 / 16) * x3 ^ 2 * a ^ 6 + (1 / 8) * x4 ^ 2 * a ^ 8) * hs2

private theorem parseval_id {a r : ℝ} (ha5 : a ^ 5 = 2) (hr2 : r ^ 2 = 5) (x : Z5) :
    (S0 a x) ^ 2 + 2 * Temb a r x + 2 * Temb a (-r) x =
      5 * ((x.1 : ℝ) ^ 2 + (x.2.1 : ℝ) ^ 2 * a ^ 2 + (x.2.2.1 : ℝ) ^ 2 * a ^ 4 +
        2 * (x.2.2.2.1 : ℝ) ^ 2 * a + 2 * (x.2.2.2.2 : ℝ) ^ 2 * a ^ 3) := by
  have h1 := two_mul_Temb ha5 hr2 x
  have h2 := two_mul_Temb ha5 (show (-r) ^ 2 = 5 by linear_combination hr2) x
  have hsq : (S0 a x) ^ 2 = S0 a (z5Mul x x) := by rw [sq, ← S0_mul ha5]
  rw [hsq, h1, h2]
  rcases x with ⟨x0, x1, x2, x3, x4⟩
  simp only [S0, z5Mul, cVec, dVec]; push_cast; ring

private theorem norm_product {a r : ℝ} (ha5 : a ^ 5 = 2) (hr2 : r ^ 2 = 5) (x : Z5) :
    S0 a x * Temb a r x * Temb a (-r) x = (z5Norm x : ℝ) := by
  have h1 := two_mul_Temb ha5 hr2 x
  have h2 := two_mul_Temb ha5 (show (-r) ^ 2 = 5 by linear_combination hr2) x
  have h4t : 4 * (Temb a r x * Temb a (-r) x) = S0 a (z5Adj4 x) := by
    have hprod : (2 * Temb a r x) * (2 * Temb a (-r) x) =
        (S0 a (cVec x)) ^ 2 - r ^ 2 * (S0 a (dVec x)) ^ 2 := by rw [h1, h2]; ring
    rw [hr2] at hprod
    have hc : (S0 a (cVec x)) ^ 2 = S0 a (z5Mul (cVec x) (cVec x)) := by rw [sq, ← S0_mul ha5]
    have hd : (S0 a (dVec x)) ^ 2 = S0 a (z5Mul (dVec x) (dVec x)) := by rw [sq, ← S0_mul ha5]
    have hadj : S0 a (z5Adj4 x) =
        S0 a (z5Mul (cVec x) (cVec x)) - 5 * S0 a (z5Mul (dVec x) (dVec x)) := by
      dsimp only [z5Adj4]; rw [S0_sub, S0_scale]; norm_num
    linarith only [hprod, hc, hd, hadj]
  have h4all : 4 * (S0 a x * Temb a r x * Temb a (-r) x) = S0 a (z5Mul x (z5Adj4 x)) := by
    rw [S0_mul ha5, ← h4t]; ring
  rw [z5Mul_adj4] at h4all
  have hS_rhs : S0 a (4 * z5Norm x, 0, 0, 0, 0) = 4 * (z5Norm x : ℝ) := by
    simp only [S0, Int.cast_mul, Int.cast_ofNat, Int.cast_zero]; ring
  rw [hS_rhs] at h4all
  linarith only [h4all]

private theorem S0_pow {a : ℝ} (ha5 : a ^ 5 = 2) (x : Z5) (n : ℕ) :
    S0 a (z5Pow x n) = (S0 a x) ^ n := by
  induction n with
  | zero => simp only [z5Pow, pow_zero, S0_one]
  | succ k ih => rw [z5Pow, S0_mul ha5, ih, pow_succ]

private theorem S0_zpow {a : ℝ} (ha5 : a ^ 5 = 2) {x xi : Z5} (h : z5Mul x xi = z5One) (n : ℤ) :
    S0 a (z5ZPow x xi n) = (S0 a x) ^ n := by
  have hinv : S0 a xi = (S0 a x)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [← S0_mul ha5, h, S0_one])
  cases n with
  | ofNat k => simp only [z5ZPow]; exact S0_pow ha5 x k
  | negSucc k => simp only [z5ZPow, zpow_negSucc]; rw [S0_pow ha5 xi (k + 1), hinv, inv_pow]

private theorem Temb_pow {a s : ℝ} (ha5 : a ^ 5 = 2) (hs2 : s ^ 2 = 5) (x : Z5) (n : ℕ) :
    Temb a s (z5Pow x n) = (Temb a s x) ^ n := by
  induction n with
  | zero => simp only [z5Pow, pow_zero, Temb_one]
  | succ k ih => rw [z5Pow, Temb_mul ha5 hs2, ih, pow_succ]

private theorem Temb_zpow {a s : ℝ} (ha5 : a ^ 5 = 2) (hs2 : s ^ 2 = 5)
    {x xi : Z5} (h : z5Mul x xi = z5One) (n : ℤ) :
    Temb a s (z5ZPow x xi n) = (Temb a s x) ^ n := by
  have hinv : Temb a s xi = (Temb a s x)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [← Temb_mul ha5 hs2, h, Temb_one])
  cases n with
  | ofNat k => simp only [z5ZPow]; exact Temb_pow ha5 hs2 x k
  | negSucc k =>
    simp only [z5ZPow, zpow_negSucc]
    rw [Temb_pow ha5 hs2 xi (k + 1), hinv, inv_pow]

-- Rational enclosures for u1 and u2
private theorem alpha_pow_bounds {a : ℝ} (ha_lo : (287 / 250 : ℝ) < a) (ha_hi : a < 1149 / 1000) :
    (1317904 / 1000000 : ℝ) < a ^ 2 ∧ a ^ 2 < 1320201 / 1000000 ∧
    (1512953 / 1000000 : ℝ) < a ^ 3 ∧ a ^ 3 < 1516911 / 1000000 ∧
    (1736870 / 1000000 : ℝ) < a ^ 4 ∧ a ^ 4 < 1742931 / 1000000 := by
  have h2l : (1317904 / 1000000 : ℝ) < a ^ 2 := by nlinarith
  have h2h : a ^ 2 < 1320201 / 1000000 := by nlinarith
  have h3l : (1512953 / 1000000 : ℝ) < a ^ 3 := by
    rw [show a ^ 3 = a * a ^ 2 by ring]; nlinarith
  have h3h : a ^ 3 < 1516911 / 1000000 := by
    rw [show a ^ 3 = a * a ^ 2 by ring]; nlinarith
  have h4l : (1736870 / 1000000 : ℝ) < a ^ 4 := by
    rw [show a ^ 4 = (a ^ 2) ^ 2 by ring]; nlinarith
  have h4h : a ^ 4 < 1742931 / 1000000 := by
    rw [show a ^ 4 = (a ^ 2) ^ 2 by ring]; nlinarith
  exact ⟨h2l, h2h, h3l, h3h, h4l, h4h⟩

private theorem u1_S0_bounds {a : ℝ} (ha_lo : (287 / 250 : ℝ) < a) (ha_hi : a < 1149 / 1000) :
    (537 / 1000 : ℝ) < S0 a u1 ∧ S0 a u1 < 551 / 1000 := by
  obtain ⟨h2l, h2h, h3l, h3h, h4l, h4h⟩ := alpha_pow_bounds ha_lo ha_hi
  simp only [S0, u1, Int.cast_neg, Int.cast_one, Int.cast_zero]
  constructor <;> linarith only [h2l, h2h, h3l, h3h, h4l, h4h]

private theorem u1_T1_bounds {a r : ℝ}
    (ha_lo : (287 / 250 : ℝ) < a) (ha_hi : a < 1149 / 1000)
    (hr_lo : (559 / 250 : ℝ) < r) (hr_hi : r < 2237 / 1000) :
    (899 / 10000 : ℝ) < Temb a r u1 ∧ Temb a r u1 < 952 / 10000 := by
  obtain ⟨h2l, h2h, h3l, h3h, h4l, h4h⟩ := alpha_pow_bounds ha_lo ha_hi
  have hd_l : (1317904 / 1000000 - 1516911 / 1000000 : ℝ) < a ^ 2 - a ^ 3 := by linarith only [h2l, h3h]
  have hd_h : a ^ 2 - a ^ 3 < 1320201 / 1000000 - 1512953 / 1000000 := by linarith only [h2h, h3l]
  have hs_l : (1317904 / 1000000 + 1512953 / 1000000 : ℝ) < a ^ 2 + a ^ 3 := by linarith only [h2l, h3l]
  have hs_h : a ^ 2 + a ^ 3 < 1320201 / 1000000 + 1516911 / 1000000 := by linarith only [h2h, h3h]
  have hA1 : (-308 / 1000 : ℝ) < Aemb a r u1 ∧ Aemb a r u1 < -2999 / 10000 := by
    have hEq : Aemb a r u1 = -1 + ((r - 1) / 4) * a ^ 4 + ((-r - 1) / 4) * (a ^ 2 - a ^ 3) := by
      simp only [Aemb, u1, Int.cast_neg, Int.cast_one, Int.cast_zero]; ring
    rw [hEq]; constructor <;> nlinarith only [hr_lo, hr_hi, h4l, h4h, hd_l, hd_h]
  have hB1 : (6 / 1000 : ℝ) < Bemb a r u1 ∧ Bemb a r u1 < 18 / 1000 := by
    have hEq : Bemb a r u1 = -a ^ 4 + ((r - 1) / 2) * (a ^ 2 + a ^ 3) := by
      simp only [Bemb, u1, Int.cast_neg, Int.cast_one, Int.cast_zero]; ring
    rw [hEq]; constructor <;> nlinarith only [hr_lo, hr_hi, h4l, h4h, hs_l, hs_h]
  dsimp only [Temb]
  have hAsq_l : (-2999 / 10000 : ℝ) ^ 2 < (Aemb a r u1) ^ 2 := by nlinarith only [hA1.1, hA1.2]
  have hAsq_h : (Aemb a r u1) ^ 2 < (-308 / 1000 : ℝ) ^ 2 := by nlinarith only [hA1.1, hA1.2]
  have hBsq_l : (6 / 1000 : ℝ) ^ 2 < (Bemb a r u1) ^ 2 := by nlinarith only [hB1.1, hB1.2]
  have hBsq_h : (Bemb a r u1) ^ 2 < (18 / 1000 : ℝ) ^ 2 := by nlinarith only [hB1.1, hB1.2]
  constructor
  · nlinarith only [hr_lo, hAsq_l, hBsq_l]
  · nlinarith only [hr_hi, hAsq_h, hBsq_h]

private theorem u1_T2_bounds {a r : ℝ}
    (ha_lo : (287 / 250 : ℝ) < a) (ha_hi : a < 1149 / 1000)
    (hr_lo : (559 / 250 : ℝ) < r) (hr_hi : r < 2237 / 1000) :
    (1985 / 100 : ℝ) < Temb a (-r) u1 ∧ Temb a (-r) u1 < 1999 / 100 := by
  obtain ⟨h2l, h2h, h3l, h3h, h4l, h4h⟩ := alpha_pow_bounds ha_lo ha_hi
  have hd_l : (1317904 / 1000000 - 1516911 / 1000000 : ℝ) < a ^ 2 - a ^ 3 := by linarith only [h2l, h3h]
  have hd_h : a ^ 2 - a ^ 3 < 1320201 / 1000000 - 1512953 / 1000000 := by linarith only [h2h, h3l]
  have hs_l : (1317904 / 1000000 + 1512953 / 1000000 : ℝ) < a ^ 2 + a ^ 3 := by linarith only [h2l, h3l]
  have hs_h : a ^ 2 + a ^ 3 < 1320201 / 1000000 + 1516911 / 1000000 := by linarith only [h2h, h3h]
  have hA2 : (-2473 / 1000 : ℝ) < Aemb a (-r) u1 ∧ Aemb a (-r) u1 < -2464 / 1000 := by
    have hEq : Aemb a (-r) u1 = -1 + ((-r - 1) / 4) * a ^ 4 + ((r - 1) / 4) * (a ^ 2 - a ^ 3) := by
      simp only [Aemb, u1, Int.cast_neg, Int.cast_one, Int.cast_zero]; ring
    rw [hEq]; constructor <;> nlinarith only [hr_lo, hr_hi, h4l, h4h, hd_l, hd_h]
  have hB2 : (-6336 / 1000 : ℝ) < Bemb a (-r) u1 ∧ Bemb a (-r) u1 < -6317 / 1000 := by
    have hEq : Bemb a (-r) u1 = -a ^ 4 + ((-r - 1) / 2) * (a ^ 2 + a ^ 3) := by
      simp only [Bemb, u1, Int.cast_neg, Int.cast_one, Int.cast_zero]; ring
    rw [hEq]; constructor <;> nlinarith only [hr_lo, hr_hi, h4l, h4h, hs_l, hs_h]
  dsimp only [Temb]
  have hAsq_l : (-2464 / 1000 : ℝ) ^ 2 < (Aemb a (-r) u1) ^ 2 := by nlinarith only [hA2.1, hA2.2]
  have hAsq_h : (Aemb a (-r) u1) ^ 2 < (-2473 / 1000 : ℝ) ^ 2 := by nlinarith only [hA2.1, hA2.2]
  have hBsq_l : (-6317 / 1000 : ℝ) ^ 2 < (Bemb a (-r) u1) ^ 2 := by nlinarith only [hB2.1, hB2.2]
  have hBsq_h : (Bemb a (-r) u1) ^ 2 < (-6336 / 1000 : ℝ) ^ 2 := by nlinarith only [hB2.1, hB2.2]
  constructor
  · nlinarith only [hr_hi, hAsq_l, hBsq_l]
  · nlinarith only [hr_lo, hAsq_h, hBsq_h]

private theorem u2_S0_bounds {a : ℝ} (ha_lo : (287 / 250 : ℝ) < a) (ha_hi : a < 1149 / 1000) :
    (6715 / 1000 : ℝ) < S0 a u2 ∧ S0 a u2 < 6730 / 1000 := by
  obtain ⟨h2l, h2h, h3l, h3h, h4l, h4h⟩ := alpha_pow_bounds ha_lo ha_hi
  simp only [S0, u2, Int.cast_one]
  constructor <;> linarith only [ha_lo, ha_hi, h2l, h2h, h3l, h3h, h4l, h4h]

private theorem u2_T1_bounds {a r : ℝ}
    (ha_lo : (287 / 250 : ℝ) < a) (ha_hi : a < 1149 / 1000)
    (hr_lo : (559 / 250 : ℝ) < r) (hr_hi : r < 2237 / 1000) :
    (606 / 1000 : ℝ) < Temb a r u2 ∧ Temb a r u2 < 632 / 1000 := by
  obtain ⟨h2l, h2h, h3l, h3h, h4l, h4h⟩ := alpha_pow_bounds ha_lo ha_hi
  have h14_l : (287 / 250 + 1736870 / 1000000 : ℝ) < a + a ^ 4 := by linarith only [ha_lo, h4l]
  have h14_h : a + a ^ 4 < 1149 / 1000 + 1742931 / 1000000 := by linarith only [ha_hi, h4h]
  have h23_l : (1317904 / 1000000 + 1512953 / 1000000 : ℝ) < a ^ 2 + a ^ 3 := by linarith only [h2l, h3l]
  have h23_h : a ^ 2 + a ^ 3 < 1320201 / 1000000 + 1516911 / 1000000 := by linarith only [h2h, h3h]
  have hd_l : (1317904 / 1000000 - 1516911 / 1000000 : ℝ) < a ^ 2 - a ^ 3 := by linarith only [h2l, h3h]
  have hd_h : a ^ 2 - a ^ 3 < 1320201 / 1000000 - 1512953 / 1000000 := by linarith only [h2h, h3l]
  have hA1 : (-405 / 1000 : ℝ) < Aemb a r u2 ∧ Aemb a r u2 < -395 / 1000 := by
    have hEq : Aemb a r u2 = 1 + ((r - 1) / 4) * (a + a ^ 4) + ((-r - 1) / 4) * (a ^ 2 + a ^ 3) := by
      simp only [Aemb, u2, Int.cast_one]; ring
    rw [hEq]; constructor <;> nlinarith only [hr_lo, hr_hi, h14_l, h14_h, h23_l, h23_h]
  have hB1 : (-719 / 1000 : ℝ) < Bemb a r u2 ∧ Bemb a r u2 < -706 / 1000 := by
    have hEq : Bemb a r u2 = (a - a ^ 4) + ((r - 1) / 2) * (a ^ 2 - a ^ 3) := by
      simp only [Bemb, u2, Int.cast_one]; ring
    rw [hEq]; constructor <;> nlinarith only [ha_lo, ha_hi, h4l, h4h, hr_lo, hr_hi, hd_l, hd_h]
  dsimp only [Temb]
  have hAsq_l : (-395 / 1000 : ℝ) ^ 2 < (Aemb a r u2) ^ 2 := by nlinarith only [hA1.1, hA1.2]
  have hAsq_h : (Aemb a r u2) ^ 2 < (-405 / 1000 : ℝ) ^ 2 := by nlinarith only [hA1.1, hA1.2]
  have hBsq_l : (-706 / 1000 : ℝ) ^ 2 < (Bemb a r u2) ^ 2 := by nlinarith only [hB1.1, hB1.2]
  have hBsq_h : (Bemb a r u2) ^ 2 < (-719 / 1000 : ℝ) ^ 2 := by nlinarith only [hB1.1, hB1.2]
  constructor
  · nlinarith only [hr_lo, hAsq_l, hBsq_l]
  · nlinarith only [hr_hi, hAsq_h, hBsq_h]

private theorem u2_T2_bounds {a r : ℝ}
    (ha_lo : (287 / 250 : ℝ) < a) (ha_hi : a < 1149 / 1000)
    (hr_lo : (559 / 250 : ℝ) < r) (hr_hi : r < 2237 / 1000) :
    (232 / 1000 : ℝ) < Temb a (-r) u2 ∧ Temb a (-r) u2 < 246 / 1000 := by
  obtain ⟨h2l, h2h, h3l, h3h, h4l, h4h⟩ := alpha_pow_bounds ha_lo ha_hi
  have h14_l : (287 / 250 + 1736870 / 1000000 : ℝ) < a + a ^ 4 := by linarith only [ha_lo, h4l]
  have h14_h : a + a ^ 4 < 1149 / 1000 + 1742931 / 1000000 := by linarith only [ha_hi, h4h]
  have h23_l : (1317904 / 1000000 + 1512953 / 1000000 : ℝ) < a ^ 2 + a ^ 3 := by linarith only [h2l, h3l]
  have h23_h : a ^ 2 + a ^ 3 < 1320201 / 1000000 + 1516911 / 1000000 := by linarith only [h2h, h3h]
  have hd_l : (1317904 / 1000000 - 1516911 / 1000000 : ℝ) < a ^ 2 - a ^ 3 := by linarith only [h2l, h3h]
  have hd_h : a ^ 2 - a ^ 3 < 1320201 / 1000000 - 1512953 / 1000000 := by linarith only [h2h, h3l]
  have hA2 : (-466 / 1000 : ℝ) < Aemb a (-r) u2 ∧ Aemb a (-r) u2 < -456 / 1000 := by
    have hEq : Aemb a (-r) u2 = 1 + ((-r - 1) / 4) * (a + a ^ 4) + ((r - 1) / 4) * (a ^ 2 + a ^ 3) := by
      simp only [Aemb, u2, Int.cast_one]; ring
    rw [hEq]; constructor <;> nlinarith only [hr_lo, hr_hi, h14_l, h14_h, h23_l, h23_h]
  have hB2 : (-284 / 1000 : ℝ) < Bemb a (-r) u2 ∧ Bemb a (-r) u2 < -265 / 1000 := by
    have hEq : Bemb a (-r) u2 = (a - a ^ 4) + ((-r - 1) / 2) * (a ^ 2 - a ^ 3) := by
      simp only [Bemb, u2, Int.cast_one]; ring
    rw [hEq]; constructor <;> nlinarith only [ha_lo, ha_hi, h4l, h4h, hr_lo, hr_hi, hd_l, hd_h]
  dsimp only [Temb]
  have hAsq_l : (-456 / 1000 : ℝ) ^ 2 < (Aemb a (-r) u2) ^ 2 := by nlinarith only [hA2.1, hA2.2]
  have hAsq_h : (Aemb a (-r) u2) ^ 2 < (-466 / 1000 : ℝ) ^ 2 := by nlinarith only [hA2.1, hA2.2]
  have hBsq_l : (-265 / 1000 : ℝ) ^ 2 < (Bemb a (-r) u2) ^ 2 := by nlinarith only [hB2.1, hB2.2]
  have hBsq_h : (Bemb a (-r) u2) ^ 2 < (-284 / 1000 : ℝ) ^ 2 := by nlinarith only [hB2.1, hB2.2]
  constructor
  · nlinarith only [hr_hi, hAsq_l, hBsq_l]
  · nlinarith only [hr_lo, hAsq_h, hBsq_h]

-- Bilinear 2-point convexOn_exp helpers (zero Real.rpow / zero Real.exp approximations)
private theorem exp_combo_le {x y p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) :
    Real.exp (p * x + q * y) ≤ p * Real.exp x + q * Real.exp y := by
  have h := convexOn_exp.2 (Set.mem_univ x) (Set.mem_univ y) hp hq hpq
  simpa only [smul_eq_mul] using h

private theorem exp_bilinear_le {L1 L2 t1 t2 : ℝ}
    (ht1 : -1 / 2 ≤ t1 ∧ t1 ≤ 1 / 2) (ht2 : -1 / 2 ≤ t2 ∧ t2 ≤ 1 / 2) :
    Real.exp (t1 * L1 + t2 * L2) ≤
      (1 / 2 - t1) * (1 / 2 - t2) * Real.exp ((-1 / 2) * L1 + (-1 / 2) * L2) +
      (1 / 2 - t1) * (1 / 2 + t2) * Real.exp ((-1 / 2) * L1 + (1 / 2) * L2) +
      (1 / 2 + t1) * (1 / 2 - t2) * Real.exp ((1 / 2) * L1 + (-1 / 2) * L2) +
      (1 / 2 + t1) * (1 / 2 + t2) * Real.exp ((1 / 2) * L1 + (1 / 2) * L2) := by
  have hp1 : 0 ≤ 1 / 2 - t1 := by linarith
  have hq1 : 0 ≤ 1 / 2 + t1 := by linarith
  have hpq1 : (1 / 2 - t1) + (1 / 2 + t1) = 1 := by ring
  have hp2 : 0 ≤ 1 / 2 - t2 := by linarith
  have hq2 : 0 ≤ 1 / 2 + t2 := by linarith
  have hpq2 : (1 / 2 - t2) + (1 / 2 + t2) = 1 := by ring
  have hstep1 : Real.exp (t1 * L1 + t2 * L2) ≤
      (1 / 2 - t1) * Real.exp ((-1 / 2) * L1 + t2 * L2) +
      (1 / 2 + t1) * Real.exp ((1 / 2) * L1 + t2 * L2) := by
    have heq : t1 * L1 + t2 * L2 =
        (1 / 2 - t1) * ((-1 / 2) * L1 + t2 * L2) + (1 / 2 + t1) * ((1 / 2) * L1 + t2 * L2) := by ring
    rw [heq]; exact exp_combo_le hp1 hq1 hpq1
  have hstep2a : Real.exp ((-1 / 2) * L1 + t2 * L2) ≤
      (1 / 2 - t2) * Real.exp ((-1 / 2) * L1 + (-1 / 2) * L2) +
      (1 / 2 + t2) * Real.exp ((-1 / 2) * L1 + (1 / 2) * L2) := by
    have heq : (-1 / 2) * L1 + t2 * L2 =
        (1 / 2 - t2) * ((-1 / 2) * L1 + (-1 / 2) * L2) +
        (1 / 2 + t2) * ((-1 / 2) * L1 + (1 / 2) * L2) := by ring
    rw [heq]; exact exp_combo_le hp2 hq2 hpq2
  have hstep2b : Real.exp ((1 / 2) * L1 + t2 * L2) ≤
      (1 / 2 - t2) * Real.exp ((1 / 2) * L1 + (-1 / 2) * L2) +
      (1 / 2 + t2) * Real.exp ((1 / 2) * L1 + (1 / 2) * L2) := by
    have heq : (1 / 2) * L1 + t2 * L2 =
        (1 / 2 - t2) * ((1 / 2) * L1 + (-1 / 2) * L2) +
        (1 / 2 + t2) * ((1 / 2) * L1 + (1 / 2) * L2) := by ring
    rw [heq]; exact exp_combo_le hp2 hq2 hpq2
  nlinarith

private theorem exp_half_mm_lt {X Y q : ℝ} (hX : 0 < X) (hY : 0 < Y) (hq : 0 < q)
    (h : 1 < q ^ 2 * (X * Y)) :
    Real.exp ((-1 / 2) * Real.log X + (-1 / 2) * Real.log Y) < q := by
  have he : 0 < Real.exp ((-1 / 2) * Real.log X + (-1 / 2) * Real.log Y) := Real.exp_pos _
  have hsq : (Real.exp ((-1 / 2) * Real.log X + (-1 / 2) * Real.log Y)) ^ 2 * (X * Y) = 1 := by
    rw [sq, ← Real.exp_add,
      show ((-1 / 2) * Real.log X + (-1 / 2) * Real.log Y) +
        ((-1 / 2) * Real.log X + (-1 / 2) * Real.log Y) = -Real.log X + -Real.log Y by ring,
      Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log hX, Real.exp_log hY]
    field_simp [hX.ne', hY.ne']
  have hsq_lt : (Real.exp ((-1 / 2) * Real.log X + (-1 / 2) * Real.log Y)) ^ 2 < q ^ 2 :=
    lt_of_mul_lt_mul_right (by linarith only [hsq, h]) (mul_pos hX hY).le
  nlinarith only [he, hq, hsq_lt]

private theorem exp_half_mp_lt {X Y q : ℝ} (hX : 0 < X) (hY : 0 < Y) (hq : 0 < q)
    (h : Y < q ^ 2 * X) :
    Real.exp ((-1 / 2) * Real.log X + (1 / 2) * Real.log Y) < q := by
  have he : 0 < Real.exp ((-1 / 2) * Real.log X + (1 / 2) * Real.log Y) := Real.exp_pos _
  have hsq : (Real.exp ((-1 / 2) * Real.log X + (1 / 2) * Real.log Y)) ^ 2 * X = Y := by
    rw [sq, ← Real.exp_add,
      show ((-1 / 2) * Real.log X + (1 / 2) * Real.log Y) +
        ((-1 / 2) * Real.log X + (1 / 2) * Real.log Y) = -Real.log X + Real.log Y by ring,
      Real.exp_add, Real.exp_neg, Real.exp_log hX, Real.exp_log hY]
    field_simp [hX.ne']
  have hsq_lt : (Real.exp ((-1 / 2) * Real.log X + (1 / 2) * Real.log Y)) ^ 2 < q ^ 2 :=
    lt_of_mul_lt_mul_right (by linarith only [hsq, h]) hX.le
  nlinarith only [he, hq, hsq_lt]

private theorem exp_half_pm_lt {X Y q : ℝ} (hX : 0 < X) (hY : 0 < Y) (hq : 0 < q)
    (h : X < q ^ 2 * Y) :
    Real.exp ((1 / 2) * Real.log X + (-1 / 2) * Real.log Y) < q := by
  have he : 0 < Real.exp ((1 / 2) * Real.log X + (-1 / 2) * Real.log Y) := Real.exp_pos _
  have hsq : (Real.exp ((1 / 2) * Real.log X + (-1 / 2) * Real.log Y)) ^ 2 * Y = X := by
    rw [sq, ← Real.exp_add,
      show ((1 / 2) * Real.log X + (-1 / 2) * Real.log Y) +
        ((1 / 2) * Real.log X + (-1 / 2) * Real.log Y) = Real.log X + -Real.log Y by ring,
      Real.exp_add, Real.exp_neg, Real.exp_log hX, Real.exp_log hY]
    field_simp [hY.ne']
  have hsq_lt : (Real.exp ((1 / 2) * Real.log X + (-1 / 2) * Real.log Y)) ^ 2 < q ^ 2 :=
    lt_of_mul_lt_mul_right (by linarith only [hsq, h]) hY.le
  nlinarith only [he, hq, hsq_lt]

private theorem exp_half_pp_lt {X Y q : ℝ} (hX : 0 < X) (hY : 0 < Y) (hq : 0 < q)
    (h : X * Y < q ^ 2) :
    Real.exp ((1 / 2) * Real.log X + (1 / 2) * Real.log Y) < q := by
  have he : 0 < Real.exp ((1 / 2) * Real.log X + (1 / 2) * Real.log Y) := Real.exp_pos _
  have hsq : (Real.exp ((1 / 2) * Real.log X + (1 / 2) * Real.log Y)) ^ 2 = X * Y := by
    rw [sq, ← Real.exp_add,
      show ((1 / 2) * Real.log X + (1 / 2) * Real.log Y) +
        ((1 / 2) * Real.log X + (1 / 2) * Real.log Y) = Real.log X + Real.log Y by ring,
      Real.exp_add, Real.exp_log hX, Real.exp_log hY]
  nlinarith only [he, hq, hsq, h]

private theorem four_corners_le_198 {S1 T11 T21 S2 T12 T22 : ℝ}
    (hS1 : (537 / 1000 : ℝ) < S1 ∧ S1 < 551 / 1000)
    (hT11 : (899 / 10000 : ℝ) < T11 ∧ T11 < 952 / 10000)
    (hT21 : (1985 / 100 : ℝ) < T21 ∧ T21 < 1999 / 100)
    (hS2 : (6715 / 1000 : ℝ) < S2 ∧ S2 < 6730 / 1000)
    (hT12 : (606 / 1000 : ℝ) < T12 ∧ T12 < 632 / 1000)
    (hT22 : (232 / 1000 : ℝ) < T22 ∧ T22 < 246 / 1000) :
    (Real.exp ((-1 / 2) * (2 * Real.log S1) + (-1 / 2) * (2 * Real.log S2)) +
      2 * Real.exp ((-1 / 2) * Real.log T11 + (-1 / 2) * Real.log T12) +
      2 * Real.exp ((-1 / 2) * Real.log T21 + (-1 / 2) * Real.log T22) ≤ 198 / 10) ∧
    (Real.exp ((-1 / 2) * (2 * Real.log S1) + (1 / 2) * (2 * Real.log S2)) +
      2 * Real.exp ((-1 / 2) * Real.log T11 + (1 / 2) * Real.log T12) +
      2 * Real.exp ((-1 / 2) * Real.log T21 + (1 / 2) * Real.log T22) ≤ 198 / 10) ∧
    (Real.exp ((1 / 2) * (2 * Real.log S1) + (-1 / 2) * (2 * Real.log S2)) +
      2 * Real.exp ((1 / 2) * Real.log T11 + (-1 / 2) * Real.log T12) +
      2 * Real.exp ((1 / 2) * Real.log T21 + (-1 / 2) * Real.log T22) ≤ 198 / 10) ∧
    (Real.exp ((1 / 2) * (2 * Real.log S1) + (1 / 2) * (2 * Real.log S2)) +
      2 * Real.exp ((1 / 2) * Real.log T11 + (1 / 2) * Real.log T12) +
      2 * Real.exp ((1 / 2) * Real.log T21 + (1 / 2) * Real.log T22) ≤ 198 / 10) := by
  have hS1p : 0 < S1 := by linarith [hS1.1]
  have hT11p : 0 < T11 := by linarith [hT11.1]
  have hT21p : 0 < T21 := by linarith [hT21.1]
  have hS2p : 0 < S2 := by linarith [hS2.1]
  have hT12p : 0 < T12 := by linarith [hT12.1]
  have hT22p : 0 < T22 := by linarith [hT22.1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hS : Real.exp ((-1 / 2) * (2 * Real.log S1) + (-1 / 2) * (2 * Real.log S2)) < 3 / 10 := by
      have heq : Real.exp ((-1 / 2) * (2 * Real.log S1) + (-1 / 2) * (2 * Real.log S2)) * (S1 * S2) = 1 := by
        rw [show (-1 / 2) * (2 * Real.log S1) + (-1 / 2) * (2 * Real.log S2) =
          -Real.log S1 + -Real.log S2 by ring,
          Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log hS1p, Real.exp_log hS2p]
        field_simp [hS1p.ne', hS2p.ne']
      have hprod : (537 / 1000 : ℝ) * (6715 / 1000) < S1 * S2 := by nlinarith only [hS1.1, hS2.1]
      exact lt_of_mul_lt_mul_right (by linarith only [heq, hprod]) (mul_pos hS1p hS2p).le
    have h1 := exp_half_mm_lt hT11p hT12p (by norm_num : (0 : ℝ) < 45 / 10)
      (by have : (899 / 10000 : ℝ) * (606 / 1000) < T11 * T12 := by nlinarith only [hT11.1, hT12.1]
          linarith only [this])
    have h2 := exp_half_mm_lt hT21p hT22p (by norm_num : (0 : ℝ) < 5 / 10)
      (by have : (1985 / 100 : ℝ) * (232 / 1000) < T21 * T22 := by nlinarith only [hT21.1, hT22.1]
          linarith only [this])
    linarith only [hS, h1, h2]
  · have hS : Real.exp ((-1 / 2) * (2 * Real.log S1) + (1 / 2) * (2 * Real.log S2)) < 126 / 10 := by
      have heq : Real.exp ((-1 / 2) * (2 * Real.log S1) + (1 / 2) * (2 * Real.log S2)) * S1 = S2 := by
        rw [show (-1 / 2) * (2 * Real.log S1) + (1 / 2) * (2 * Real.log S2) =
          -Real.log S1 + Real.log S2 by ring,
          Real.exp_add, Real.exp_neg, Real.exp_log hS1p, Real.exp_log hS2p]
        field_simp [hS1p.ne']
      exact lt_of_mul_lt_mul_right (by linarith only [heq, hS1.1, hS2.2]) hS1p.le
    have h1 := exp_half_mp_lt hT11p hT12p (by norm_num : (0 : ℝ) < 27 / 10)
      (by linarith only [hT11.1, hT12.2])
    have h2 := exp_half_mp_lt hT21p hT22p (by norm_num : (0 : ℝ) < 2 / 10)
      (by linarith only [hT21.1, hT22.2])
    linarith only [hS, h1, h2]
  · have hS : Real.exp ((1 / 2) * (2 * Real.log S1) + (-1 / 2) * (2 * Real.log S2)) < 1 / 10 := by
      have heq : Real.exp ((1 / 2) * (2 * Real.log S1) + (-1 / 2) * (2 * Real.log S2)) * S2 = S1 := by
        rw [show (1 / 2) * (2 * Real.log S1) + (-1 / 2) * (2 * Real.log S2) =
          Real.log S1 + -Real.log S2 by ring,
          Real.exp_add, Real.exp_neg, Real.exp_log hS1p, Real.exp_log hS2p]
        field_simp [hS2p.ne']
      exact lt_of_mul_lt_mul_right (by linarith only [heq, hS1.2, hS2.1]) hS2p.le
    have h1 := exp_half_pm_lt hT11p hT12p (by norm_num : (0 : ℝ) < 4 / 10)
      (by linarith only [hT11.2, hT12.1])
    have h2 := exp_half_pm_lt hT21p hT22p (by norm_num : (0 : ℝ) < 93 / 10)
      (by linarith only [hT21.2, hT22.1])
    linarith only [hS, h1, h2]
  · have hS : Real.exp ((1 / 2) * (2 * Real.log S1) + (1 / 2) * (2 * Real.log S2)) < 38 / 10 := by
      have heq : Real.exp ((1 / 2) * (2 * Real.log S1) + (1 / 2) * (2 * Real.log S2)) = S1 * S2 := by
        rw [show (1 / 2) * (2 * Real.log S1) + (1 / 2) * (2 * Real.log S2) =
          Real.log S1 + Real.log S2 by ring,
          Real.exp_add, Real.exp_log hS1p, Real.exp_log hS2p]
      rw [heq]; nlinarith only [hS1.1, hS1.2, hS2.1, hS2.2]
    have h1 := exp_half_pp_lt hT11p hT12p (by norm_num : (0 : ℝ) < 3 / 10)
      (by nlinarith only [hT11.1, hT11.2, hT12.1, hT12.2])
    have h2 := exp_half_pp_lt hT21p hT22p (by norm_num : (0 : ℝ) < 23 / 10)
      (by nlinarith only [hT21.1, hT21.2, hT22.1, hT22.2])
    linarith only [hS, h1, h2]

private theorem bilinear_sum_lt_20 {S1 T11 T21 S2 T12 T22 t1 t2 : ℝ}
    (hS1 : (537 / 1000 : ℝ) < S1 ∧ S1 < 551 / 1000)
    (hT11 : (899 / 10000 : ℝ) < T11 ∧ T11 < 952 / 10000)
    (hT21 : (1985 / 100 : ℝ) < T21 ∧ T21 < 1999 / 100)
    (hS2 : (6715 / 1000 : ℝ) < S2 ∧ S2 < 6730 / 1000)
    (hT12 : (606 / 1000 : ℝ) < T12 ∧ T12 < 632 / 1000)
    (hT22 : (232 / 1000 : ℝ) < T22 ∧ T22 < 246 / 1000)
    (ht1 : -1 / 2 ≤ t1 ∧ t1 ≤ 1 / 2) (ht2 : -1 / 2 ≤ t2 ∧ t2 ≤ 1 / 2) :
    Real.exp (t1 * (2 * Real.log S1) + t2 * (2 * Real.log S2)) +
      2 * Real.exp (t1 * Real.log T11 + t2 * Real.log T12) +
      2 * Real.exp (t1 * Real.log T21 + t2 * Real.log T22) < 20 := by
  have hbS := exp_bilinear_le (L1 := 2 * Real.log S1) (L2 := 2 * Real.log S2) ht1 ht2
  have hb1 := exp_bilinear_le (L1 := Real.log T11) (L2 := Real.log T12) ht1 ht2
  have hb2 := exp_bilinear_le (L1 := Real.log T21) (L2 := Real.log T22) ht1 ht2
  obtain ⟨hc_mm, hc_mp, hc_pm, hc_pp⟩ := four_corners_le_198 hS1 hT11 hT21 hS2 hT12 hT22
  have hw_mm : 0 ≤ (1 / 2 - t1) * (1 / 2 - t2) := by nlinarith only [ht1.2, ht2.2]
  have hw_mp : 0 ≤ (1 / 2 - t1) * (1 / 2 + t2) := by nlinarith only [ht1.2, ht2.1]
  have hw_pm : 0 ≤ (1 / 2 + t1) * (1 / 2 - t2) := by nlinarith only [ht1.1, ht2.2]
  have hw_pp : 0 ≤ (1 / 2 + t1) * (1 / 2 + t2) := by nlinarith only [ht1.1, ht2.1]
  have hm1 := mul_le_mul_of_nonneg_left hc_mm hw_mm
  have hm2 := mul_le_mul_of_nonneg_left hc_mp hw_mp
  have hm3 := mul_le_mul_of_nonneg_left hc_pm hw_pm
  have hm4 := mul_le_mul_of_nonneg_left hc_pp hw_pp
  have hw_sum : (1 / 2 - t1) * (1 / 2 - t2) + (1 / 2 - t1) * (1 / 2 + t2) +
      (1 / 2 + t1) * (1 / 2 - t2) + (1 / 2 + t1) * (1 / 2 + t2) = 1 := by ring
  linarith only [hbS, hb1, hb2, hm1, hm2, hm3, hm4, hw_sum]

-- Exhaustive 243-point classification of norm-1 elements with ∑ x_i^2 ≤ 3
private theorem small_units_decide :
    ∀ f0 f1 f2 f3 f4 : Fin 3,
      let x0 : ℤ := (f0 : ℤ) - 1
      let x1 : ℤ := (f1 : ℤ) - 1
      let x2 : ℤ := (f2 : ℤ) - 1
      let x3 : ℤ := (f3 : ℤ) - 1
      let x4 : ℤ := (f4 : ℤ) - 1
      x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2 ≤ 3 →
      z5Norm (x0, x1, x2, x3, x4) = 1 →
      (x0, x1, x2, x3, x4) = z5One ∨
      (x0, x1, x2, x3, x4) = e2 ∨
      (x0, x1, x2, x3, x4) = (1, 1, 0, 1, 0) ∨
      (x0, x1, x2, x3, x4) = (-1, 0, 1, 1, 0) := by decide

private theorem small_unit_word {x : Z5}
    (hsq : x.1 ^ 2 + x.2.1 ^ 2 + x.2.2.1 ^ 2 + x.2.2.2.1 ^ 2 + x.2.2.2.2 ^ 2 ≤ 3)
    (hnorm : z5Norm x = 1) :
    ∃ m0 n0 : ℤ, x = z5Mul (z5ZPow e1 e1i m0) (z5ZPow e2 e2i n0) := by
  rcases x with ⟨x0, x1, x2, x3, x4⟩
  dsimp only at hsq
  have hx0 : -1 ≤ x0 ∧ x0 ≤ 1 := by constructor <;> nlinarith
  have hx1 : -1 ≤ x1 ∧ x1 ≤ 1 := by constructor <;> nlinarith
  have hx2 : -1 ≤ x2 ∧ x2 ≤ 1 := by constructor <;> nlinarith
  have hx3 : -1 ≤ x3 ∧ x3 ≤ 1 := by constructor <;> nlinarith
  have hx4 : -1 ≤ x4 ∧ x4 ≤ 1 := by constructor <;> nlinarith
  let f0 : Fin 3 := ⟨(x0 + 1).toNat, by omega⟩
  let f1 : Fin 3 := ⟨(x1 + 1).toNat, by omega⟩
  let f2 : Fin 3 := ⟨(x2 + 1).toNat, by omega⟩
  let f3 : Fin 3 := ⟨(x3 + 1).toNat, by omega⟩
  let f4 : Fin 3 := ⟨(x4 + 1).toNat, by omega⟩
  have hf0 : (f0 : ℤ) - 1 = x0 := by simp only [f0]; omega
  have hf1 : (f1 : ℤ) - 1 = x1 := by simp only [f1]; omega
  have hf2 : (f2 : ℤ) - 1 = x2 := by simp only [f2]; omega
  have hf3 : (f3 : ℤ) - 1 = x3 := by simp only [f3]; omega
  have hf4 : (f4 : ℤ) - 1 = x4 := by simp only [f4]; omega
  have hchk := small_units_decide f0 f1 f2 f3 f4
  dsimp only at hchk
  rw [hf0, hf1, hf2, hf3, hf4] at hchk
  rcases hchk hsq hnorm with h | h | h | h
  · exact ⟨0, 0, by rw [h]; decide⟩
  · exact ⟨0, 1, by rw [h]; decide⟩
  · exact ⟨-1, 1, by rw [h]; decide⟩
  · exact ⟨1, -2, by rw [h]; decide⟩

private theorem parseval_bound_le_3 {a r : ℝ} (ha_lo : (287 / 250 : ℝ) < a)
    (ha5 : a ^ 5 = 2) (hr2 : r ^ 2 = 5) {x : Z5}
    (hP : (S0 a x) ^ 2 + 2 * Temb a r x + 2 * Temb a (-r) x < 20) :
    x.1 ^ 2 + x.2.1 ^ 2 + x.2.2.1 ^ 2 + x.2.2.2.1 ^ 2 + x.2.2.2.2 ^ 2 ≤ 3 := by
  rw [parseval_id ha5 hr2] at hP
  have ha1 : (1 : ℝ) ≤ a := by linarith only [ha_lo]
  have ha2 : (1 : ℝ) ≤ a ^ 2 := by nlinarith only [ha1]
  have ha3 : (1 : ℝ) ≤ a ^ 3 := by rw [show a ^ 3 = a * a ^ 2 by ring]; nlinarith only [ha1, ha2]
  have ha4 : (1 : ℝ) ≤ a ^ 4 := by rw [show a ^ 4 = (a ^ 2) ^ 2 by ring]; nlinarith only [ha2]
  have h1 : (x.2.1 : ℝ) ^ 2 ≤ (x.2.1 : ℝ) ^ 2 * a ^ 2 := by nlinarith only [ha2, sq_nonneg (x.2.1 : ℝ)]
  have h2 : (x.2.2.1 : ℝ) ^ 2 ≤ (x.2.2.1 : ℝ) ^ 2 * a ^ 4 := by nlinarith only [ha4, sq_nonneg (x.2.2.1 : ℝ)]
  have h3 : (x.2.2.2.1 : ℝ) ^ 2 ≤ 2 * (x.2.2.2.1 : ℝ) ^ 2 * a := by nlinarith only [ha1, sq_nonneg (x.2.2.2.1 : ℝ)]
  have h4 : (x.2.2.2.2 : ℝ) ^ 2 ≤ 2 * (x.2.2.2.2 : ℝ) ^ 2 * a ^ 3 := by nlinarith only [ha3, sq_nonneg (x.2.2.2.2 : ℝ)]
  have hlt4_r : ((x.1 ^ 2 + x.2.1 ^ 2 + x.2.2.1 ^ 2 + x.2.2.2.1 ^ 2 + x.2.2.2.2 ^ 2 : ℤ) : ℝ) < 4 := by
    push_cast; linarith only [hP, h1, h2, h3, h4]
  have hlt4_z : x.1 ^ 2 + x.2.1 ^ 2 + x.2.2.1 ^ 2 + x.2.2.2.1 ^ 2 + x.2.2.2.2 ^ 2 < 4 := by
    exact_mod_cast hlt4_r
  omega

-- Main Dirichlet unit classification for positive-S0 units
private theorem pos_unit_in_e1_e2 {a r : ℝ}
    (ha_lo : (287 / 250 : ℝ) < a) (ha_hi : a < 1149 / 1000) (ha5 : a ^ 5 = 2)
    (hr_lo : (559 / 250 : ℝ) < r) (hr_hi : r < 2237 / 1000) (hr2 : r ^ 2 = 5)
    {u v : Z5} (huv : z5Mul u v = z5One) (hS0_pos : 0 < S0 a u) :
    ∃ m n : ℤ, u = z5Mul (z5ZPow e1 e1i m) (z5ZPow e2 e2i n) := by
  have hr2' : (-r) ^ 2 = 5 := by linear_combination hr2
  have hT1_pos : ∀ {x y : Z5}, z5Mul x y = z5One → 0 < Temb a r x := by
    intro x y hxy
    have hnn := Temb_nonneg (a := a) (by linarith only [hr_lo] : -5 ≤ r) x
    have hmul : Temb a r x * Temb a r y = 1 := by rw [← Temb_mul ha5 hr2, hxy, Temb_one]
    have hne : Temb a r x ≠ 0 := fun h0 => by rw [h0, zero_mul] at hmul; norm_num at hmul
    exact lt_of_le_of_ne hnn hne.symm
  have hT2_pos : ∀ {x y : Z5}, z5Mul x y = z5One → 0 < Temb a (-r) x := by
    intro x y hxy
    have hnn := Temb_nonneg (a := a) (by linarith only [hr_hi] : -5 ≤ -r) x
    have hmul : Temb a (-r) x * Temb a (-r) y = 1 := by rw [← Temb_mul ha5 hr2', hxy, Temb_one]
    have hne : Temb a (-r) x ≠ 0 := fun h0 => by rw [h0, zero_mul] at hmul; norm_num at hmul
    exact lt_of_le_of_ne hnn hne.symm
  have hunit_norm1 : ∀ {x y : Z5}, z5Mul x y = z5One → 0 < S0 a x → z5Norm x = 1 := by
    intro x y hxy hx_pos
    have h1 := norm_product ha5 hr2 x
    have h2 := norm_product ha5 hr2 y
    have hprod_r : (z5Norm x : ℝ) * (z5Norm y : ℝ) = 1 := by
      rw [← h1, ← h2]
      calc (S0 a x * Temb a r x * Temb a (-r) x) * (S0 a y * Temb a r y * Temb a (-r) y)
          = (S0 a x * S0 a y) * (Temb a r x * Temb a r y) * (Temb a (-r) x * Temb a (-r) y) := by ring
        _ = S0 a (z5Mul x y) * Temb a r (z5Mul x y) * Temb a (-r) (z5Mul x y) := by
            rw [S0_mul ha5, Temb_mul ha5 hr2, Temb_mul ha5 hr2']
        _ = 1 := by rw [hxy, S0_one, Temb_one, Temb_one]; ring
    have hprod_z : z5Norm x * z5Norm y = 1 := by exact_mod_cast hprod_r
    have hpos_r : (0 : ℝ) < (z5Norm x : ℝ) := by
      rw [← h1]; exact mul_pos (mul_pos hx_pos (hT1_pos hxy)) (hT2_pos hxy)
    have hpos_z : 0 < z5Norm x := by exact_mod_cast hpos_r
    exact Int.eq_one_of_mul_eq_one_right (by omega) hprod_z
  obtain ⟨hS1l, hS1h⟩ := u1_S0_bounds ha_lo ha_hi
  obtain ⟨hT11l, hT11h⟩ := u1_T1_bounds ha_lo ha_hi hr_lo hr_hi
  obtain ⟨hT21l, hT21h⟩ := u1_T2_bounds ha_lo ha_hi hr_lo hr_hi
  obtain ⟨hS2l, hS2h⟩ := u2_S0_bounds ha_lo ha_hi
  obtain ⟨hT12l, hT12h⟩ := u2_T1_bounds ha_lo ha_hi hr_lo hr_hi
  obtain ⟨hT22l, hT22h⟩ := u2_T2_bounds ha_lo ha_hi hr_lo hr_hi
  set S1 := S0 a u1
  set T11 := Temb a r u1
  set T21 := Temb a (-r) u1
  set S2 := S0 a u2
  set T12 := Temb a r u2
  set T22 := Temb a (-r) u2
  have hS1p : 0 < S1 := by linarith only [hS1l]
  have hT11p : 0 < T11 := by linarith only [hT11l]
  have hT21p : 0 < T21 := by linarith only [hT21l]
  have hS2p : 0 < S2 := by linarith only [hS2l]
  have hT12p : 0 < T12 := by linarith only [hT12l]
  have hT22p : 0 < T22 := by linarith only [hT22l]
  have hlogS1 : Real.log S1 < 0 := Real.log_neg hS1p (by linarith only [hS1h])
  have hlogS2 : 0 < Real.log S2 := Real.log_pos (by linarith only [hS2l])
  have hlogT11 : Real.log T11 < 0 := Real.log_neg hT11p (by linarith only [hT11h])
  have hlogT12 : Real.log T12 < 0 := Real.log_neg hT12p (by linarith only [hT12h])
  set det : ℝ := Real.log S1 * Real.log T12 - Real.log S2 * Real.log T11
  have hdet : 0 < det := by dsimp only [det]; nlinarith only [hlogS1, hlogS2, hlogT11, hlogT12]
  have hdet_ne : det ≠ 0 := hdet.ne'
  set lam1 : ℝ := (Real.log (S0 a u) * Real.log T12 - Real.log (Temb a r u) * Real.log S2) / det
  set lam2 : ℝ := (Real.log S1 * Real.log (Temb a r u) - Real.log T11 * Real.log (S0 a u)) / det
  have hlamS : lam1 * Real.log S1 + lam2 * Real.log S2 = Real.log (S0 a u) := by
    dsimp only [lam1, lam2]; field_simp [hdet_ne]; dsimp only [det]; ring
  have hlamT1 : lam1 * Real.log T11 + lam2 * Real.log T12 = Real.log (Temb a r u) := by
    dsimp only [lam1, lam2]; field_simp [hdet_ne]; dsimp only [det]; ring
  let k1 : ℤ := -⌊lam1 + 1 / 2⌋
  let k2 : ℤ := -⌊lam2 + 1 / 2⌋
  set t1 : ℝ := lam1 + (k1 : ℝ)
  set t2 : ℝ := lam2 + (k2 : ℝ)
  have ht1 : -1 / 2 ≤ t1 ∧ t1 ≤ 1 / 2 := by
    have hfl := Int.floor_le (lam1 + 1 / 2)
    have hfu := Int.lt_floor_add_one (lam1 + 1 / 2)
    have hk1 : (k1 : ℝ) = -(⌊lam1 + 1 / 2⌋ : ℝ) := by dsimp only [k1]; push_cast; ring
    constructor <;> linarith only [hfl, hfu, hk1]
  have ht2 : -1 / 2 ≤ t2 ∧ t2 ≤ 1 / 2 := by
    have hfl := Int.floor_le (lam2 + 1 / 2)
    have hfu := Int.lt_floor_add_one (lam2 + 1 / 2)
    have hk2 : (k2 : ℝ) = -(⌊lam2 + 1 / 2⌋ : ℝ) := by dsimp only [k2]; push_cast; ring
    constructor <;> linarith only [hfl, hfu, hk2]
  set u' : Z5 := z5Mul u (z5Mul (z5ZPow u1 u1i k1) (z5ZPow u2 u2i k2))
  set v' : Z5 := z5Mul v (z5Mul (z5ZPow u1 u1i (-k1)) (z5ZPow u2 u2i (-k2)))
  have hu'v' : z5Mul u' v' = z5One := by
    dsimp only [u', v']
    have h1 : z5Mul (z5ZPow u1 u1i k1) (z5ZPow u1 u1i (-k1)) = z5One := by
      rw [← z5ZPow_add u1_mul_inv, add_neg_cancel]; rfl
    have h2 : z5Mul (z5ZPow u2 u2i k2) (z5ZPow u2 u2i (-k2)) = z5One := by
      rw [← z5ZPow_add u2_mul_inv, add_neg_cancel]; rfl
    rw [z5Mul_four u, z5Mul_four (z5ZPow u1 u1i k1), huv, h1, h2, z5One_mul, z5One_mul]
  have hS0'_eq : S0 a u' = S0 a u * S1 ^ k1 * S2 ^ k2 := by
    dsimp only [u', S1, S2]
    rw [S0_mul ha5, S0_mul ha5, S0_zpow ha5 u1_mul_inv, S0_zpow ha5 u2_mul_inv, mul_assoc]
  have hS0'_pos : 0 < S0 a u' := by
    rw [hS0'_eq]; exact mul_pos (mul_pos hS0_pos (zpow_pos hS1p k1)) (zpow_pos hS2p k2)
  have hT1'_eq : Temb a r u' = Temb a r u * T11 ^ k1 * T12 ^ k2 := by
    dsimp only [u', T11, T12]
    rw [Temb_mul ha5 hr2, Temb_mul ha5 hr2, Temb_zpow ha5 hr2 u1_mul_inv,
      Temb_zpow ha5 hr2 u2_mul_inv, mul_assoc]
  have hT1'_pos : 0 < Temb a r u' := hT1_pos hu'v'
  have hT2'_pos : 0 < Temb a (-r) u' := hT2_pos hu'v'
  have hnorm_u' : z5Norm u' = 1 := hunit_norm1 hu'v' hS0'_pos
  have hlog_sum0 : ∀ {x : Z5}, 0 < S0 a x → 0 < Temb a r x → 0 < Temb a (-r) x → z5Norm x = 1 →
      Real.log (S0 a x) + Real.log (Temb a r x) + Real.log (Temb a (-r) x) = 0 := by
    intro x hxs hxt1 hxt2 hxn
    have hprod : S0 a x * Temb a r x * Temb a (-r) x = 1 := by
      rw [norm_product ha5 hr2, hxn]; norm_num
    have h := congrArg Real.log hprod
    rw [Real.log_mul (mul_pos hxs hxt1).ne' hxt2.ne', Real.log_mul hxs.ne' hxt1.ne',
      Real.log_one] at h
    exact h
  have hsum_u' := hlog_sum0 hS0'_pos hT1'_pos hT2'_pos hnorm_u'
  have hsum_u1 := hlog_sum0 hS1p hT11p hT21p (by decide : z5Norm u1 = 1)
  have hsum_u2 := hlog_sum0 hS2p hT12p hT22p (by decide : z5Norm u2 = 1)
  have hlogS' : Real.log (S0 a u') = t1 * Real.log S1 + t2 * Real.log S2 := by
    rw [hS0'_eq, Real.log_mul (mul_pos hS0_pos (zpow_pos hS1p k1)).ne' (zpow_pos hS2p k2).ne',
      Real.log_mul hS0_pos.ne' (zpow_pos hS1p k1).ne', Real.log_zpow, Real.log_zpow]
    dsimp only [t1, t2]; linarith only [hlamS]
  have hlogT1' : Real.log (Temb a r u') = t1 * Real.log T11 + t2 * Real.log T12 := by
    have hTu_pos : 0 < Temb a r u := hT1_pos huv
    rw [hT1'_eq, Real.log_mul (mul_pos hTu_pos (zpow_pos hT11p k1)).ne' (zpow_pos hT12p k2).ne',
      Real.log_mul hTu_pos.ne' (zpow_pos hT11p k1).ne', Real.log_zpow, Real.log_zpow]
    dsimp only [t1, t2]; linarith only [hlamT1]
  have hlogT2' : Real.log (Temb a (-r) u') = t1 * Real.log T21 + t2 * Real.log T22 := by
    have h1 : Real.log T21 = -Real.log S1 - Real.log T11 := by linarith only [hsum_u1]
    have h2 : Real.log T22 = -Real.log S2 - Real.log T12 := by linarith only [hsum_u2]
    rw [h1, h2]; linarith only [hsum_u', hlogS', hlogT1']
  have hP_lt20 : (S0 a u') ^ 2 + 2 * Temb a r u' + 2 * Temb a (-r) u' < 20 := by
    have hSsq : (S0 a u') ^ 2 = Real.exp (t1 * (2 * Real.log S1) + t2 * (2 * Real.log S2)) := by
      rw [show t1 * (2 * Real.log S1) + t2 * (2 * Real.log S2) =
        Real.log (S0 a u') + Real.log (S0 a u') by linarith only [hlogS'],
        Real.exp_add, Real.exp_log hS0'_pos, sq]
    have hT1e : Temb a r u' = Real.exp (t1 * Real.log T11 + t2 * Real.log T12) := by
      rw [← hlogT1', Real.exp_log hT1'_pos]
    have hT2e : Temb a (-r) u' = Real.exp (t1 * Real.log T21 + t2 * Real.log T22) := by
      rw [← hlogT2', Real.exp_log hT2'_pos]
    rw [hSsq, hT1e, hT2e]
    exact bilinear_sum_lt_20 ⟨hS1l, hS1h⟩ ⟨hT11l, hT11h⟩ ⟨hT21l, hT21h⟩
      ⟨hS2l, hS2h⟩ ⟨hT12l, hT12h⟩ ⟨hT22l, hT22h⟩ ht1 ht2
  have hsum_sq_le3 := parseval_bound_le_3 ha_lo ha5 hr2 hP_lt20
  obtain ⟨m0, n0, hu'_word⟩ := small_unit_word hsum_sq_le3 hnorm_u'
  refine ⟨m0 + k1, n0 - 2 * k1 + k2, ?_⟩
  have hu_recover : u = z5Mul u' (z5Mul (z5ZPow u1 u1i (-k1)) (z5ZPow u2 u2i (-k2))) := by
    dsimp only [u']
    have h1 : z5Mul (z5ZPow u1 u1i k1) (z5ZPow u1 u1i (-k1)) = z5One := by
      rw [← z5ZPow_add u1_mul_inv, add_neg_cancel]; rfl
    have h2 : z5Mul (z5ZPow u2 u2i k2) (z5ZPow u2 u2i (-k2)) = z5One := by
      rw [← z5ZPow_add u2_mul_inv, add_neg_cancel]; rfl
    rw [z5Mul_assoc, z5Mul_four, h1, h2, z5One_mul, z5Mul_one]
  rw [hu_recover, hu'_word, z5ZPow_u1 (-k1), z5ZPow_u2 (-k2), neg_neg k1, neg_neg k2]
  have hm_eq : z5ZPow e1 e1i (m0 + k1) = z5Mul (z5ZPow e1 e1i m0) (z5ZPow e1 e1i k1) :=
    z5ZPow_add e1_mul_inv m0 k1
  have hn_eq : z5ZPow e2 e2i (n0 - 2 * k1 + k2) =
      z5Mul (z5ZPow e2 e2i n0) (z5Mul (z5ZPow e2 e2i (2 * -k1)) (z5ZPow e2 e2i k2)) := by
    rw [show n0 - 2 * k1 + k2 = n0 + (2 * -k1 + k2) by ring,
      z5ZPow_add e2_mul_inv, z5ZPow_add e2_mul_inv]
  rw [hm_eq, hn_eq, z5Mul_assoc (z5ZPow e1 e1i k1), z5Mul_four]

private theorem word_to_coset (m n : ℤ) (neg : Bool) :
    ∃ c w : Z5,
      (c = (1, 0, 0, 0, 0) ∨ c = (-1, 0, 0, 0, 0) ∨
       c = (1, 2, 0, -1, -1) ∨ c = (-1, -2, 0, 1, 1) ∨
       c = (-1, 1, 0, 0, 0) ∨ c = (1, -1, 0, 0, 0) ∨
       c = (-3, -1, 2, 1, 0) ∨ c = (3, 1, -2, -1, 0)) ∧
      (if neg then z5Neg (z5Mul (z5ZPow e1 e1i m) (z5ZPow e2 e2i n))
       else z5Mul (z5ZPow e1 e1i m) (z5ZPow e2 e2i n)) = z5Mul c (z5Mul w w) := by
  let q1 : ℤ := m / 2
  let r1 : ℤ := m % 2
  let q2 : ℤ := n / 2
  let r2 : ℤ := n % 2
  have hm : m = r1 + (q1 + q1) := by dsimp only [q1, r1]; omega
  have hn : n = r2 + (q2 + q2) := by dsimp only [q2, r2]; omega
  have hr1 : r1 = 0 ∨ r1 = 1 := by dsimp only [r1]; omega
  have hr2 : r2 = 0 ∨ r2 = 1 := by dsimp only [r2]; omega
  let c0 : Z5 := z5Mul (z5ZPow e1 e1i r1) (z5ZPow e2 e2i r2)
  let w : Z5 := z5Mul (z5ZPow e1 e1i q1) (z5ZPow e2 e2i q2)
  have hpos_eq : z5Mul (z5ZPow e1 e1i m) (z5ZPow e2 e2i n) = z5Mul c0 (z5Mul w w) := by
    rw [hm, hn, z5ZPow_add e1_mul_inv, z5ZPow_add e1_mul_inv,
      z5ZPow_add e2_mul_inv, z5ZPow_add e2_mul_inv]
    dsimp only [c0, w]
    rw [z5Mul_four (z5ZPow e1 e1i r1), z5Mul_four (z5ZPow e1 e1i q1)]
  have hc0_mem : c0 = (1, 0, 0, 0, 0) ∨ c0 = (1, 2, 0, -1, -1) ∨
      c0 = (-1, 1, 0, 0, 0) ∨ c0 = (-3, -1, 2, 1, 0) := by
    dsimp only [c0]
    rcases hr1 with h1 | h1 <;> rcases hr2 with h2 | h2 <;> rw [h1, h2]
    · left; decide
    · right; right; left; decide
    · right; left; decide
    · right; right; right; decide
  cases neg with
  | false =>
    refine ⟨c0, w, ?_, by simp only [Bool.false_eq_true, ↓reduceIte]; exact hpos_eq⟩
    rcases hc0_mem with h | h | h | h
    · left; exact h
    · right; right; left; exact h
    · right; right; right; right; left; exact h
    · right; right; right; right; right; right; left; exact h
  | true =>
    refine ⟨z5Neg c0, w, ?_, by simp only [↓reduceIte, z5Neg_mul, hpos_eq]⟩
    rcases hc0_mem with h | h | h | h
    · right; left; rw [h]; decide
    · right; right; right; left; rw [h]; decide
    · right; right; right; right; right; left; rw [h]; decide
    · right; right; right; right; right; right; right; rw [h]; decide

end CertJHelpers

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H1_R3_H1_R1_H2_R1.H2 := by
  intro u0 u1_ u2_ u3_ u4_ v0 v1 v2 v3 v4 h0 h1 h2 h3 h4
  obtain ⟨a, ha_lo, ha_hi, ha5⟩ := exists_alpha
  obtain ⟨r, hr_lo, hr_hi, hr2⟩ := exists_sqrt5
  let u : Z5 := (u0, u1_, u2_, u3_, u4_)
  let v : Z5 := (v0, v1, v2, v3, v4)
  have huv : z5Mul u v = z5One := by
    simp only [z5Mul, z5One, u, v, Prod.mk.injEq]
    exact ⟨h0, h1, h2, h3, h4⟩
  have hS0_ne : S0 a u ≠ 0 := by
    intro hzero
    have hm : S0 a u * S0 a v = 1 := by rw [← S0_mul ha5, huv, S0_one]
    rw [hzero, zero_mul] at hm
    norm_num at hm
  have hcoset : ∃ c w : Z5,
      (c = (1, 0, 0, 0, 0) ∨ c = (-1, 0, 0, 0, 0) ∨
       c = (1, 2, 0, -1, -1) ∨ c = (-1, -2, 0, 1, 1) ∨
       c = (-1, 1, 0, 0, 0) ∨ c = (1, -1, 0, 0, 0) ∨
       c = (-3, -1, 2, 1, 0) ∨ c = (3, 1, -2, -1, 0)) ∧
      u = z5Mul c (z5Mul w w) := by
    rcases lt_or_gt_of_ne hS0_ne with hneg | hpos
    · have huv_neg : z5Mul (z5Neg u) (z5Neg v) = z5One := by rw [z5Neg_mul_neg, huv]
      have hS0_neg_pos : 0 < S0 a (z5Neg u) := by rw [S0_neg]; linarith
      obtain ⟨m, n, hword⟩ := pos_unit_in_e1_e2 ha_lo ha_hi ha5 hr_lo hr_hi hr2 huv_neg hS0_neg_pos
      obtain ⟨c, w, hc, hcw⟩ := word_to_coset m n true
      refine ⟨c, w, hc, ?_⟩
      simp only [↓reduceIte] at hcw
      rw [← hword, z5Neg_neg] at hcw
      exact hcw
    · obtain ⟨m, n, hword⟩ := pos_unit_in_e1_e2 ha_lo ha_hi ha5 hr_lo hr_hi hr2 huv hpos
      obtain ⟨c, w, hc, hcw⟩ := word_to_coset m n false
      refine ⟨c, w, hc, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte] at hcw
      rw [← hword] at hcw
      exact hcw
  obtain ⟨⟨c0, c1, c2, c3, c4⟩, ⟨w0, w1, w2, w3, w4⟩, hc, hu_eq⟩ := hcoset
  refine ⟨c0, c1, c2, c3, c4, w0, w1, w2, w3, w4, ?_, ?_⟩
  · simp only [Prod.mk.injEq] at hc
    exact hc
  · simp only [u, z5Mul, Prod.mk.injEq] at hu_eq
    rcases hu_eq with ⟨hu0, hu1, hu2, hu3, hu4⟩
    dsimp only
    exact ⟨by linear_combination hu0, by linear_combination hu1, by linear_combination hu2,
      by linear_combination hu3, by linear_combination hu4⟩
