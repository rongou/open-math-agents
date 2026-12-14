import Mathlib.Init

namespace OMA.S_mo_141165

/-- Binomial coefficient `C(n, k)` via Pascal's recurrence. -/
def natChoose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => natChoose n k + natChoose n (k + 1)

/-- Finite sum `∑_{i=0}^{n} f i`. -/
def sumTo : Nat → (Nat → Nat) → Nat
  | 0, f => f 0
  | n + 1, f => sumTo n f + f (n + 1)

/-- The `h`-vector of a simple `n`-dimensional convex polytope, satisfying
    `h 0 = 1` and the Dehn–Sommerville symmetry `h i = h (n - i)` for `i ≤ n`. -/
structure SimplePolytopeH (n : Nat) where
  h : Nat → Nat
  h_zero : h 0 = 1
  h_symm : ∀ i, i ≤ n → h i = h (n - i)

/-- The `k`-face count `f_k = ∑_{i=0}^{n} C(i, k) * h_i` of a simple `n`-polytope. -/
def fVector (n : Nat) (P : SimplePolytopeH n) (k : Nat) : Nat :=
  sumTo n (fun i => natChoose i k * P.h i)

/-- Numerator of the Nikulin–Khovanskii upper bound `g(k, k + 1, n)` on the
    average number `f_{k+1}^k = (n - k) * f_k / f_{k+1}` of `k`-faces per `(k + 1)`-face. -/
def nikulinNum (k n : Nat) : Nat :=
  (n - k) * (natChoose (n / 2) k + natChoose ((n + 1) / 2) k)

/-- Denominator of the Nikulin–Khovanskii upper bound `g(k, k + 1, n)`. -/
def nikulinDen (k n : Nat) : Nat :=
  natChoose (n / 2) (k + 1) + natChoose ((n + 1) / 2) (k + 1)

/-- Main theorem for `mo-141165` (Right-angled polytopes):
    1. General Nikulin–Khovanskii strict inequality for every `k ≥ 1`, `n ≥ 2k + 1`,
       and simple `n`-polytope `P`: `f_{k+1}^k < g(k, k + 1, n)` with positive denominator.
    2. Exact closed form `g(k, k + 1, 2m + 1) = g(k, k + 1, 2m + 2) = (k + 1)(2m + 2 - k)/(m + 1 - k)`
       and non-increasing monotonicity of `g(k, k + 1, n)` in `n ≥ 2k + 1`.
    3. Vinberg–Potyagailo compact right-angled barrier: `f_2^1 < 5` for all `n ≥ 5`.
    4. Ideal right-angled barrier: `f_4^3 < 24` for all `n ≥ 7`.
    5. Dufour finite-volume right-angled barrier: `f_6^5 < 27` for all `n ≥ 13`.
    6. Sharpness witnesses at `n = 3` (dodecahedron) and `n = 4` (120-cell) attaining `f_2^1 = 5`. -/
theorem main :
    (∀ (k n : Nat), 1 ≤ k → 2 * k + 1 ≤ n →
      0 < nikulinDen k n ∧
      ∀ (P : SimplePolytopeH n),
        (n - k) * fVector n P k * nikulinDen k n <
          fVector n P (k + 1) * nikulinNum k n) ∧
    (∀ (k m : Nat), 1 ≤ k → k ≤ m →
      nikulinNum k (2 * m + 1) * (m + 1 - k) =
        (k + 1) * (2 * m + 2 - k) * nikulinDen k (2 * m + 1) ∧
      nikulinNum k (2 * m + 2) * (m + 1 - k) =
        (k + 1) * (2 * m + 2 - k) * nikulinDen k (2 * m + 2)) ∧
    (∀ (k n : Nat), 1 ≤ k → 2 * k + 1 ≤ n →
      nikulinNum k (n + 1) * nikulinDen k n ≤
        nikulinNum k n * nikulinDen k (n + 1)) ∧
    (∀ (n : Nat), 5 ≤ n → ∀ (P : SimplePolytopeH n),
      (n - 1) * fVector n P 1 < 5 * fVector n P 2) ∧
    (∀ (n : Nat), 7 ≤ n → ∀ (P : SimplePolytopeH n),
      (n - 3) * fVector n P 3 < 24 * fVector n P 4) ∧
    (∀ (n : Nat), 13 ≤ n → ∀ (P : SimplePolytopeH n),
      (n - 5) * fVector n P 5 < 27 * fVector n P 6) ∧
    (∃ P : SimplePolytopeH 3,
      fVector 3 P 0 = 20 ∧ fVector 3 P 1 = 30 ∧ fVector 3 P 2 = 12 ∧
      (3 - 1) * fVector 3 P 1 = 5 * fVector 3 P 2) ∧
    (∃ P : SimplePolytopeH 4,
      fVector 4 P 0 = 600 ∧ fVector 4 P 1 = 1200 ∧ fVector 4 P 2 = 720 ∧
      fVector 4 P 3 = 120 ∧ (4 - 1) * fVector 4 P 1 = 5 * fVector 4 P 2) := by
  sorry

end OMA.S_mo_141165
