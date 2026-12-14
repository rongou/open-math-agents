import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Singular values of random matrices with inhomogeneous variances

Source: https://mathoverflow.net/questions/309316 (question body and comment: when all entries in
a row share a random variance `V` drawn from a distribution `p(V)` and are conditionally
independent given `V`, the entries in a row are coupled and no longer independent).
Credit: @yhay81

We model a row's shared random variance `V_i = (s i) ^ 2` with finite probability weights
`p : Fin k → ℝ` (`0 ≤ p i`, `∑ i, p i = 1`) and two conditionally i.i.d. standardized factors
`Z a, Z b` with weights `q : Fin m → ℝ` (`∑ a, q a = 1`, `∑ a, q a * Z a = 0`,
`∑ a, q a * (Z a) ^ 2 = 1`), setting `X₁(i, a, b) = s i * Z a` and `X₂(i, a, b) = s i * Z b`.
Let `μV := ∑ i, p i * (s i) ^ 2`. We state:
1. Unconditional mean and covariance vanish: `E[X₁] = 0` and `E[X₁ X₂] = 0`.
2. Unconditional second moment equals `μV`: `E[X₁²] = μV` and `E[X₂²] = μV`.
3. Covariance of squares equals the variance of `V`:
   `E[X₁² X₂²] - E[X₁²] * E[X₂²] = ∑ i, p i * ((s i) ^ 2 - μV) ^ 2 ≥ 0`,
   which vanishes if and only if `∀ i, 0 < p i → (s i) ^ 2 = μV`.

Not stated here: the limiting singular value distribution (Marchenko–Pastur / Stieltjes transform)
as the matrix size tends to infinity.
-/

namespace OMA.S_mo_309316

/-- Expectation over the product finite probability space `Fin k × Fin m × Fin m`. -/
def E {k m : ℕ} (p : Fin k → ℝ) (q : Fin m → ℝ) (f : Fin k → Fin m → Fin m → ℝ) : ℝ :=
  ∑ i : Fin k, ∑ a : Fin m, ∑ b : Fin m, p i * q a * q b * f i a b

theorem main :
    ∀ (k m : ℕ) (p s : Fin k → ℝ) (q Z : Fin m → ℝ),
      (∀ i, 0 ≤ p i) →
      (∑ i : Fin k, p i = 1) →
      (∑ a : Fin m, q a = 1) →
      (∑ a : Fin m, q a * Z a = 0) →
      (∑ a : Fin m, q a * (Z a) ^ 2 = 1) →
      let μV : ℝ := ∑ i : Fin k, p i * (s i) ^ 2
      E p q (fun i a _ => s i * Z a) = 0 ∧
      E p q (fun i a b => (s i * Z a) * (s i * Z b)) = 0 ∧
      E p q (fun i a _ => (s i * Z a) ^ 2) = μV ∧
      E p q (fun i _ b => (s i * Z b) ^ 2) = μV ∧
      E p q (fun i a b => (s i * Z a) ^ 2 * (s i * Z b) ^ 2) - μV * μV =
        ∑ i : Fin k, p i * ((s i) ^ 2 - μV) ^ 2 ∧
      0 ≤ ∑ i : Fin k, p i * ((s i) ^ 2 - μV) ^ 2 ∧
      ((∑ i : Fin k, p i * ((s i) ^ 2 - μV) ^ 2 = 0) ↔
        ∀ i : Fin k, 0 < p i → (s i) ^ 2 = μV) := by
  sorry

end OMA.S_mo_309316
