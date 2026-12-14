import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Exact operator norm from l1^n to l2^n

Source: https://mathoverflow.net/questions/108645 (question body: mentions the space
`B(l_1^n, l_2^n)` of bounded linear operators from `l_1^n` to `l_2^n`).

For any `n ≥ 1` and any real `n × n` matrix `A : Matrix (Fin n) (Fin n) ℝ`, the maximum
Euclidean norm `‖A *ᵥ x‖₂` over the `l₁` unit ball `{x : Fin n → ℝ | ∑ j, |x j| ≤ 1}`
equals the maximum Euclidean column norm `max_{j : Fin n} ‖fun i => A i j‖₂`, and this
maximum is attained on the `l₁` unit ball.

Credit: @yhay81

Not stated here: complex interpolation spaces between `B(l_1^n, l_2^n)` and
`B(l_∞^n, l_2^n)`.
-/

namespace OMA.S_mo_108645

noncomputable def l2norm {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin n, (v i) ^ 2)

def l1norm {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, |x j|

noncomputable def colNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) : ℝ :=
  l2norm (fun i => A i j)

theorem main :
    ∀ (n : ℕ) [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ),
      let M := Finset.sup' Finset.univ Finset.univ_nonempty (colNorm A)
      (∀ x : Fin n → ℝ, l1norm x ≤ 1 → l2norm (A.mulVec x) ≤ M) ∧
      (∃ x : Fin n → ℝ, l1norm x ≤ 1 ∧ l2norm (A.mulVec x) = M) := by
  sorry

end OMA.S_mo_108645
