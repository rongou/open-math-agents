import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Second fundamental form of Brieskorn manifolds

Source: https://mathoverflow.net/questions/496095
Credit: @yhay81

For `d = n + 1 ≥ 2`, consider the Brieskorn manifold
`M_d = {z ∈ ℂ^d : ∑ |z_j|^2 = 1, ∑_{j=1}^{d-1} z_j^2 + z_d^3 = 0} ⊂ S^{2d-1} ⊂ ℂ^d`.

With the real inner product `⟨u, v⟩_ℝ = Re ∑ u_j conj(v_j)` on `ℂ^d`, the three normal
gradients to `M_d` in `ℂ^d` are `n₀ = z`, `n₁ = gradF z`, and `n₂ = I • gradF z`.
We prove that for every `z ∈ M_d` (with `t = |z_d|^2 ∈ [0, 1]`, `A = 9t^2 - 4t + 4`,
`B = A - t^3`):
1. The `3 × 3` normal Gram matrix has determinant `A * B ≥ (32/9) * (23/9) > 0`, so `M_d`
   is a regular submanifold of both `ℂ^d` and `S^{2d-1}`.
2. For every vector `v ∈ ℂ^d`, the second fundamental forms `II_S` (in `S^{2d-1}`) and
   `II_C = II_S - ‖v‖^2 • z` (in `ℂ^d`) are explicitly given in the normal frame by
   the inverse `2 × 2` Gram matrix, satisfy the Gauss-Weingarten normal equations, and
   obey the explicit dimension-independent pointwise bounds
   `‖II_S(v, v)‖^2 ≤ (441 / 23) * ‖v‖^4` and `‖II_C(v, v)‖^2 ≤ (464 / 23) * ‖v‖^4`.
-/

namespace OMA.S_mo_496095

noncomputable def rInner {n : ℕ} (u v : Fin (n + 1) → ℂ) : ℝ :=
  ∑ j : Fin (n + 1), (u j * starRingEnd ℂ (v j)).re

noncomputable def normSqVec {n : ℕ} (u : Fin (n + 1) → ℂ) : ℝ :=
  ∑ j : Fin (n + 1), ‖u j‖ ^ 2

noncomputable def gradF {n : ℕ} (z : Fin (n + 1) → ℂ) : Fin (n + 1) → ℂ :=
  Fin.snoc (fun j : Fin n => 2 * starRingEnd ℂ (z j.castSucc))
    (3 * (starRingEnd ℂ (z (Fin.last n))) ^ 2)

noncomputable def hessF {n : ℕ} (z v : Fin (n + 1) → ℂ) : ℂ :=
  (∑ j : Fin n, 2 * (v j.castSucc) ^ 2) + 6 * z (Fin.last n) * (v (Fin.last n)) ^ 2

theorem main :
    ∀ (n : ℕ) (_ : 1 ≤ n) (z : Fin (n + 1) → ℂ),
      normSqVec z = 1 →
      (∑ j : Fin n, (z j.castSucc) ^ 2) + (z (Fin.last n)) ^ 3 = 0 →
      let n₁ := gradF z
      let n₂ := fun j => Complex.I * gradF z j
      let t := ‖z (Fin.last n)‖ ^ 2
      let A := 9 * t ^ 2 - 4 * t + 4
      let B := A - t ^ 3
      let g₁ := rInner n₁ z
      let g₂ := rInner n₂ z
      (32 / 9 : ℝ) ≤ A ∧
      (23 / 9 : ℝ) ≤ B ∧
      rInner n₁ n₁ = A ∧
      rInner n₂ n₂ = A ∧
      rInner n₁ n₂ = 0 ∧
      g₁ ^ 2 + g₂ ^ 2 = t ^ 3 ∧
      A * (A - (g₁ ^ 2 + g₂ ^ 2)) = A * B ∧
      ∀ v : Fin (n + 1) → ℂ,
        ∃ II_S II_C : Fin (n + 1) → ℂ,
          (∃ c₁ c₂ : ℝ, ∀ j,
            II_S j = (c₁ : ℂ) * (n₁ j - (g₁ : ℂ) * z j) + (c₂ : ℂ) * (n₂ j - (g₂ : ℂ) * z j)) ∧
          (∀ j, II_C j = II_S j - (normSqVec v : ℂ) * z j) ∧
          rInner II_S z = 0 ∧
          rInner II_C z = -normSqVec v ∧
          rInner II_C n₁ = -(hessF z v).re ∧
          rInner II_C n₂ = -(hessF z v).im ∧
          normSqVec II_S ≤ (441 / 23 : ℝ) * (normSqVec v) ^ 2 ∧
          normSqVec II_C ≤ (464 / 23 : ℝ) * (normSqVec v) ^ 2 := by
  sorry

end OMA.S_mo_496095
