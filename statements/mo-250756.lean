import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A question on L_1-spaces

Source: https://mathoverflow.net/questions/250756 (question body: duality between `L_1`-spaces
and `L_∞`-spaces, whose finite-dimensional building blocks are the isometric dualities
`(ℓ_1^n)* ≅ ℓ_∞^n` and `(ℓ_∞^n)* ≅ ℓ_1^n`).
Credit: @yhay81

For `n : ℕ` and `y : Fin (n + 1) → ℝ`, let
`lInfNorm y := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (n + 1) => |y i|)` and
`lOneNorm y := ∑ i : Fin (n + 1), |y i|`. We state both finite-dimensional isometric dualities:
1. `(ℓ_1^{n+1})* ≅ ℓ_∞^{n+1}`: for all `x`, `|∑ i, x i * y i| ≤ lOneNorm x * lInfNorm y`, and
   there exists `x` with `lOneNorm x = 1` and `|∑ i, x i * y i| = lInfNorm y`.
2. `(ℓ_∞^{n+1})* ≅ ℓ_1^{n+1}`: for all `x` with `∀ i, |x i| ≤ 1`,
   `|∑ i, x i * y i| ≤ lOneNorm y`, and there exists `x` with `(∀ i, |x i| ≤ 1)` and
   `|∑ i, x i * y i| = lOneNorm y`.

Not stated here: infinite-dimensional `L_{1,λ}` / `L_{∞,μ}` spaces or optimal distortion constants
`μ(λ)`.
-/

namespace OMA.S_mo_250756

/-- The `ℓ_∞` norm on `ℝ^{n+1}`. -/
def lInfNorm {n : ℕ} (y : Fin (n + 1) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (n + 1) => |y i|)

/-- The `ℓ_1` norm on `ℝ^{n+1}`. -/
def lOneNorm {n : ℕ} (y : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i : Fin (n + 1), |y i|

theorem main :
    ∀ (n : ℕ) (y : Fin (n + 1) → ℝ),
      (∀ x : Fin (n + 1) → ℝ, |∑ i : Fin (n + 1), x i * y i| ≤ lOneNorm x * lInfNorm y) ∧
      (∃ x : Fin (n + 1) → ℝ, lOneNorm x = 1 ∧ |∑ i : Fin (n + 1), x i * y i| = lInfNorm y) ∧
      (∀ x : Fin (n + 1) → ℝ, (∀ i, |x i| ≤ 1) →
        |∑ i : Fin (n + 1), x i * y i| ≤ lOneNorm y) ∧
      (∃ x : Fin (n + 1) → ℝ, (∀ i, |x i| ≤ 1) ∧
        |∑ i : Fin (n + 1), x i * y i| = lOneNorm y) := by
  sorry

end OMA.S_mo_250756
