import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Elementary proof of corollary of Besicovitch projection theorem (orthogonal projections π_θ)
Source: https://mathoverflow.net/questions/480500
Credit: @yhay81

In MO 480500, `π_θ : ℝ² → ℝ` denotes the orthogonal projection in direction `θ`,
defined on `EuclideanSpace ℝ (Fin 2)` by `π_θ x = x 0 * Real.cos θ + x 1 * Real.sin θ`.

We formalize the fundamental metric and linear properties of `π_θ` for every `θ : ℝ`:
1. `π_θ` is surjective onto `ℝ`.
2. `π_θ` is 1-Lipschitz: `|π_θ x - π_θ y| ≤ ‖x - y‖` for all `x, y : EuclideanSpace ℝ (Fin 2)`.
3. Equality `|π_θ x - π_θ y| = ‖x - y‖` holds whenever `x - y = t • u_θ` for some `t : ℝ`,
   where `u_θ = WithLp.toLp 2 ![Real.cos θ, Real.sin θ]` is the unit direction vector.
-/
namespace OMA.S_mo_480500

noncomputable def unitDir (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

noncomputable def proj (θ : ℝ) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ where
  toFun x := x 0 * Real.cos θ + x 1 * Real.sin θ
  map_add' x y := by
    simp [PiLp.add_apply]
    ring
  map_smul' c x := by
    simp [PiLp.smul_apply]
    ring

theorem main :
    ∀ (θ : ℝ),
      Function.Surjective (proj θ) ∧
      (∀ (x y : EuclideanSpace ℝ (Fin 2)), |proj θ x - proj θ y| ≤ ‖x - y‖) ∧
      (∀ (x y : EuclideanSpace ℝ (Fin 2)) (t : ℝ),
        x - y = t • unitDir θ → |proj θ x - proj θ y| = ‖x - y‖) := by
  sorry

end OMA.S_mo_480500
