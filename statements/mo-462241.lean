import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Smooth regularization bound for the Itô diffusion difference estimate

Source: https://mathoverflow.net/questions/462241
Credit: @yhay81

The question asks how to rigorously derive the Itô difference estimate for
`|X_t - Y_t|` under the drift-diffusion condition
`2 ⟨z, Δb⟩ + ‖Δσ‖_F² ≤ |z| ρ(|z|)` despite the non-differentiability of
`s ↦ √s` at `0`. Comment 1 suggests mollifying `|z|` by smooth functions
`F_ε(z) → |z|` and applying Itô's formula uniformly in `ε > 0`.

This formalizes the smooth regularization `F_ε(z) = √(‖z‖² + ε²)` on `ℝ^d`:
1. `‖z‖ ≤ F_ε(z) ≤ ‖z‖ + ε` for every `ε > 0` and `z ∈ ℝ^d`;
2. The first directional derivative along `v` is `⟨∇F_ε(z), v⟩` where
   `(∇F_ε(z))_i = z_i / F_ε(z)`;
3. The second directional derivative along `v` is
   `⟨v, D²F_ε(z) v⟩ = (‖v‖² F_ε(z)² - ⟨z, v⟩²) / F_ε(z)³ ≤ ‖v‖² / F_ε(z)`;
4. Consequently, whenever `2 ⟨z, Δb⟩ + ∑_j ‖Δσ_j‖² ≤ ‖z‖ ρ(‖z‖)` with
   `0 ≤ ρ(‖z‖)`, the regularized Itô drift generator satisfies
   `⟨∇F_ε(z), Δb⟩ + (1 / 2) ∑_j ⟨Δσ_j, D²F_ε(z) Δσ_j⟩ ≤ (1 / 2) ρ(‖z‖)`
   uniformly in `ε > 0`.
-/

namespace OMA.S_mo_462241

/-- Euclidean inner product on `Fin d → ℝ`. -/
def eucInner {d : ℕ} (u v : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, u i * v i

/-- Squared Euclidean norm on `Fin d → ℝ`. -/
def eucNormSq {d : ℕ} (u : Fin d → ℝ) : ℝ :=
  eucInner u u

/-- Smooth regularization `F_ε(z) = √(‖z‖² + ε²)`. -/
noncomputable def regNorm {d : ℕ} (ε : ℝ) (z : Fin d → ℝ) : ℝ :=
  Real.sqrt (eucNormSq z + ε ^ 2)

/-- Gradient `∇F_ε(z) = z / F_ε(z)`. -/
noncomputable def gradRegNorm {d : ℕ} (ε : ℝ) (z : Fin d → ℝ) : Fin d → ℝ :=
  fun i => z i / regNorm ε z

/-- Quadratic form of the Hessian `⟨v, D²F_ε(z) v⟩`. -/
noncomputable def hessRegNorm {d : ℕ} (ε : ℝ) (z v : Fin d → ℝ) : ℝ :=
  (eucNormSq v * (regNorm ε z) ^ 2 - (eucInner z v) ^ 2) / (regNorm ε z) ^ 3

theorem main :
    ∀ (d : ℕ) (ε : ℝ), 0 < ε →
      ∀ (z : Fin d → ℝ),
        Real.sqrt (eucNormSq z) ≤ regNorm ε z ∧
        regNorm ε z ≤ Real.sqrt (eucNormSq z) + ε ∧
        (∀ (v : Fin d → ℝ),
          HasDerivAt (fun t : ℝ => regNorm ε (fun i => z i + t * v i))
            (eucInner (gradRegNorm ε z) v) 0 ∧
          HasDerivAt (fun t : ℝ => eucInner (gradRegNorm ε (fun i => z i + t * v i)) v)
            (hessRegNorm ε z v) 0 ∧
          hessRegNorm ε z v ≤ eucNormSq v / regNorm ε z) ∧
        (∀ (Δb : Fin d → ℝ) (Δσ : Fin d → Fin d → ℝ) (ρ : ℝ → ℝ),
          0 ≤ ρ (Real.sqrt (eucNormSq z)) →
          2 * eucInner z Δb + ∑ j : Fin d, eucNormSq (Δσ j) ≤
            Real.sqrt (eucNormSq z) * ρ (Real.sqrt (eucNormSq z)) →
          eucInner (gradRegNorm ε z) Δb + (1 / 2 : ℝ) * ∑ j : Fin d, hessRegNorm ε z (Δσ j) ≤
            (1 / 2 : ℝ) * ρ (Real.sqrt (eucNormSq z))) := by
  sorry

end OMA.S_mo_462241
