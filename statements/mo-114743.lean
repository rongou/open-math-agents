import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace OMA.S_mo_114743

/--
MathOverflow 114743: Is the Poincaré / translation action on the Klein-Gordon
CCR Weyl C*-algebra strongly (norm-)continuous?

No: let `(V, σ)` be a real vector space with a bilinear skew-symmetric symplectic
form `σ : V → V → ℝ`, and let `W : V → A` be Weyl unitaries in a normed complex
algebra `A` (`NormOneClass A`) satisfying `W 0 = 1`, `‖W v‖ = 1`, and the Weyl
CCR relation `W u * W v = Complex.exp (-Complex.I * (σ u v : ℂ)) • W (u + v)`.
1. (Uniform norm separation) Whenever `σ (f - g) h ≠ 0` for some `h : V`,
   conjugating by `W (t • h)` with `2 * t * σ (f - g) h = π` negates `W (f - g)`
   and yields `1 ≤ ‖W f - W g‖` (while `‖W f - W g‖ ≤ 2`).
2. (Discontinuity of the translation action) Consequently, for any action
   `α : ℝ → V → V` and `f : V` with `α 0 f = f` such that for every `ε > 0`
   there exist `a : ℝ` (`|a| < ε`) and `h : V` with `σ (α a f - f) h ≠ 0`,
   the orbit map `a ↦ W (α a f)` is not norm-continuous at `0`.

Credit: @yhay81
-/
theorem main :
    ∀ (V : Type*) [AddCommGroup V] [Module ℝ V]
      (σ : V → V → ℝ)
      (_hσ_addL : ∀ u₁ u₂ v, σ (u₁ + u₂) v = σ u₁ v + σ u₂ v)
      (_hσ_smulL : ∀ (t : ℝ) (u v : V), σ (t • u) v = t * σ u v)
      (_hσ_skew : ∀ u v, σ v u = -σ u v)
      (A : Type*) [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A]
      (W : V → A)
      (_hW0 : W 0 = 1)
      (_hWnorm : ∀ v : V, ‖W v‖ = 1)
      (_hWeyl : ∀ u v : V, W u * W v = Complex.exp (-Complex.I * (σ u v : ℂ)) • W (u + v)),
      (∀ f g : V, (∃ h : V, σ (f - g) h ≠ 0) → 1 ≤ ‖W f - W g‖ ∧ ‖W f - W g‖ ≤ 2) ∧
      (∀ (α : ℝ → V → V) (f : V),
        α 0 f = f →
        (∀ ε : ℝ, 0 < ε → ∃ a : ℝ, |a| < ε ∧ ∃ h : V, σ (α a f - f) h ≠ 0) →
        ¬ ContinuousAt (fun a : ℝ => W (α a f)) 0) := by
  sorry

end OMA.S_mo_114743
