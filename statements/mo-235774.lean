import Mathlib

/-!
# Is there a relation between the Hessian matrix and the structure Tensor?

Source: https://mathoverflow.net/questions/235774
Credit: @marcusbuffett
-/

namespace OMA.S_mo_235774

open scoped BigOperators

open MeasureTheory

noncomputable def gradComponent (f : ℝ × ℝ → ℝ) (i : Fin 2) (x : ℝ × ℝ) : ℝ :=
  if i = 0 then deriv (fun t ↦ f (t, x.2)) x.1
  else deriv (fun t ↦ f (x.1, t)) x.2

noncomputable def hessian (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j ↦ gradComponent (gradComponent f j) i x

noncomputable def structureTensor (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j ↦ ∫ z : ℝ × ℝ, Real.exp (-(z.1 ^ 2 + z.2 ^ 2)) *
    (gradComponent f i (x - z) * gradComponent f j (x - z))

/-- Neither the Hessian nor the Gaussian structure tensor determines the
other, even given its values everywhere. Even the target trace can differ. -/
theorem main :
    (∃ f g : ℝ × ℝ → ℝ, ContDiff ℝ ⊤ f ∧ ContDiff ℝ ⊤ g ∧
      (∀ x, structureTensor f x = structureTensor g x) ∧
      (hessian f 0).trace ≠ (hessian g 0).trace) ∧
    (∃ f g : ℝ × ℝ → ℝ, ContDiff ℝ ⊤ f ∧ ContDiff ℝ ⊤ g ∧
      (∀ x, hessian f x = hessian g x) ∧
      (structureTensor f 0).trace ≠ (structureTensor g 0).trace) := by sorry

end OMA.S_mo_235774
