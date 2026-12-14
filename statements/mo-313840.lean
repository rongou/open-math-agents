import Mathlib

namespace OMA.S_mo_313840

/-- Wave equation with 'spring' integral boundary condition.
https://mathoverflow.net/questions/313840
General classical solvability (including the initial corners), even locally in time. -/
theorem main :
    ∀ (U : ℝ → ℝ), ContDiff ℝ ⊤ U → ∀ (m ω V₀ : ℝ),
    0 < m → 0 < ω →
    ∃ (T : ℝ), 0 < T ∧
    ∃ (u P : ℝ → ℝ → ℝ) (V : ℝ → ℝ),
      let X := Set.Icc (0 : ℝ) 1
      let I := Set.Icc (0 : ℝ) T
      let ut := fun x t => derivWithin (u x) I t
      let Pt := fun x t => derivWithin (P x) I t
      let ux := fun x t => derivWithin (fun y => u y t) X x
      let Px := fun x t => derivWithin (fun y => P y t) X x
      let Vt := derivWithin V I
      (∀ x ∈ X, ∀ t ∈ I,
        DifferentiableWithinAt ℝ (u x) I t ∧
        DifferentiableWithinAt ℝ (P x) I t ∧
        DifferentiableWithinAt ℝ (fun y => u y t) X x ∧
        DifferentiableWithinAt ℝ (fun y => P y t) X x ∧
        ut x t + Px x t = x * U t ∧ Pt x t + ux x t = 0) ∧
      (∀ x ∈ X, u x 0 = 0 ∧ P x 0 = 0) ∧
      (∀ t ∈ I,
        DifferentiableWithinAt ℝ V I t ∧ DifferentiableWithinAt ℝ Vt I t ∧
        u 1 t = 0 ∧ P 0 t / m = derivWithin Vt I t + ω ^ 2 * V t ∧
        u 0 t = Vt t) ∧ V 0 = V₀ := by sorry

end OMA.S_mo_313840
