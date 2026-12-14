import Mathlib

/-! Symbol estimates using metric on the phase space.
Source: https://mathoverflow.net/questions/401917 -/
namespace OMA.S_mo_401917

abbrev Phase (n : ℕ) := (Fin n ⊕ Fin n) → ℝ

/-- The left coordinates are position coordinates and the right ones are frequency coordinates. -/
def scale {n : ℕ} (φ Φ : Phase n → ℝ) (X : Phase n) : Fin n ⊕ Fin n → ℝ :=
  Sum.elim (fun _ => φ X) (fun _ => Φ X)

/-- The square root of the diagonal phase-space metric on a tangent vector. -/
noncomputable def metricNorm {n : ℕ} (φ Φ : Phase n → ℝ) (X T : Phase n) : ℝ :=
  Real.sqrt (∑ i, (T i / scale φ Φ X i)^2)

/-- The coordinate and metric forms of the first-order symbol estimates are equivalent. -/
theorem main : ∀ (n : ℕ) (a : Phase n → ℂ) (M φ Φ : Phase n → ℝ),
    Differentiable ℝ a → (∀ X, 0 < M X) → (∀ X, 0 < φ X) → (∀ X, 0 < Φ X) →
    ((∀ i : Fin n ⊕ Fin n, ∃ C : ℝ, 0 ≤ C ∧ ∀ X,
        ‖fderiv ℝ a X (Pi.single i 1)‖ ≤ C * M X / scale φ Φ X i) ↔
     (∃ C : ℝ, 0 ≤ C ∧ ∀ X T,
        ‖fderiv ℝ a X T‖ ≤ C * M X * metricNorm φ Φ X T)) := by sorry

end OMA.S_mo_401917
