import Mathlib

/-! # delay differential equation
Source: https://mathoverflow.net/questions/95260 -/

open Set MeasureTheory

namespace OMA.S_mo_95260

/-- The finite-iterated-quadrature construction associated to a history. -/
noncomputable def quadrature (A a : ℝ) (h : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun x => h (max (-1) (min x 0))
  | n + 1 => fun x => h (max (-1) (min x 0)) +
      A * (∫ t in (0 : ℝ)..max x 0, (quadrature A a h n (t - 1)) ^ a)

theorem main :
    ∀ (A a : ℝ) (h : ℝ → ℝ), 0 < A → 0 < a → a < 1 →
    ContinuousOn h (Icc (-1) 0) → (∀ x ∈ Icc (-1 : ℝ) 0, 0 < h x) →
    ∃ y : ℝ → ℝ, ContinuousOn y (Ici (-1)) ∧
      (∀ x ∈ Icc (-1 : ℝ) 0, y x = h x) ∧
      (∀ x ≥ -1, 0 < y x) ∧
      (∀ x > 0, HasDerivAt y (A * (y (x - 1)) ^ a) x) ∧
      (∀ (n : ℕ) (x : ℝ), x ≤ (n : ℝ) → y x = quadrature A a h n x) := by
  sorry

end OMA.S_mo_95260
