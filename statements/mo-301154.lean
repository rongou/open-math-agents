import Mathlib
/-! # Hölder-Zygmund spaces of negative order
https://mathoverflow.net/questions/301154 -/
namespace OMA.S_mo_301154
open MeasureTheory
open scoped FourierTransform
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Test (n : ℕ) := SchwartzMap (E n) ℂ
noncomputable def size {n} (f : Test n) : ℝ := ∫ x, ‖(𝓕 f : Test n) x‖
/-- Frequency cutoffs, with annular support, local partition of unity and uniform Fourier L¹ multiplier bound (the kernel bound in operator form). -/
structure Resolution (n : ℕ) where
  cut : ℕ → E n → ℂ
  block : ℕ → Test n → Test n
  acts : ∀ j f x, block j f x = cut j x * f x
  width : ℕ
  upper : ∀ j x, cut j x ≠ 0 → ‖x‖ ≤ (2:ℝ)^(j+width)
  lower : ∀ j x, cut j x ≠ 0 → j > width → (2:ℝ)^(j-width) ≤ ‖x‖
  unity : ∀ x, ∃ N, ∀ m ≥ N, ∑ k ∈ Finset.range m, cut k x = 1
  K : ℝ
  positive : 0 < K
  uniform : ∀ j f, size (block j f) ≤ K * size f
/-- Dual L∞ block bounds on a tempered distribution in frequency coordinates. -/
def Bound {n} (P : Resolution n) (u : Test n →L[ℂ] ℂ) (s M : ℝ) :=
  ∀ j f, ‖u (P.block j f)‖ ≤ M * ((2:ℝ)^(-s))^j * size f
theorem main : ∀ n : ℕ, 0 < n → ∀ (P Q : Resolution n) (s : ℝ), s < 0 →
  ∃ C > (0:ℝ), ∀ (u : Test n →L[ℂ] ℂ) (M : ℝ), 0 ≤ M →
    (Bound P u s M → Bound Q u s (C*M)) ∧ (Bound Q u s M → Bound P u s (C*M)) := by sorry
end OMA.S_mo_301154
