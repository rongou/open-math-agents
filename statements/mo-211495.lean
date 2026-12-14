import Mathlib

/-! # What is the importance of convergence of variation of Fourier reconstruction to that of the function?
Source: https://mathoverflow.net/questions/211495

Pointwise convergence alone does not control variation. More precisely, even after
fixing the first finitely many Fourier coefficients and preserving pointwise
convergence, one can add spikes whose locations approach an interior point. Their
variations tend to infinity. Hence convergence of variation is an additional
stability requirement, not a consequence of pointwise Fourier reconstruction.
-/

open Filter Set MeasureTheory
open scoped Topology

namespace OMA.S_mo_211495

/-- A finite package of Fourier data (the particular indexing is immaterial here). -/
noncomputable def data (f : ℝ → ℝ) (N : ℕ) : Fin (2 * N + 1) → ℂ := fun j =>
  ∫ x in (0 : ℝ)..1, (f x : ℂ) * Complex.exp
    (-2 * Real.pi * Complex.I * (((j : ℕ) : ℤ) - (N : ℤ)) * x)

theorem main :
    ∀ (f : ℝ → ℝ) (a b x₀ : ℝ),
    Function.Periodic f 1 → BoundedVariationOn f (Icc (0 : ℝ) 1) →
    BoundedVariationOn f (Icc a b) → ContinuousAt f a → ContinuousAt f b →
    x₀ ∈ Ioo a b →
    (∃ l r : ℝ, l ≠ r ∧ Tendsto f (𝓝[<] x₀) (𝓝 l) ∧ Tendsto f (𝓝[>] x₀) (𝓝 r)) →
    ∀ (G : (N : ℕ) → (Fin (2 * N + 1) → ℂ) → ℝ → ℝ),
    (∀ x, Tendsto (fun N => G N (data f N) x) atTop (𝓝 (f x))) →
    ∃ H : (N : ℕ) → (Fin (2 * N + 1) → ℂ) → ℝ → ℝ,
      (∀ x, ∀ᶠ N in atTop, ∀ d, H N d x = G N d x) ∧
      (∀ x, Tendsto (fun N => H N (data f N) x) atTop (𝓝 (f x))) ∧
      Tendsto (fun N => eVariationOn (H N (data f N)) (Icc a b)) atTop (𝓝 ⊤) := by
  sorry

end OMA.S_mo_211495
