import Mathlib

/-!
# Polarization lemma: a symmetric form vanishing on future null vectors is proportional to g

Source: https://arxiv.org/abs/2606.28689, Lemma 3.2 (Polarization lemma; the paper proves it
algebraically, in all spacetime dimensions at least 2)

Let `T` be a symmetric bilinear form on a Lorentzian vector space (the tangent space at a point)
with `T(ℓ, ℓ) = 0` for every future-directed null vector `ℓ`. Then `T = c • g` for a scalar `c`.

Modelling: the paper's setting is a finite-dimensional real vector space of dimension `n + 1 ≥ 2`
with a Lorentzian metric `g`. We use the standard model `Fin (n+1) → ℝ` with the Minkowski form
`g(x, y) = -x₀ y₀ + ∑ᵢ xᵢ₊₁ yᵢ₊₁` (mostly-plus signature), requiring `n ≥ 1`. Time orientation is
the sign of the `0`-th coordinate, so a future null vector is one with `ℓ₀ > 0` and `g(ℓ, ℓ) = 0`.
Every real Lorentzian space is isometric to this model.
-/

namespace OMA.S_arxiv_2606_28689

/-- The Minkowski form on `Fin (n+1) → ℝ`, signature `(-, +, …, +)`. -/
def mink (n : ℕ) (x y : Fin (n + 1) → ℝ) : ℝ := -(x 0 * y 0) + ∑ i : Fin n, x i.succ * y i.succ

theorem main : ∀ (n : ℕ), 1 ≤ n →
    ∀ (T : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ),
    (∀ x y, T x y = T y x) →
    (∀ ℓ : Fin (n + 1) → ℝ, 0 < ℓ 0 → mink n ℓ ℓ = 0 → T ℓ ℓ = 0) →
    ∃ c : ℝ, ∀ x y, T x y = c * mink n x y := by
  sorry

end OMA.S_arxiv_2606_28689
