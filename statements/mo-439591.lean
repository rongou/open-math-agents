import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Log-convexity (Lp interpolation inequality) for finite Lp norms

Source: https://mathoverflow.net/questions/439591 (question body).

The question recalls the classical interpolation of Lebesgue spaces `[L^{p₀}, L^{p₁}]_θ = L^p`
where `(1 - θ) / p₀ + θ / p₁ = 1 / p` for `θ ∈ [0, 1]` (noting the typo `1/p₁` for `θ/p₁` in the
post) and asks for the complex interpolation space `[L^{p₀}, ℱL^{p₁}]_θ`.

We formalize the fundamental `L^p` log-convexity (interpolation) inequality on finite index sets
`Fin n`: for `0 < p₀`, `0 < p₁`, `0 < θ < 1`, `0 < p` satisfying `1 / p = (1 - θ) / p₀ + θ / p₁`,
and any `f : Fin n → ℝ`,
`(∑ i, |f i| ^ p) ^ (1 / p) ≤ ((∑ i, |f i| ^ p₀) ^ (1 / p₀)) ^ (1 - θ) * ((∑ i, |f i| ^ p₁) ^ (1 / p₁)) ^ θ`.

Conventions: `|f i| ^ p` uses real exponentiation `Real.rpow` (`HPow.hPow` on `ℝ`).

Credit: @yhay81

Not stated here: general measure spaces, complex interpolation functors `[X₀, X₁]_θ`, and
Fourier-Lebesgue spaces `ℱL^p`.
-/

namespace OMA.S_mo_439591

theorem main :
    ∀ (n : ℕ) (p₀ p₁ p θ : ℝ),
      0 < p₀ → 0 < p₁ → 0 < p → 0 < θ → θ < 1 →
      1 / p = (1 - θ) / p₀ + θ / p₁ →
      ∀ f : Fin n → ℝ,
        (∑ i : Fin n, |f i| ^ p) ^ (1 / p) ≤
          ((∑ i : Fin n, |f i| ^ p₀) ^ (1 / p₀)) ^ (1 - θ) *
          ((∑ i : Fin n, |f i| ^ p₁) ^ (1 / p₁)) ^ θ := by
  sorry

end OMA.S_mo_439591
