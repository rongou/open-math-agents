import Mathlib

/-!
# Positivity of `α² + 𝔠⁺` for the space-fractional Swift–Hohenberg amplitude equation

Source: https://arxiv.org/abs/2403.03158, Lemma `Lem:cplus` (Christian Kuehn and Sebastian
Throm, "The Amplitude Equation for the Space-Fractional Swift-Hohenberg Equation"): for
`α ∈ (0, 2)` one has `α² + 𝔠^± > 0`, where
`𝔠^± = ∫_{±1}^{±2} (3 ∂_r|r|^α ∂_r²|r|^α - (1 - |r|^α) ∂_r³|r|^α) (±2 - r)² dr`.

Conventions: stated for `𝔠⁺`, the integral over `[1, 2]`, where `|r|^α = r^α` (`Real.rpow`) and
the derivatives are written out: `∂_r r^α = α r^{α-1}`, `∂_r² r^α = α(α-1) r^{α-2}`,
`∂_r³ r^α = α(α-1)(α-2) r^{α-3}`. The paper notes `𝔠⁻ = 𝔠⁺` by the symmetry `r ↦ -r`; the `𝔠⁻`
integral is not stated separately.

Not stated: the paper's amplitude-equation approximation results and the conjecture in its
abstract.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2403_03158

/-- For `0 < α < 2`, `α² + 𝔠⁺ > 0`. -/
theorem main : ∀ α : ℝ, 0 < α → α < 2 →
    0 < α ^ 2 + ∫ r in (1 : ℝ)..2,
      (3 * (α * r ^ (α - 1)) * (α * (α - 1) * r ^ (α - 2)) -
        (1 - r ^ α) * (α * (α - 1) * (α - 2) * r ^ (α - 3))) * (2 - r) ^ 2 := by
  sorry

end OMA.S_arxiv_2403_03158
