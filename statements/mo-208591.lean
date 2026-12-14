import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Rearrangement in Bessel function spaces

Source: https://mathoverflow.net/questions/208591
Credit: @yhay81

For `0 < s < 1`, the Bessel-Sobolev norm `‖(I - Δ)^(s/2) f‖_2^2` can be expressed via
the heat semigroup `e^{tΔ}` just like the homogeneous fractional Sobolev norm
`‖(-Δ)^(s/2) f‖_2^2` in Almgren-Lieb (1989).

The key identity is the exact Gamma-subordination formula: for all `0 < s < 1` and `λ ≥ 0`,
`(1 + λ)^s - 1 = (s / Γ(1 - s)) * ∫_{t > 0} exp(-t) (1 - exp(-t λ)) t^(-1 - s) dt`.

Consequently, by Plancherel's theorem and Riesz's rearrangement inequality
`⟨f^*, e^{tΔ} f^*⟩ ≥ ⟨f, e^{tΔ} f⟩` together with `‖f^*‖_2^2 = ‖f‖_2^2`, the Bessel-Sobolev
rearrangement inequality `‖(I - Δ)^(s/2) f^*‖_2^2 ≤ ‖(I - Δ)^(s/2) f‖_2^2` follows
directly from pointwise monotonicity of the subordinated heat-semigroup integral.
-/

namespace OMA.S_mo_208591

theorem main :
    ∀ (s : ℝ), 0 < s → s < 1 →
      (∀ lam : ℝ, 0 ≤ lam →
        (1 + lam) ^ s - 1 =
          (s / Real.Gamma (1 - s)) *
            ∫ t in Set.Ioi (0 : ℝ),
              Real.exp (-t) * (1 - Real.exp (-t * lam)) * t ^ (-1 - s)) ∧
      ∀ (M : ℝ) (Ef EfStar : ℝ → ℝ),
        (∀ t ∈ Set.Ioi (0 : ℝ), Ef t ≤ EfStar t) →
        MeasureTheory.IntegrableOn
          (fun t : ℝ => Real.exp (-t) * (M - Ef t) * t ^ (-1 - s)) (Set.Ioi 0) →
        MeasureTheory.IntegrableOn
          (fun t : ℝ => Real.exp (-t) * (M - EfStar t) * t ^ (-1 - s)) (Set.Ioi 0) →
        M + (s / Real.Gamma (1 - s)) *
            (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * (M - EfStar t) * t ^ (-1 - s)) ≤
          M + (s / Real.Gamma (1 - s)) *
            (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * (M - Ef t) * t ^ (-1 - s)) := by
  sorry

end OMA.S_mo_208591
