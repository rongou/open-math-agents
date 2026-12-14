import Mathlib

/-!
Question URL: https://mathoverflow.net/questions/497312
Answer URL: https://mathoverflow.net/a/497452
Asker: D.R.
Answerer: Anurag Sahay

Formalizes the periodization and distributional convergence of the discrete Fourier transform
on `ℤ/Nℤ` to the Fourier series on the torus `ℝ/ℤ`:
For any `g : ℤ → ℂ` in `ℓ¹(ℤ)`, defining the `N`-periodization
`g_N(u) = ∑' k : ℤ, g (u + k * N)` for `u : Fin N`, its discrete Fourier transform
`∑ u : Fin N, g_N u * exp (-2πi u α / N)` agrees with the Fourier series
`ĝ(θ) = ∑' n : ℤ, g n * exp (-2πi n θ)` at `θ = α / N`, and as `N → ∞` the discrete
measures `(1/N) ∑ α, ĝ_N(α) δ_{α/N}` converge weakly to `ĝ(x) dx` against every
continuous test function `φ : ℝ → ℂ`.
-/

namespace OMA.S_mo_497312

open Filter Topology

theorem main :
    ∀ (g : ℤ → ℂ),
      Summable (fun n : ℤ => ‖g n‖) →
      (∀ (N : ℕ) (hN : 0 < N) (α : Fin N),
        (∑ u : Fin N,
          (∑' k : ℤ, g ((u : ℤ) + k * (N : ℤ))) *
            Complex.exp (-2 * Real.pi * Complex.I * ((α : ℂ) * (u : ℂ) / (N : ℂ)))) =
        ∑' n : ℤ, g n * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * ((α : ℂ) / (N : ℂ)))) ∧
      (∀ (φ : ℝ → ℂ), Continuous φ →
        Tendsto
          (fun N : ℕ =>
            ((N : ℂ)⁻¹) *
              ∑ α : Fin N,
                (∑ u : Fin N,
                  (∑' k : ℤ, g ((u : ℤ) + k * (N : ℤ))) *
                    Complex.exp (-2 * Real.pi * Complex.I * ((α : ℂ) * (u : ℂ) / (N : ℂ)))) *
                  φ ((α : ℝ) / (N : ℝ)))
          atTop
          (𝓝 (∫ x in (0 : ℝ)..(1 : ℝ),
            (∑' n : ℤ, g n * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))) *
              φ x))) := by
  sorry

end OMA.S_mo_497312
