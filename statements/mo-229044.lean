import Mathlib

namespace OMA.S_mo_229044

/--
Malliavin derivative under Girsanov change of measure (deterministic drift `μ` and diffusion `σ`):
Under `ℙ`, `dF_t = μ_t dt + σ_t dB̃_t`, so `D^{B̃}_s F_t = σ_s` for `0 ≤ s ≤ t`.
Under `ℚ`, `B_t = ρ W_t + √(1 - ρ²) W^⊥_t` with `ρ ≠ 0` and `D^W_s W^⊥ = 0`, so
`D^W_s F_t = ρ σ_s - ∫_0^t σ_u D^W_s θ_u du`.
By adaptedness of the Girsanov kernel `θ`, `D^W_s θ_u = 0` for `u < s`.
Then:
1. `D^W_s F_t = ρ σ_s - ∫_s^t σ_u D^W_s θ_u du`, and
2. `D^{B̃}_s F_t = (D^W_s F_t + ∫_s^t σ_u D^W_s θ_u du) / ρ`.
-/
theorem main :
    ∀ (ρ s t : ℝ) (σ : ℝ → ℝ) (D_W_theta : ℝ → ℝ → ℝ)
      (D_Btilde_F D_W_F : ℝ → ℝ → ℝ),
      ρ ≠ 0 →
      0 ≤ s →
      s ≤ t →
      IntervalIntegrable (fun u => σ u * D_W_theta s u) MeasureTheory.volume 0 s →
      IntervalIntegrable (fun u => σ u * D_W_theta s u) MeasureTheory.volume s t →
      (∀ u, u < s → D_W_theta s u = 0) →
      D_Btilde_F s t = σ s →
      D_W_F s t = ρ * σ s - ∫ u in (0 : ℝ)..t, σ u * D_W_theta s u →
      D_W_F s t = ρ * σ s - ∫ u in s..t, σ u * D_W_theta s u ∧
      D_Btilde_F s t = (D_W_F s t + ∫ u in s..t, σ u * D_W_theta s u) / ρ := by
  sorry

end OMA.S_mo_229044
