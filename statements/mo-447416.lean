import Mathlib
/-! Persistence of KAM tori as a function of dimension
https://mathoverflow.net/questions/447416

Dimension dependence of the uniform Diophantine criterion in the normalized frequency cube, at fixed positive small-divisor threshold. -/
namespace OMA.S_mo_447416
open Set MeasureTheory Filter Topology
noncomputable def good (n : ℕ) (γ : ℝ) : Set (Fin n → ℝ) :=
  {ω | (∀ i, ω i ∈ Icc 0 1) ∧ ∀ k : Fin n → ℤ, k ≠ 0 →
    γ / (∑ i, |(k i : ℝ)|)^n ≤ |∑ i, (k i : ℝ) * ω i|}
theorem main : ∀ γ : ℝ, 0 < γ → γ < 1 →
    (∀ n : ℕ, volume (good n γ) ≤ (ENNReal.ofReal (1-γ))^n) ∧
    Tendsto (fun n => volume (good n γ)) atTop (𝓝 0) := by sorry
end OMA.S_mo_447416
