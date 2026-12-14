import Mathlib
/-! # Gaussian Processes and Paths
https://mathoverflow.net/questions/264972

Law-preserving path corruption: for any continuous-path model with a diffuse
random clock, there is a modification with the same finite-dimensional laws
and almost surely discontinuous paths. This applies to Gaussian OU models,
and to models with finite or infinite exponential-sum covariance alike.
-/
namespace OMA.S_mo_264972
open MeasureTheory ProbabilityTheory

theorem main : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → ℝ) (hT : Measurable T) (hd : ∀ t, ∀ᵐ w ∂μ, T w ≠ t)
    (Y : ℝ → Ω → ℝ) (hm : ∀ t, Measurable (Y t))
    (hc : ∀ᵐ w ∂μ, Continuous (fun t => Y t w)),
    ∃ X : ℝ → Ω → ℝ, (∀ t, Measurable (X t)) ∧ (∀ t, X t =ᵐ[μ] Y t) ∧
      (∀ (n : ℕ) (s : Fin n → ℝ), μ.map (fun w i => X (s i) w) = μ.map (fun w i => Y (s i) w)) ∧
      (∀ᵐ w ∂μ, ¬ Continuous (fun t => X t w)) := by sorry
end OMA.S_mo_264972
