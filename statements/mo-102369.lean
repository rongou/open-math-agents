import Mathlib.MeasureTheory.Measure.MeasureSpace

/-!
# MathOverflow 102369: Almost-sure convergence of progressive demollification MCMC epochs

Formalizes Answer 1 and Comment [2] to MathOverflow question 102369 ("MCMC with progressive
demollification of delta distributions"):

1. **General summable-error epoch convergence**: on any measure space `(Ω, μ)`, if epoch
   estimators `X_i : Ω → ℝ` approximate mollified integrals `I_i` within `ε_i → 0` outside
   bad events `E_i = {ω | |X_i(ω) - I_i| > ε_i}` with `∑' i, μ (E_i) < ∞`, and the
   mollification bias satisfies `|I_i - I| ≤ δ_i → 0`, then `X_i → I` almost surely.
2. **Explicit `1 - (i + 1)⁻²` epoch guarantee**: in particular, the epoch failure bound
   `μ {ω | |X_i(ω) - I_i| > ε_i} ≤ (i + 1)⁻²` from Answer 1 is summable and therefore
   implies `X_i → I` almost surely.

Credit: @yhay81
-/

namespace OMA.S_mo_102369

open MeasureTheory Filter

theorem main :
    (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
      (X : ℕ → Ω → ℝ) (I_mol : ℕ → ℝ) (I : ℝ) (ε δ : ℕ → ℝ),
      (∑' i : ℕ, μ {ω | ε i < |X i ω - I_mol i|}) ≠ ⊤ →
      Tendsto ε atTop (nhds 0) →
      Tendsto δ atTop (nhds 0) →
      (∀ i, |I_mol i - I| ≤ δ i) →
      ∀ᵐ ω ∂μ, Tendsto (fun i => X i ω) atTop (nhds I)) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
      (X : ℕ → Ω → ℝ) (I_mol : ℕ → ℝ) (I : ℝ) (ε δ : ℕ → ℝ),
      (∀ i : ℕ, μ {ω | ε i < |X i ω - I_mol i|} ≤ ENNReal.ofReal (((i + 1 : ℝ) ^ 2)⁻¹)) →
      Tendsto ε atTop (nhds 0) →
      Tendsto δ atTop (nhds 0) →
      (∀ i, |I_mol i - I| ≤ δ i) →
      ∀ᵐ ω ∂μ, Tendsto (fun i => X i ω) atTop (nhds I)) := by
  sorry

end OMA.S_mo_102369
