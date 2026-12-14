import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Stieltjes integrals of predictable processes (MathOverflow 40972)

Given a probability space `(Ω, mΩ, μ)`, a filtration `ℱ : ℝ → MeasurableSpace Ω`,
a bounded Borel process `K`, and a continuous finite-variation process whose pathwise
positive and negative variation measures `ν_pos, ν_neg` are finite atomless Borel
measures on `ℝ` with square-integrable total variation on `(0, T]`, the difference
between the Stieltjes integral `∫ s in (0, T], K s dν` and the sum of conditional
expectations `∑ j < n, E[∫ s in (t_j, t_{j+1}], K s dν | ℱ_{t_j}]` over uniform
partitions of `[0, T]` converges to `0` in `L²(μ)` as `n → ∞`.
-/

namespace OMA.S_mo_40972

theorem main :
    ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
      [MeasureTheory.IsProbabilityMeasure μ]
      (ℱ : ℝ → MeasurableSpace Ω)
      (_hℱ_mono : ∀ ⦃s t : ℝ⦄, s ≤ t → ℱ s ≤ ℱ t)
      (_hℱ_le : ∀ t : ℝ, ℱ t ≤ mΩ)
      (T : ℝ) (_hT : 0 < T)
      (ν_pos ν_neg : Ω → MeasureTheory.Measure ℝ)
      (_hνp_fin : ∀ ω, MeasureTheory.IsFiniteMeasure (ν_pos ω))
      (_hνn_fin : ∀ ω, MeasureTheory.IsFiniteMeasure (ν_neg ω))
      (_hνp_na : ∀ ω, MeasureTheory.NullSingletonClass (ν_pos ω))
      (_hνn_na : ∀ ω, MeasureTheory.NullSingletonClass (ν_neg ω))
      (K : ℝ → Ω → ℝ)
      (_hK_meas : ∀ ω, Measurable (fun s => K s ω))
      (C : ℝ) (_hK_bound : ∀ s ω, |K s ω| ≤ C)
      (_h_adapt : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T →
        @Measurable Ω ℝ (ℱ b) _ (fun ω =>
          (∫ s in Set.Ioc a b, K s ω ∂(ν_pos ω)) -
          (∫ s in Set.Ioc a b, K s ω ∂(ν_neg ω))))
      (_h_var_sq : MeasureTheory.Integrable (fun ω =>
        (((ν_pos ω) (Set.Ioc 0 T)).toReal + ((ν_neg ω) (Set.Ioc 0 T)).toReal) ^ 2) μ),
      Filter.Tendsto (fun n : ℕ =>
        ∫ ω, ((∫ s in Set.Ioc 0 T, K s ω ∂(ν_pos ω)) -
          (∫ s in Set.Ioc 0 T, K s ω ∂(ν_neg ω)) -
          ∑ j ∈ Finset.range n,
            MeasureTheory.condExp (ℱ ((j : ℝ) * T / (n : ℝ))) μ (fun ω' =>
              (∫ s in Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ)),
                K s ω' ∂(ν_pos ω')) -
              (∫ s in Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ)),
                K s ω' ∂(ν_neg ω'))) ω) ^ 2 ∂μ)
        Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mo_40972
