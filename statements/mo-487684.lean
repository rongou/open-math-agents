import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Canonical finite-mass cutoff extension and boundary current on a manifold with boundary

Source: https://mathoverflow.net/questions/487684
Credit: @yhay81

For a finite-mass `k`-current `T` on the interior `M` of a compact manifold with boundary
`M̄ = M ∪ ∂M` (modeled by a linear functional `T : (M → E) →ₗ[ℝ] ℝ` satisfying the mass bound
`|T ω| ≤ ∫ x, ‖ω x‖ ∂μ` against a finite Radon/mass measure `μ` on `M`), we formalize the
canonical extension by boundary cutoffs proposed in the discussion:

1. **Cutoff convergence and independence:** for any bounded measurable `k`-form `ω : M → E`
   (`∀ x, ‖ω x‖ ≤ C`) and any measurable cutoff sequence `χ : ℕ → M → ℝ` with
   `0 ≤ χ n x ≤ 1` and `χ n x → 1` pointwise on `M`, the cutoff evaluations
   `T (fun x => χ n x • ω x)` converge to `T ω` (by dominated convergence against `μ`),
   independently of the choice of cutoff sequence `χ`.
2. **Boundary localization and `∂² = 0`:** if `T` is a relative cycle (`T (d ψ) = 0` for
   all interior-supported `(k - 1)`-forms `ψ ∈ S_int`) and `d ∘ d_prev = 0`, then the
   extended boundary current `∂T(ψ) := T (d ψ)` vanishes on `S_int` (hence is supported on
   `∂M`) and satisfies `∂(∂T)(η) = 0`.
-/

namespace OMA.S_mo_487684

/-- Finite-mass cutoff convergence, cutoff independence, and boundary localization (`∂² = 0`)
for a relative-cycle current `T` bounded by a finite mass measure `μ`. -/
theorem main :
    ∀ (M E F G : Type) [MeasurableSpace M] (μ : MeasureTheory.Measure M)
      [MeasureTheory.IsFiniteMeasure μ]
      [NormedAddCommGroup E] [NormedSpace ℝ E]
      (T : (M → E) →ₗ[ℝ] ℝ),
      (∀ ω : M → E, |T ω| ≤ ∫ x, ‖ω x‖ ∂μ) →
      (∀ (ω : M → E) (C : ℝ),
        0 ≤ C →
        MeasureTheory.AEStronglyMeasurable (fun x => ‖ω x‖) μ →
        (∀ x, ‖ω x‖ ≤ C) →
        ∀ (χ₁ χ₂ : ℕ → M → ℝ),
          (∀ n, Measurable (χ₁ n)) →
          (∀ n x, 0 ≤ χ₁ n x ∧ χ₁ n x ≤ 1) →
          (∀ x, Filter.Tendsto (fun n => χ₁ n x) Filter.atTop (nhds 1)) →
          (∀ n, Measurable (χ₂ n)) →
          (∀ n x, 0 ≤ χ₂ n x ∧ χ₂ n x ≤ 1) →
          (∀ x, Filter.Tendsto (fun n => χ₂ n x) Filter.atTop (nhds 1)) →
          Filter.Tendsto (fun n => T (fun x => χ₁ n x • ω x)) Filter.atTop (nhds (T ω)) ∧
          Filter.Tendsto (fun n => T (fun x => χ₁ n x • ω x) - T (fun x => χ₂ n x • ω x))
            Filter.atTop (nhds 0)) ∧
      (∀ (S_int : Set F) (d : F → (M → E)) (d_prev : G → F),
        (∀ ψ ∈ S_int, T (d ψ) = 0) →
        (∀ η : G, d (d_prev η) = 0) →
        (∀ ψ ∈ S_int, T (d ψ) = 0) ∧ (∀ η : G, T (d (d_prev η)) = 0)) := by
  sorry

end OMA.S_mo_487684
