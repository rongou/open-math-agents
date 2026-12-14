import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Bregman Divergence Induced by the Squared 2-Wasserstein Distance

For a compact set `Ω ⊆ ℝ^d`, probability measures `μ, μ', ν` supported on `Ω`,
and a Kantorovich potential pair `(φ, ψ)` for `(μ, ν)` with quadratic cost
`c(x, y) = ‖x - y‖^2`, the Bregman divergence
`D(μ' | μ) = W_2^2(μ', ν) - W_2^2(μ, ν) - (∫ φ dμ' - ∫ φ dμ)`
admits an exact simplified expression as an optimal transport problem with
nonnegative ground cost `‖x - y‖^2 - φ(x) - ψ(y)`, is nonnegative, and when the
associated Brenier potential `u(x) = (1/2)‖x‖^2 - (1/2)φ(x)` is `m`-strongly convex
and `L`-smooth with surjective gradient map `T`, satisfies the two-sided
comparison `(1/L) W_2^2(T_# μ', ν) ≤ D(μ' | μ) ≤ (1/m) W_2^2(T_# μ', ν)`.
-/

namespace OMA.S_mo_459135

theorem main :
    ∀ (d : ℕ)
      [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
      [BorelSpace (EuclideanSpace ℝ (Fin d))]
      (Ω : Set (EuclideanSpace ℝ (Fin d)))
      (_hΩ : IsCompact Ω)
      (μ μ' ν : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)))
      [MeasureTheory.IsProbabilityMeasure μ]
      [MeasureTheory.IsProbabilityMeasure μ']
      [MeasureTheory.IsProbabilityMeasure ν]
      (_hμ : μ Ωᶜ = 0)
      (_hμ' : μ' Ωᶜ = 0)
      (_hν : ν Ωᶜ = 0)
      (φ ψ : EuclideanSpace ℝ (Fin d) → ℝ)
      (_hφ_cont : Continuous φ)
      (_hψ_cont : Continuous ψ)
      (_hdual : ∀ x y, φ x + ψ y ≤ ‖x - y‖ ^ 2)
      (_hopt :
        sInf { c : ℝ | ∃ γ : MeasureTheory.Measure
            (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
            MeasureTheory.Measure.map Prod.fst γ = μ ∧
            MeasureTheory.Measure.map Prod.snd γ = ν ∧
            c = ∫ p, ‖p.1 - p.2‖ ^ 2 ∂γ } =
          (∫ x, φ x ∂μ) + (∫ y, ψ y ∂ν)),
      let W2sq (α β : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
        sInf { c : ℝ | ∃ γ : MeasureTheory.Measure
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
          MeasureTheory.Measure.map Prod.fst γ = α ∧
          MeasureTheory.Measure.map Prod.snd γ = β ∧
          c = ∫ p, ‖p.1 - p.2‖ ^ 2 ∂γ }
      let D : ℝ := W2sq μ' ν - W2sq μ ν - ((∫ x, φ x ∂μ') - (∫ x, φ x ∂μ))
      (D = sInf { c : ℝ | ∃ γ : MeasureTheory.Measure
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
          MeasureTheory.Measure.map Prod.fst γ = μ' ∧
          MeasureTheory.Measure.map Prod.snd γ = ν ∧
          c = ∫ p, (‖p.1 - p.2‖ ^ 2 - φ p.1 - ψ p.2) ∂γ } ∧
        0 ≤ D) ∧
      (∀ (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (m L : ℝ),
        0 < m → 0 < L →
        Function.Surjective T →
        (∀ x, ((1 / 2 : ℝ) * ‖x‖ ^ 2 - (1 / 2 : ℝ) * φ x) +
              ((1 / 2 : ℝ) * ‖T x‖ ^ 2 - (1 / 2 : ℝ) * ψ (T x)) = inner ℝ x (T x)) →
        (∀ x z,
          ((1 / 2 : ℝ) * ‖x‖ ^ 2 - (1 / 2 : ℝ) * φ x) + inner ℝ (T x) (z - x) +
            (m / 2) * ‖z - x‖ ^ 2 ≤
          ((1 / 2 : ℝ) * ‖z‖ ^ 2 - (1 / 2 : ℝ) * φ z)) →
        (∀ x z,
          ((1 / 2 : ℝ) * ‖z‖ ^ 2 - (1 / 2 : ℝ) * φ z) ≤
          ((1 / 2 : ℝ) * ‖x‖ ^ 2 - (1 / 2 : ℝ) * φ x) + inner ℝ (T x) (z - x) +
            (L / 2) * ‖z - x‖ ^ 2) →
        (1 / L) * W2sq (MeasureTheory.Measure.map T μ') ν ≤ D ∧
        D ≤ (1 / m) * W2sq (MeasureTheory.Measure.map T μ') ν) := by
  sorry

end OMA.S_mo_459135
