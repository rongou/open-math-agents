import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# MathOverflow 244418: Parabolicity, equivalent definitions

We formalize the equivalence between the two classical definitions of parabolicity
on spherically symmetric Riemannian model manifolds with continuous positive
geodesic-sphere area density `A : ℝ → ℝ` (`A r > 0` for `r > 0`):

1. **Harmonic annulus potential & Dirichlet principle**: For any `0 < R₀ < R`, the
   radial harmonic potential `f(r) = (∫ s in r..R, (A s)⁻¹) / (∫ s in R₀..R, (A s)⁻¹)`
   solves the radial Laplace equation `(A · f')' = 0` with `f(R₀) = 1`, `f(R) = 0`,
   has exact Dirichlet energy `(∫ s in R₀..R, (A s)⁻¹)⁻¹`, and strictly minimizes
   the Dirichlet energy among all `C¹` competitors on `[R₀, R]` with the same boundary
   values via the exact orthogonal decomposition.
2. **Three-way equivalence of parabolicity definitions**: The cut-off zero-capacity
   definition (existence of global `C¹` cut-offs `0 ≤ φ ≤ 1` equal to `1` on a
   neighborhood of `[0, R₀]` and `0` on `[R, ∞)` with arbitrarily small Dirichlet
   energy), the harmonic-potential convergence definition (`f_{R₀, R}(r) → 1` as
   `R → ∞` for every `r ≥ R₀`), and the Ahlfors-Sario / Grigor'yan reciprocal-area
   integral divergence criterion (`∫_{R₀}^R (A s)⁻¹ ds → ∞`) are pairwise equivalent.
3. **Euclidean dichotomy**: For `A(r) = c * r` (`c > 0`, modeling `ℝ²`) parabolicity
   holds, whereas for `A(r) = c * r ^ (n - 1)` (`c > 0`, `n ≥ 3`, modeling `ℝⁿ`)
   parabolicity fails and the harmonic annulus potential converges to `(R₀ / r) ^ (n - 2) < 1`.
-/

namespace OMA.S_mo_244418

theorem main :
    -- Part 1: Radial harmonic annulus potential and exact Dirichlet variational principle
    (∀ (A : ℝ → ℝ), ContinuousOn A (Set.Ioi 0) → (∀ r : ℝ, 0 < r → 0 < A r) →
      ∀ (R₀ R : ℝ), 0 < R₀ → R₀ < R →
        let I : ℝ := ∫ s in R₀..R, (A s)⁻¹
        let f : ℝ → ℝ := fun r => (∫ s in r..R, (A s)⁻¹) / I
        let f' : ℝ → ℝ := fun r => -((A r)⁻¹ / I)
        0 < I ∧
        f R₀ = 1 ∧
        f R = 0 ∧
        (∀ r ∈ Set.Icc R₀ R, 0 ≤ f r ∧ f r ≤ 1) ∧
        (∀ r ∈ Set.Icc R₀ R, HasDerivAt f (f' r) r ∧ A r * f' r = -I⁻¹) ∧
        (∫ r in R₀..R, (f' r) ^ 2 * A r) = I⁻¹ ∧
        (∀ (φ φ' : ℝ → ℝ), ContinuousOn φ' (Set.Icc R₀ R) →
          (∀ r ∈ Set.Icc R₀ R, HasDerivAt φ (φ' r) r) →
          φ R₀ = 1 → φ R = 0 →
          (∫ r in R₀..R, (φ' r) ^ 2 * A r) =
            I⁻¹ + ∫ r in R₀..R, (φ' r - f' r) ^ 2 * A r ∧
          I⁻¹ ≤ ∫ r in R₀..R, (φ' r) ^ 2 * A r)) ∧
    -- Part 2: Equivalence of (1) cut-off definition, (2) harmonic potential convergence,
    -- and (3) reciprocal-area integral divergence
    (∀ (A : ℝ → ℝ), ContinuousOn A (Set.Ioi 0) → (∀ r : ℝ, 0 < r → 0 < A r) →
      let cutoffDef : Prop :=
        ∀ R₀ : ℝ, 0 < R₀ → ∀ ε : ℝ, 0 < ε →
          ∃ R : ℝ, R₀ < R ∧
            ∃ (δ : ℝ), 0 < δ ∧
            ∃ (φ φ' : ℝ → ℝ),
              Continuous φ' ∧
              (∀ r : ℝ, HasDerivAt φ (φ' r) r) ∧
              (∀ r : ℝ, 0 ≤ φ r ∧ φ r ≤ 1) ∧
              (∀ r : ℝ, r ≤ R₀ + δ → φ r = 1) ∧
              (∀ r : ℝ, R ≤ r → φ r = 0) ∧
              (∫ r in R₀..R, (φ' r) ^ 2 * A r) < ε
      let harmonicDef : Prop :=
        ∀ R₀ : ℝ, 0 < R₀ → ∀ r : ℝ, R₀ ≤ r →
          Filter.Tendsto
            (fun R : ℝ => (∫ s in r..R, (A s)⁻¹) / (∫ s in R₀..R, (A s)⁻¹))
            Filter.atTop (nhds 1)
      let integralDiv : Prop :=
        ∀ R₀ : ℝ, 0 < R₀ → ∀ M : ℝ, ∃ R : ℝ, R₀ < R ∧ M < ∫ s in R₀..R, (A s)⁻¹
      (cutoffDef ↔ harmonicDef) ∧ (harmonicDef ↔ integralDiv)) ∧
    -- Part 3: Euclidean dichotomy (n = 2 parabolic vs. n ≥ 3 non-parabolic)
    ((∀ c : ℝ, 0 < c →
        ∀ R₀ : ℝ, 0 < R₀ → ∀ M : ℝ, ∃ R : ℝ, R₀ < R ∧ M < ∫ s in R₀..R, (c * s)⁻¹) ∧
     (∀ (n : ℕ), 3 ≤ n → ∀ c : ℝ, 0 < c →
        (¬ ∀ R₀ : ℝ, 0 < R₀ → ∀ M : ℝ, ∃ R : ℝ, R₀ < R ∧ M < ∫ s in R₀..R, (c * s ^ (n - 1))⁻¹) ∧
        (∀ R₀ r : ℝ, 0 < R₀ → R₀ < r →
          Filter.Tendsto
            (fun R : ℝ =>
              (∫ s in r..R, (c * s ^ (n - 1))⁻¹) / (∫ s in R₀..R, (c * s ^ (n - 1))⁻¹))
            Filter.atTop (nhds ((R₀ / r) ^ (n - 2))) ∧
          (R₀ / r) ^ (n - 2) < 1))) := by
  sorry

end OMA.S_mo_244418
