import Mathlib

/-!
# How can we show that a $Q$-Wiener process on a Hilbert space $U$ takes values in $Q^{1/2}U$?

Source: https://mathoverflow.net/questions/289317
Credit: @marcusbuffett

The almost-sure range assertion for a Q-Wiener process holds precisely
when Q has finite rank. At every fixed positive time, an infinite-rank
Q-Wiener process almost surely lies outside the range of Q^(1/2).
The covariance and its square root are described in the given
Hilbert basis, using the independent standard Brownian coordinates
of the spectral representation.
-/

namespace OMA.S_mo_289317

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped NNReal

noncomputable def normalizedCoordinate {U Ω : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    (e : HilbertBasis ℕ ℝ U) (eigenvalue : ℕ → ℝ≥0) (W : ℝ≥0 → Ω → U)
    (i : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  e.repr (W t ω) i / Real.sqrt (eigenvalue i)

structure IsDiagonalWiener {U Ω : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [MeasurableSpace U] [MeasurableSpace Ω]
    (μ : Measure Ω) (e : HilbertBasis ℕ ℝ U) (eigenvalue : ℕ → ℝ≥0)
    (W : ℝ≥0 → Ω → U) : Prop where
  measurable_eval : ∀ t, Measurable (W t)
  coordinate_brownian : ∀ i, 0 < eigenvalue i → IsBrownianReal (normalizedCoordinate e eigenvalue W i) μ
  independent_eval : ∀ t,
    iIndepFun (fun i : {i : ℕ // 0 < eigenvalue i} => normalizedCoordinate e eigenvalue W i t) μ
  zero_coordinates : ∀ᵐ ω ∂μ, ∀ t i, eigenvalue i = 0 → e.repr (W t ω) i = 0

theorem main :
  ∀ {U Ω : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [MeasurableSpace U] [BorelSpace U] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (e : HilbertBasis ℕ ℝ U) (eigenvalue : ℕ → ℝ≥0) (_ : Summable eigenvalue)
    (S : U →L[ℝ] U) (_ : ∀ x i, e.repr (S x) i = Real.sqrt (eigenvalue i) * e.repr x i)
    (W : ℝ≥0 → Ω → U), IsDiagonalWiener μ e eigenvalue W →
    ((∀ᵐ ω ∂μ, ∀ t, W t ω ∈ range S) ↔ {i | 0 < eigenvalue i}.Finite) ∧
    ({i | 0 < eigenvalue i}.Infinite → ∀ t > 0, ∀ᵐ ω ∂μ, W t ω ∉ range S) := by
  sorry

end OMA.S_mo_289317
