import Mathlib
/-! # Existence and uniqueness for an additive SDE with a history-dependent drift
https://mathoverflow.net/questions/141866
A pathwise local-in-time theorem for integrable, nonanticipating,
uniformly Lipschitz history-dependent drift. -/
namespace OMA.S_mo_141866
open MeasureTheory
open scoped NNReal
abbrev Time (T : ℝ≥0) := Set.Icc (0 : ℝ) (T : ℝ)
abbrev Path (T : ℝ≥0) (E : Type*) [TopologicalSpace E] := C(Time T, E)
def Past {T : ℝ≥0} {E : Type*} [TopologicalSpace E] (t : Time T) (x y : Path T E) : Prop := ∀ s ≤ t, x s = y s
theorem main : ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (T L : ℝ≥0) (hsmall : L*T < 1) (μ : Path T E → ℝ → E),
    (∀ x : Path T E, IntervalIntegrable (μ x) volume 0 T) →
    (∀ x y : Path T E, ∀ t : Time T, Past t x y → μ x t = μ y t) →
    (∀ x y : Path T E, ∀ t : Time T, dist (μ x t) (μ y t) ≤ L * dist x y) →
    ∃ S : Path T E → Path T E, Continuous S ∧
      (∀ x y : Path T E, ∀ t, Past t x y → Past t (S x) (S y)) ∧
      ∀ b x : Path T E, (∀ t : Time T, x t = b t + ∫ s in (0:ℝ)..t, μ x s) ↔ x = S b := by sorry
end OMA.S_mo_141866
