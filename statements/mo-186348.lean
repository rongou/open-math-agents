import Mathlib
/-! # Earth mover/Wasserstein distance between a pdf and an empirical distribution
https://mathoverflow.net/questions/186348 -/
namespace OMA.S_mo_186348
open MeasureTheory Set
open scoped ENNReal BigOperators
abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Kantorovich–Rubinstein distance, writing the empirical integral as its sample mean. -/
noncomputable def empiricalW {K : Set E} (P : Measure K) {n : ℕ} (z : Fin n → K) : ℝ≥0∞ :=
  ⨆ f : {f : K → ℝ // LipschitzWith 1 f}, ENNReal.ofReal ((∫ x, f.val x ∂P) - (∑ i, f.val (z i)) / n)

noncomputable def envelope {K : Set E} {n : ℕ} [NeZero n] (z : Fin n → K) (a : Fin n → ℝ) (x : K) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => a i + dist x (z i))

noncomputable def dualCost {K : Set E} {n : ℕ} [NeZero n]
    (P : Measure K) (z : Fin n → K) : ℝ≥0∞ :=
  ⨆ a : Fin n → ℝ, ENNReal.ofReal ((∫ x, envelope z a x ∂P) - (∑ i, a i) / n)

theorem main : ∀ (K : Set E) [CompactSpace K] (P : Measure K) [IsProbabilityMeasure P] (_ : ∀ x : K, P {x} = 0) (n : ℕ) [NeZero n],
    Measurable (empiricalW P (n := n)) ∧
    (∀ z : Fin n → K, empiricalW P z = dualCost P z) ∧
    (∫⁻ z, empiricalW P z ∂Measure.pi (fun _ : Fin n => P)) =
    ∫⁻ z, dualCost P z ∂Measure.pi (fun _ : Fin n => P) := by sorry
end OMA.S_mo_186348
