import Mathlib

namespace OMA.S_mo_415296

/-- A metric space equipped with a finite measure and uniform lower and upper
    volume bounds on balls of radii `ε / 2` and `ε` (as obtained from
    Bishop-Gromov volume comparison on a closed Riemannian manifold with
    bounded sectional curvature). -/
structure BoundedVolumeSpace (M : Type*) [MetricSpace M] [MeasurableSpace M] [BorelSpace M] where
  vol : MeasureTheory.Measure M
  vol_univ_lt_top : vol Set.univ < ⊤

/-- Predicate expressing that `s` is an `ε`-cover of `M`:
    every point of `M` lies within distance `ε` of some point in `s`. -/
def IsEpsCover {M : Type*} [MetricSpace M] (ε : ℝ) (s : Finset M) : Prop :=
  ∀ p : M, ∃ q ∈ s, dist p q ≤ ε

/-- The `ε`-covering number `N_ε(M)`, defined as the infimum of
    cardinalities of finite `ε`-covers of `M`. -/
noncomputable def coveringNumber (M : Type*) [MetricSpace M] (ε : ℝ) : ℕ :=
  sInf { N : ℕ | ∃ s : Finset M, s.card = N ∧ IsEpsCover ε s }

/-- Covering number estimates on a metric space with uniform ball-volume bounds:
    if every open ball of radius `ε / 2` has volume at least `V_lo > 0` and
    every closed ball of radius `ε` has volume at most `V_hi`, then
    `(coveringNumber M ε) * V_hi ≥ vol(M)` and
    `(coveringNumber M ε) * V_lo ≤ vol(M)`. -/
theorem main :
    ∀ (M : Type*) [MetricSpace M] [MeasurableSpace M] [BorelSpace M] (X : BoundedVolumeSpace M)
      (ε : ℝ) (hε : 0 < ε)
      (V_lo V_hi : ENNReal) (hV_lo : 0 < V_lo) (hV_lo_top : V_lo < ⊤)
      (_hlo : ∀ x : M, V_lo ≤ X.vol (Metric.ball x (ε / 2)))
      (_hhi : ∀ x : M, X.vol (Metric.closedBall x ε) ≤ V_hi),
      X.vol Set.univ ≤ (coveringNumber M ε : ENNReal) * V_hi ∧
      (coveringNumber M ε : ENNReal) * V_lo ≤ X.vol Set.univ := by
  sorry

end OMA.S_mo_415296
