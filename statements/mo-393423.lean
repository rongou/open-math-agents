import Mathlib
/-! # Quasifibrations and transfinite filtrations
https://mathoverflow.net/questions/393423

We use the disk/sphere homotopy extension-lifting characterization of weak equivalence
for the inclusion of a fiber into the path-space homotopy fiber. The additional
condition on the filtration is that compact subsets be bounded in stage.
-/
namespace OMA.S_mo_393423
open Set
abbrev I := unitInterval
abbrev D (n : ℕ) := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1
def rim {n : ℕ} (x : D n) := ‖x.val‖ = 1
/-- Quasifibration over the subspace U: HELP for each fiber inclusion, using families of paths written in adjoint form. A disk in the homotopy fiber which is in the strict fiber on its boundary deforms rel boundary into the strict fiber. -/
def QuasiOn {E Y : Type*} [TopologicalSpace E] [TopologicalSpace Y] (p : C(E,Y)) (U : Set Y) : Prop :=
  ∀ y ∈ U, ∀ (n : ℕ) (a : C(D n,E)) (b : C(D n × I,Y)),
    (∀ x t, b (x,t) ∈ U) → (∀ x, b (x,0) = p (a x)) → (∀ x, b (x,1) = y) →
    (∀ x, rim x → ∀ t, b (x,t) = y) →
    ∃ (A : C(D n × I,E)) (B : C((D n × I) × I,Y)),
      (∀ x s t, B ((x,s),t) ∈ U) ∧ (∀ x, A (x,0) = a x) ∧
      (∀ x t, B ((x,0),t) = b (x,t)) ∧ (∀ x s, B ((x,s),0) = p (A (x,s))) ∧
      (∀ x s, B ((x,s),1) = y) ∧ (∀ x t, B ((x,1),t) = y) ∧
      (∀ x, rim x → ∀ s, A (x,s) = a x ∧ ∀ t, B ((x,s),t) = y)

theorem main : ∀ (E Y : Type*) [TopologicalSpace E] [TopologicalSpace Y]
    (p : C(E,Y)) (L : Ordinal) (_ : Order.IsSuccLimit L ∧ L ≠ 0) (X : Set.Iio L → Set Y),
    Monotone X → (⋃ i, X i) = univ → (∀ K : Set Y, IsCompact K → ∃ i, K ⊆ X i) →
    (∀ i, QuasiOn p (X i)) → QuasiOn p univ := by sorry
end OMA.S_mo_393423
