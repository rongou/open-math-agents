import Mathlib
/-! # Connectedness of isometry group of closed Kaehler manifolds
Source: https://mathoverflow.net/questions/324068

A sufficient condition expressed entirely in distances: a finite resolving
landmark configuration has a unique realization of its labeled distance matrix.
This applies to the Riemannian distance on a closed Kähler manifold, and to
both subgroups asked for, since it applies to every subgroup of isometries
in every topology (in particular the compact-open topology).
-/
namespace OMA.S_mo_324068
theorem main : ∀ {X : Type*} [MetricSpace X] {n : ℕ} (p : Fin n → X),
    (∀ q : Fin n → X, (∀ i j, dist (q i) (q j) = dist (p i) (p j)) → q = p) →
    (∀ x y : X, (∀ i, dist x (p i) = dist y (p i)) → x = y) →
    ∀ (H : Subgroup (X ≃ᵢ X)) [TopologicalSpace H], ConnectedSpace H := by sorry
end OMA.S_mo_324068
