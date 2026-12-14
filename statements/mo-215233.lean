import Mathlib

/-!
# When is a circle fibration a circle bundle?

Source: https://mathoverflow.net/questions/215233
Credit: @bufoproover

Let π : E → B be a Serre fibration over a CW complex. In the orientable
case, the source notes that π is fiber homotopy equivalent to a principal
SO(2)-bundle. If every fiber of π is homeomorphic to a circle, is π
necessarily a locally trivial fiber bundle? The theorem states the negative
answer with no separation axiom on E and no orientability assumption.

The base B is Hausdorff and has a CW structure on its whole space. The Serre
lifting condition uses the closed n-dimensional disk for every natural
number n, including zero, and the unit interval with the initial lift
prescribed at time zero. Each fiber has the subspace topology, and the model
circle is the unit circle in ℂ. Local triviality requires every b ∈ B to
have an open neighborhood U over which π⁻¹(U) is homeomorphic to U × Circle
by a homeomorphism whose first coordinate is π.
-/

namespace OMA.S_mo_215233

def IsSerreFibration {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
    (p : ContinuousMap E B) : Prop :=
  ∀ (n : ℕ) (f : ContinuousMap ↥(TopCat.disk.{0} n) E)
    (H : ContinuousMap (↥(TopCat.disk.{0} n) × ↥unitInterval) B),
    (∀ x, p (f x) = H (x, 0)) →
      ∃ L : ContinuousMap (↥(TopCat.disk.{0} n) × ↥unitInterval) E,
        (∀ x, L (x, 0) = f x) ∧
        (∀ z, p (L z) = H z)

theorem main :
    ¬ (∀ (E : Type*) (B : Type*) [TopologicalSpace E] [TopologicalSpace B]
        [T2Space B] [Topology.CWComplex (Set.univ : Set B)]
        (p : ContinuousMap E B),
        IsSerreFibration p →
        (∀ b : B, Nonempty ({x : E // p x = b} ≃ₜ Circle)) →
        ∀ b : B, ∃ e : Bundle.Trivialization Circle (p : E → B), b ∈ e.baseSet) := by
  sorry

end OMA.S_mo_215233
