import Mathlib
/-! # Weak to weak-star continuity of the duality mapping
https://mathoverflow.net/questions/291365

A norm-geometric characterization: for every direction and every real tilt, the set of points admitting a strict decrease along the positive ray is weakly open. This criterion involves only the norm and weak topology, not the duality mapping. The theorem holds under the weaker assumption of directional differentiability of the norm power. The subgradient inequality specifies the duality mapping. Continuity into the weak-star dual is expressed by continuity of every evaluation. -/
namespace OMA.S_mo_291365
noncomputable def energy {X : Type*} [Norm X] (p : ℝ) (x : X) := ‖x‖ ^ p / p

theorem main : ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (p : ℝ) (_hp : 1 < p) (J : X → X →L[ℝ] ℝ)
    (hsub : ∀ x y, energy p x + J x (y-x) ≤ energy p y)
    (hsmooth : ∀ x h : X, DifferentiableAt ℝ (fun t : ℝ => energy p (x + t • h)) 0),
    (∀ h : X, Continuous (fun x : WeakSpace ℝ X => J ((toWeakSpace ℝ X).symm x) h)) ↔
    ∀ (h : X) (a : ℝ), IsOpen {w : WeakSpace ℝ X | ∃ t : ℝ, 0 < t ∧
      energy p ((toWeakSpace ℝ X).symm w + t • h) < energy p ((toWeakSpace ℝ X).symm w) + t * a} := by sorry
end OMA.S_mo_291365
