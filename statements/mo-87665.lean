import Mathlib

namespace OMA.S_mo_87665

open scoped TensorProduct

abbrev RealPoints (A : Type*) [CommRing A] [Algebra ℚ A] := A →ₐ[ℚ] ℝ

noncomputable instance (A : Type*) [CommRing A] [Algebra ℚ A] :
    TopologicalSpace (RealPoints A) :=
  TopologicalSpace.induced (fun p : RealPoints A => (p : A → ℝ)) inferInstance

noncomputable def toRealPoint {A : Type*} [CommRing A] [Algebra ℚ A]
    (p : A →ₐ[ℚ] ℚ) : RealPoints A :=
  (Algebra.ofId ℚ ℝ).comp p

/--
Muzhi Yang asks whether every connected component of the real points of an
algebraic torus over ℚ contains a rational point.
https://mathoverflow.net/questions/87665

The phrase *algebraic torus defined over ℚ* is represented by its finite-type
commutative coordinate Hopf algebra A. Over a finite Galois splitting field K,
this algebra is isomorphic as a bialgebra to the group algebra of ℤ^d, the
coordinate Hopf algebra of the split torus of dimension d. Every algebraic
torus over ℚ has such a splitting field. The dimension includes zero.

In the first sentence, *real points* means ℚ-algebra maps A → ℝ with the
topology of pointwise evaluation. This is the usual real topology since
evaluations on any finite set of algebra generators determine it.
The connected component group is used via its underlying set
`ConnectedComponents`. In the second sentence, the homomorphism takes a
rational point A → ℚ to its real point along ℚ → ℝ and then to its component.

For split ranks 0, 1 and 2, exact sign checks on rational ±1 coordinates
give all 1, 2 and 4 real components respectively. For the norm-one torus
of ℚ(√2), the real components are indexed by the sign of x + y√2 on
x² − 2y² = 1. The rational points (1,0) and (−1,0) satisfy the equation and
give the two signs.
-/
theorem main :
    ∀ (A K : Type*) [CommRing A] [HopfAlgebra ℚ A] [Algebra.FiniteType ℚ A]
    [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K] [IsGalois ℚ K]
    (d : ℕ), ((K ⊗[ℚ] A) ≃ₐc[K] AddMonoidAlgebra K (Fin d → ℤ)) →
    Function.Surjective (fun p : A →ₐ[ℚ] ℚ =>
      ConnectedComponents.mk (toRealPoint p)) := by
  sorry

end OMA.S_mo_87665
