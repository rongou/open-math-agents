import Mathlib

/-! # MathOverflow 408712: can fundamental-domain thinking go wrong?

Question: for a Lie group G acting effectively and properly by diffeomorphisms on a smooth
manifold M, is there an example with a subset D of M meeting every orbit such that D/G is not
homeomorphic to M/G, or (the asker writes "equivalently?") such that the projection restricted
to D is not a quotient map?

Reading taken: the first precise question, as an existence claim: such an example exists.
The asker is unsure whether the two failure conditions are equivalent, so the statement asks
for one example in which BOTH fail; this answers either reading.

Conventions:
* a smooth manifold is a Hausdorff, second countable, boundaryless C^infinity manifold modelled
  on a finite-dimensional real normed space;
* a Lie group is such a manifold with smooth group operations;
* "effective" is `FaithfulSMul`, "proper" is `ProperSMul`, and the action map G x M -> M is smooth;
* D is any subset containing at least one point of every orbit (no other restriction);
* D/G is D with the quotient topology of the relation "lies in the same G-orbit".
-/

namespace OMA.S_mo_408712

open scoped Manifold ContDiff

theorem main :
    ∃ (E F G M : Type)
      (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E)
      (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F) (_ : FiniteDimensional ℝ F)
      (_ : Group G) (_ : TopologicalSpace G) (_ : T2Space G) (_ : SecondCountableTopology G)
      (_ : ChartedSpace E G) (_ : LieGroup 𝓘(ℝ, E) ∞ G)
      (_ : TopologicalSpace M) (_ : T2Space M) (_ : SecondCountableTopology M)
      (_ : ChartedSpace F M) (_ : IsManifold 𝓘(ℝ, F) ∞ M)
      (_ : MulAction G M) (_ : FaithfulSMul G M) (_ : ProperSMul G M)
      (_ : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 𝓘(ℝ, F) ∞ (fun p : G × M => p.1 • p.2))
      (D : Set M),
      (∀ x : M, ∃ g : G, g • x ∈ D) ∧
      ¬ Topology.IsQuotientMap
          (fun d : D => Quotient.mk (MulAction.orbitRel G M) d.1) ∧
      ¬ Nonempty (Quotient (Setoid.comap (Subtype.val : D → M) (MulAction.orbitRel G M))
          ≃ₜ Quotient (MulAction.orbitRel G M)) := by
  sorry

end OMA.S_mo_408712
