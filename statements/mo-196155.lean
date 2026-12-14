import Mathlib

namespace OMA.S_mo_196155

universe u v

/-- The approximation property is approximation of the identity on compact sets
by continuous linear endomorphisms with finite-dimensional range. -/
def HasApproximationProperty (𝕜 : Type u) [RCLike 𝕜]
    (X : Type v) [NormedAddCommGroup X] [NormedSpace 𝕜 X] : Prop :=
  ∀ (ε : ℝ), 0 < ε → ∀ K : Set X, IsCompact K →
    ∃ A : X →L[𝕜] X, FiniteDimensional 𝕜 (LinearMap.range A.toLinearMap) ∧
      ∀ x ∈ K, ‖A x - x‖ < ε

/--
Dongyang Chen, A question on metric characterization of approximation property.
https://mathoverflow.net/questions/196155

A Banach space has the approximation property if and only if, for each positive
tolerance and each compact subset, a Lipschitz self-map whose full image has
compact closure moves every point of the subset by less than that tolerance.

The opening sentence leaves the scalar field implicit. We use the usual real
or complex convention, expressed by `RCLike`, and encode a Banach space as a
complete normed space. Its reference to the approximation property invokes the
standard continuous linear finite-rank approximation on compact sets. In the
same sentence, relatively compact image means compact closure of the full
range in the norm topology. The Lipschitz constant may depend on the tolerance
and compact set, as the sentence asks for a Lipschitz map for each such pair.

Controls run: In dimensions one and two with the real max norm, exact
rational arithmetic compared the identity and coordinatewise clipping to
[-1, 1] on the grid {-1/2, 0, 1/2} in each coordinate. Both maps had error
zero at every tested point, below the tolerance 1/10.

Godefroy, Proposition 3.4(iii), gives the Lipschitz condition for every Banach
space, so a Banach space without the approximation property refutes the
reverse implication. https://doi.org/10.14712/1213-7243.2020.021

Not stated here: The request for references on metric characterizations and
the follow-up discussion in the comments. The theorem states the equivalence
asked in the opening sentence.
-/
theorem main :
    ∀ (𝕜 : Type u) [RCLike 𝕜] (X : Type v)
      [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X],
    HasApproximationProperty 𝕜 X ↔
      ∀ (ε : ℝ), 0 < ε → ∀ K : Set X, IsCompact K →
        ∃ (T : X → X) (C : NNReal), LipschitzWith C T ∧
          IsCompact (closure (Set.range T)) ∧ ∀ x ∈ K, ‖T x - x‖ < ε := by
  sorry

end OMA.S_mo_196155

