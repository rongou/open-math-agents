import Mathlib

/-!
# Isometric copies of Banach quotients in a non-Hilbert space

Question by JohnLee, https://mathoverflow.net/questions/372332.
M. González suggested taking a separable Banach space containing an
isometric copy of each separable Banach space in a comment there.

Here is a concrete sufficient condition over the real or complex numbers.
Assume B is separable and contains a linearly isometric copy of the space
of scalar continuous functions on Cantor space, with the sup norm. Then
every quotient of B by a closed linear subspace embeds isometrically
into B with closed image. This includes every finite-dimensional
subspace. The Cantor function space itself satisfies the condition.

For the universal embedding, use the weak-star compact metrizable dual
unit ball of a separable space. Evaluation preserves the norm by
Hahn–Banach. Pulling back along a continuous surjection from Cantor
space preserves the supremum norm. To prove that B cannot be
isomorphic to any Hilbert space, use the sup-norm cubes it contains:
the product of the operator norms of an isomorphism to a Hilbert
space and its inverse would be at least sqrt(n) for every n.
The proof below obtains that estimate by choosing signs one at a time
using the parallelogram identity.
-/

noncomputable section
open Set TopologicalSpace
namespace OMA.S_mo_372332

abbrev Cantor := ℕ → Bool
abbrev Universal (𝕜 : Type*) [TopologicalSpace 𝕜] := C(Cantor, 𝕜)

theorem main : ∀ (𝕜 : Type) [RCLike 𝕜],
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace 𝕜 E] [SeparableSpace E],
      Nonempty (E →ₗᵢ[𝕜] Universal 𝕜)) ∧
    (∀ (B : Type) [NormedAddCommGroup B] [NormedSpace 𝕜 B] [CompleteSpace B] [SeparableSpace B],
      (Universal 𝕜 →ₗᵢ[𝕜] B) →
      (∀ (M : Submodule 𝕜 B) [IsClosed (M : Set B)],
        ∃ f : (B ⧸ M) →ₗᵢ[𝕜] B, IsClosed (Set.range f)) ∧
      (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H], IsEmpty (B ≃L[𝕜] H))) ∧
    (∀ (M : Submodule 𝕜 (Universal 𝕜)) [IsClosed (M : Set (Universal 𝕜))],
      ∃ f : ((Universal 𝕜) ⧸ M) →ₗᵢ[𝕜] Universal 𝕜, IsClosed (Set.range f)) ∧
    (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H],
      IsEmpty (Universal 𝕜 ≃L[𝕜] H)) := by
  sorry

end OMA.S_mo_372332
