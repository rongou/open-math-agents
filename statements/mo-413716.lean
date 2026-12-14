import Mathlib

/-!
# An isometric copy of L¹(0,1) in the predual of a type III von Neumann algebra

Source: https://mathoverflow.net/questions/413716 (user92646, CC BY-SA)
Credit: @Eloitor

The question asks for an isometric subspace. Complementability appears in the
type II motivation. The affirmative answer follows from Oikhberg and Spinu,
*Domination of operators in the non-commutative setting*, Studia Math. 219
(2013), Proposition 1.5.3(2), p. 48. A nonzero type III algebra has no
minimal projections, since every minimal projection is finite.

Mathlib's `WStarAlgebra` asserts existence of a predual without choosing one.
We name it `E` using the same dual isometry as `WStarAlgebra.exists_predual`.
The predual is unique up to linear isometry (Sakai, Corollary 1.13.3).
-/

namespace OMA.S_mo_413716

open MeasureTheory

universe u

/-- Every nonzero projection is Murray–von Neumann equivalent to a proper
subprojection. For projections, `p * q = q` means that `q ≤ p`. -/
def IsTypeIII (M : Type u) [CStarAlgebra M] : Prop :=
  ∀ p : M, IsStarProjection p → p ≠ 0 →
    ∃ q v : M, IsStarProjection q ∧ p * q = q ∧ q ≠ p ∧
      star v * v = p ∧ v * star v = q

theorem main :
    ∀ (M : Type u) [CStarAlgebra M] [WStarAlgebra M] [Nontrivial M], IsTypeIII M →
    ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E],
      Nonempty (StrongDual ℂ E ≃ₗᵢ⋆[ℂ] M) →
      Nonempty (Lp ℂ 1 (volume.restrict (Set.Ioo (0 : ℝ) 1)) →ₗᵢ[ℂ] E) := by
  sorry

end OMA.S_mo_413716

