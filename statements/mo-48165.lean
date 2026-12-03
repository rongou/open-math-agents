import Mathlib

namespace OMA.S_mo_48165

/--
https://mathoverflow.net/questions/48165

Can each pair of generators of a finite group be displayed by two shadows of a single
placement of its vertices in Euclidean three-space? A plane is a real subspace of
dimension two, and Mathlib's orthogonal projection onto that subspace gives its shadow.
Injectivity says a shadow has as many distinct points as the group has elements.
Each of the two affine isometries acts on the shadow by left multiplication by its
corresponding generator.

This question had no answer on MathOverflow when formalized.
Credit: @mjkang-estrella
-/
theorem main :
    ∀ (G : Type) [Group G] [Finite G] (a b : G), Subgroup.closure {a, b} = ⊤ →
      ∃ (f : G → EuclideanSpace ℝ (Fin 3))
        (V W : Submodule ℝ (EuclideanSpace ℝ (Fin 3))),
        Module.finrank ℝ V = 2 ∧ Module.finrank ℝ W = 2 ∧
        Function.Injective (fun g => V.orthogonalProjectionOnto (f g)) ∧
        Function.Injective (fun g => W.orthogonalProjectionOnto (f g)) ∧
        ∃ (s : V ≃ᵃⁱ[ℝ] V) (t : W ≃ᵃⁱ[ℝ] W),
          (∀ g, s (V.orthogonalProjectionOnto (f g)) = V.orthogonalProjectionOnto (f (a * g))) ∧
          (∀ g, t (W.orthogonalProjectionOnto (f g)) = W.orthogonalProjectionOnto (f (b * g))) := by
  sorry

end OMA.S_mo_48165
