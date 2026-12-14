import Mathlib

/-!
# Rigid Boolean inclusions

Source: https://mathoverflow.net/questions/386516 (Doug McLellan, 2021-03-15; CC BY-SA).
Credit: @Toolbloxindex

The question asks for a proper complete inclusion whose pointwise stabilizer is trivial, with both algebras atomless and admitting nonidentity automorphisms. Can there exist a proper, rigid, complete boolean inclusion $A \subseteq B$ such that $A$ and $B$ are nonrigid, atomless$^*$ boolean algebras?

Conventions: Both carriers lie in the same arbitrary universe and carry Mathlib's `CompleteBooleanAlgebra` structure. An injective `CompleteLatticeHom` identifies the smaller algebra with its image and preserves joins and meets of arbitrary subsets, including the empty subset. These operations determine the Boolean operations and bounds. Properness means the map is not surjective. Automorphisms are order isomorphisms, which preserve the Boolean operations and bounds, and the identity is `OrderIso.refl`. An algebra is atomless when none of its elements satisfies `IsAtom`, with bottom as the Boolean zero. Pointwise fixing is equality on every image element.

Not stated here: The footnote's example allowing atoms, the proposed operator-algebra analogy, and the forcing variants in the comments.
-/

namespace OMA.S_mo_386516

universe u

theorem main :
    ∃ (A B : Type u) (_ : CompleteBooleanAlgebra A) (_ : CompleteBooleanAlgebra B)
      (i : CompleteLatticeHom A B),
      Function.Injective i ∧
      ¬ Function.Surjective i ∧
      (∀ φ : B ≃o B, ((∀ a : A, φ (i a) = i a) → φ = OrderIso.refl B)) ∧
      (∃ φ : A ≃o A, φ ≠ OrderIso.refl A) ∧
      (∃ φ : B ≃o B, φ ≠ OrderIso.refl B) ∧
      (∀ a : A, ¬ IsAtom a) ∧
      (∀ b : B, ¬ IsAtom b) := by sorry

end OMA.S_mo_386516
