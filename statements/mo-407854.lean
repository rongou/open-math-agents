import Mathlib.GroupTheory.Abelianization.Defs

/-! # Abelianization of a group (universal property, surjectivity, and commutator kernel)
Source: https://mathoverflow.net/questions/407854
Credit: @yhay81

MO 407854 discusses abelianization `Gᵃᵇ = G / [G, G]` as the universal quotient
making a group abelian by killing commutators.

We formalize the universal property and quotient characterization of
`Abelianization G` for any group `G`:
1. The canonical projection `Abelianization.of : G →* Abelianization G` is
   surjective.
2. Its kernel is the commutator subgroup: `(Abelianization.of : G →* Abelianization G).ker = commutator G`.
3. For every commutative group `A`, precomposition with `Abelianization.of` is
   a bijection `(Abelianization G →* A) → (G →* A)` (equivalently, every
   homomorphism `f : G →* A` factors uniquely through `Abelianization.of`).
-/
namespace OMA.S_mo_407854

theorem main :
    ∀ (G : Type) [Group G],
      Function.Surjective (Abelianization.of : G →* Abelianization G) ∧
      (Abelianization.of : G →* Abelianization G).ker = commutator G ∧
      (∀ (A : Type) [CommGroup A],
        Function.Bijective (fun (F : Abelianization G →* A) => F.comp Abelianization.of)) := by
  sorry

end OMA.S_mo_407854
