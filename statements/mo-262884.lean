import Mathlib.CategoryTheory.LiftingProperties.Basic
import Mathlib.CategoryTheory.Comma.Arrow

/-!
# Antitone Galois connection and closure properties of left and right lifting properties

Source: https://mathoverflow.net/questions/262884 (question body)

The question defines a weak orthogonality class in a category `C` as a class of morphisms
`R` satisfying `R = llp(rlp(R))`, where `llp(A)` and `rlp(A)` denote the classes of
morphisms with the left and right lifting property with respect to `A`.

We formalize the Galois connection and closure identities for `llp` and `rlp` on sets of
morphisms (`Set (Arrow C)`) in any small category `C`:
1. `S ⊆ llp T ↔ T ⊆ rlp S` for all `S, T : Set (Arrow C)`.
2. `llp (rlp (llp S)) = llp S` and `rlp (llp (rlp S)) = rlp S` (so every `llp S` is a
   weak orthogonality class and `S ↦ llp (rlp S)` is idempotent).

Conventions: `CategoryTheory.SmallCategory`, `CategoryTheory.Arrow`, and
`CategoryTheory.HasLiftingProperty` from Mathlib.

Credit: @yhay81

Not stated: Vopěnka's principle, locally presentable categories, small weak orthogonality
classes, embeddings of posets, and weak factorization systems.
-/

open CategoryTheory

namespace OMA.S_mo_262884

/-- The class of morphisms having the left lifting property with respect to every morphism in `S`. -/
def llp {C : Type} [SmallCategory C] (S : Set (Arrow C)) : Set (Arrow C) :=
  { f : Arrow C | ∀ g ∈ S, HasLiftingProperty f.hom g.hom }

/-- The class of morphisms having the right lifting property with respect to every morphism in `S`. -/
def rlp {C : Type} [SmallCategory C] (S : Set (Arrow C)) : Set (Arrow C) :=
  { g : Arrow C | ∀ f ∈ S, HasLiftingProperty f.hom g.hom }

theorem main :
    ∀ (C : Type) [SmallCategory C] (S T : Set (Arrow C)),
      (S ⊆ llp T ↔ T ⊆ rlp S) ∧
      llp (rlp (llp S)) = llp S ∧
      rlp (llp (rlp S)) = rlp S := by
  sorry

end OMA.S_mo_262884
