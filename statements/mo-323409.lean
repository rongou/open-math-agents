import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Groupoid
import Mathlib.CategoryTheory.SingleObj

/-!
# Condition on a groupoid to be equivalent to a single-object group

Source: https://mathoverflow.net/questions/323409
Credit: @yhay81

Question 1 asks when a groupoid `𝒢` is weakly/Morita equivalent to a single-object groupoid
`(H ⇉ *)` associated to a group `H`, noting that `(H ⇉ *)` is transitive and that any
transitive groupoid is equivalent to its isotropy group `𝒢_x` at any object `x`.

We formalize this exact categorical characterization for any nonempty groupoid `G`:
1. `G` is categorically equivalent (`SingleObj H ≌ G`) to a single-object groupoid for some
   group `H` if and only if `G` is transitive (`∀ x y : G, Nonempty (x ⟶ y)`).
2. Whenever `G` is transitive, for every object `x : G` there is an equivalence of categories
   `SingleObj (CategoryTheory.Aut x) ≌ G`.
-/

namespace OMA.S_mo_323409

open CategoryTheory

theorem main :
    ∀ {G : Type} [Groupoid.{0} G] [Nonempty G],
      ((∃ (H : Type) (_ : Group H), Nonempty (SingleObj H ≌ G)) ↔
        ∀ x y : G, Nonempty (x ⟶ y)) ∧
      ((∀ x y : G, Nonempty (x ⟶ y)) →
        ∀ x : G, Nonempty (SingleObj (Aut x) ≌ G)) := by
  sorry

end OMA.S_mo_323409
