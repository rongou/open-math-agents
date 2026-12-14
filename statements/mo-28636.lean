import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Yoneda

/-! # Grothendieck construction of a representable presheaf as the slice category
Source: https://mathoverflow.net/questions/28636
Credit: @yhay81

For any small category $D$ and object $d \in D$, let $\Delta^d = y(d) : D^{\mathrm{op}} \to \mathrm{Type}$
be the representable presheaf (`yoneda.obj d`), and let $\mathrm{Gr}(y(d))$ be its
Grothendieck construction (opposite of the category of elements, `(yoneda.obj d).Elementsᵒᵖ`).
As stated in comment 4 of MO 28636, $\mathrm{Gr}(y(d))$ is equivalent to the slice
category $D \downarrow d$ (`Over d`), and the equivalence commutes with the canonical
projections to $D$ (`(Functor.Elements.π (yoneda.obj d)).op` and `Over.forget d`).
-/
namespace OMA.S_mo_28636

open CategoryTheory

theorem main :
    ∀ (D : Type) [SmallCategory D] (d : D),
      ∃ e : (yoneda.obj d).Elementsᵒᵖ ≌ Over d,
        Nonempty (e.functor ⋙ Over.forget d ≅
          (CategoryOfElements.π (yoneda.obj d)).op ⋙ (CategoryTheory.opOpEquivalence D).functor) := by
  sorry

end OMA.S_mo_28636
