import Mathlib

/-!
# The diagram in Laumon-Moret-Bailly Corollary 1.6.2 (b) is Cartesian (with the diagonal at the bottom)
Source: https://mathoverflow.net/questions/203931
Fibre products of sheaves on the big etale site are computed sectionwise, so the Cartesian
property can be checked on sets of sections. For maps `X --f--> Y --g--> Z` and a test
map `y : U -> Y`, consider the square with top row the inclusion `X x_Y U -> X x_Z U`, bottom row the
diagonal `Y -> Y x_Z Y`, left column `(x,u) |-> y u` and right column `(x,u) |-> (f x, y u)`.
The claim: it commutes and is a pullback square, i.e. `X x_Y U` is the base change of `X x_Z U`
along the diagonal of `Y` over `Z`. This is the correction the asker proposes (bottom row
`Y -> Y x_Z Y` instead of `Y x_Z Y -> Y x_S Y`). Explicit fibre products of types are used.
-/

namespace OMA.S_mo_203931

/-- fibre product `A x_C B` of types over `C`, as a subtype of the product. -/
abbrev FP {A B C : Type} (a : A → C) (b : B → C) : Type := {p : A × B // a p.1 = b p.2}

theorem main : ∀ {X Y Z U : Type} (f : X → Y) (g : Y → Z) (y : U → Y),
    -- the square commutes: (f x, y u) is the diagonal image of y u when f x = y u
    (∀ p : FP f y, ((f p.1.1, y p.1.2) : Y × Y) = (y p.1.2, y p.1.2)) ∧
    -- and it is a pullback: pairs (w, t) of an element of `X x_Z U` and a point of `Y` with
    -- `(f x, y u) = (t, t)` correspond uniquely to elements of `X x_Y U`
    (∀ (w : FP (g ∘ f) (g ∘ y)) (t : Y), (f w.1.1, y w.1.2) = (t, t) →
      ∃! p : FP f y, p.1 = w.1 ∧ y p.1.2 = t) := by
  sorry

end OMA.S_mo_203931
