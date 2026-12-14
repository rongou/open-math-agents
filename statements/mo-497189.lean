import Mathlib

/-!
# Cosheaves have enough projectives?

Source: https://mathoverflow.net/questions/497189 (asked 2025-07-04, "Cosheaves have enough
projectives?"; question text as mirrored at https://lefttosolve.com/p/mo-497189)

The question. The author asks whether the category of cosheaves of modules over a general
topological space has enough projective objects. The question quotes an accepted answer saying
this holds and citing the thesis "Sheaves, Cosheaves and Applications", whose Claim 7.1.9 proves
it for cosheaves on posets (Alexandrov spaces) and which asserts the general case without proof
or reference. The author is sceptical that the argument carries over and asks for a reference or
an argument that it holds for general topological spaces.

Which part is stated. The problem is a yes/no question about every topological space, so the
statement is its universal reading: for EVERY topological space `X` and EVERY ring `R`, the
category of `R`-module-valued cosheaves on `X` has enough projective objects, in the sense of
Mathlib's `EnoughProjectives`: every object `F` admits an epimorphism `P ⟶ F` from a projective
object `P`. Nothing is simplified: the spaces are arbitrary, the coefficient ring is arbitrary
(the question speaks of modules over a ring), and the category is the full category of cosheaves.

Conventions.
- A cosheaf is a covariant functor from the poset of open sets `Opens X` (ordered by inclusion,
  arrows `U ⟶ V` for `U ≤ V`) to `ModuleCat R` satisfying the cosheaf axiom: for every open `U`
  and every covering sieve `S` of `U` for the Grothendieck topology `Opens.grothendieckTopology X`,
  the value `F U` is the colimit of `F` restricted to `S`. This is the standard definition, dual to
  the sheaf condition for sieves. Concretely it says `Hom(F U, E)` is a sheaf of sets for every
  module `E`, which is what Mathlib's `Presheaf.IsSheaf` checks on the opposite category. The
  empty cover of `⊥ = ∅` is covering, so it forces `F ∅ = 0` (no separate axiom is needed).
- Morphisms of cosheaves are natural transformations (the full subcategory of the functor
  category).
- `EnoughProjectives` is Mathlib's notion: projectivity is the lifting property against
  epimorphisms in the category of cosheaves, as the question intends.
- Sizes. The space `X`, the ring `R` and the modules all live in one universe `u`, the usual
  set-theoretic setting (one universe of sets). In particular `ModuleCat.{u} R` has all colimits
  indexed by the (`u`-small) covering sieves of `X`, so the cosheaf condition and the direct sums
  of cosheaves behave as in the source; no larger space is paired with smaller modules.
-/

universe u

open CategoryTheory TopologicalSpace

namespace OMA.S_mo_497189

/-- A cosheaf of `R`-modules on the topological space `X`: a covariant functor
`F : Opens X ⥤ ModuleCat R` such that for every open `U` and every covering sieve `S` of `U`
(for `Opens.grothendieckTopology X`), `F U` is the colimit of `F` over `S`. Formally, `F.op` is a
sheaf for the opens Grothendieck topology with values in `(ModuleCat R)ᵒᵖ`. -/
def IsCosheaf {X : Type u} [TopologicalSpace X] {R : Type u} [Ring R]
    (F : Opens X ⥤ ModuleCat.{u} R) : Prop :=
  CategoryTheory.Presheaf.IsSheaf (Opens.grothendieckTopology X) F.op

/-- The property of being a cosheaf of `R`-modules on `X`, as an object property of the functor
category `Opens X ⥤ ModuleCat R`. -/
def cosheafProperty (X : Type u) [TopologicalSpace X] (R : Type u) [Ring R] :
    ObjectProperty (Opens X ⥤ ModuleCat.{u} R) :=
  fun F => IsCosheaf F

/-- The category of cosheaves of `R`-modules on `X`: the full subcategory of
`Opens X ⥤ ModuleCat R` on the cosheaves, with morphisms natural transformations. -/
abbrev CosheafCat (X : Type u) [TopologicalSpace X] (R : Type u) [Ring R] :=
  (cosheafProperty X R).FullSubcategory

/-- For every topological space `X` and every ring `R`, the category of cosheaves of
`R`-modules on `X` has enough projective objects. -/
theorem main :
    ∀ (X : Type u) [TopologicalSpace X] (R : Type u) [Ring R],
      EnoughProjectives (CosheafCat X R) := by
  sorry

end OMA.S_mo_497189
