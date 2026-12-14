import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.CategoryTheory.Abelian.Basic

/-!
# Epimorphisms of homological complexes in an abelian category are degreewise epimorphisms

Source: https://mathoverflow.net/questions/107405, answer
("A morphism `h : C → D` of chain complexes in `𝒜` is epi, iff each `h_i : C_i → D_i` is epi").

We formalize this for any small abelian category `A` (`[SmallCategory A] [Abelian A]`), any
index type `ι` and complex shape `c : ComplexShape ι`, and any morphism `h : C ⟶ D` in
`HomologicalComplex A c`: `Epi h ↔ ∀ i : ι, Epi (h.f i)`.

Credit: @yhay81

Not stated here: unbounded resolutions, Spaltenstein's construction, right exactness of
`Ch(F)`, and the characterization of injective complexes.
-/

namespace OMA.S_mo_107405

open CategoryTheory

/-- In an abelian category, a morphism of homological complexes is an epimorphism iff every
degreewise component is an epimorphism. -/
theorem main :
    ∀ {A ι : Type} [SmallCategory A] [Abelian A] {c : ComplexShape ι}
      {C D : HomologicalComplex A c} (h : C ⟶ D),
      Epi h ↔ ∀ i : ι, Epi (h.f i) := by
  sorry

end OMA.S_mo_107405
