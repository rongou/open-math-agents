import Mathlib

/-! # Bundles as Extensions and Jump Phenomena
Source: https://mathoverflow.net/questions/255029

A criterion valid in arbitrary extension dimension: when Hom(A,B)=0,
isomorphism classes of middle terms are exactly orbits of extension classes under
endpoint automorphisms. This applies in particular in the familiar slope-vanishing
case (semistable endpoints with slope of A greater than that of B), but requires
no stability assumption on the middle term.
-/

open CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_255029
universe v u

/-- A short exact sequence expressed by the kernel and cokernel properties. -/
structure Extension {D : Type u} [Category.{v} D] [HasZeroMorphisms D] (A B : D) where
  V : D
  i : A ⟶ V
  p : V ⟶ B
  zero : i ≫ p = 0
  mono_i : Mono i
  epi_p : Epi p
  lift : ∀ {X : D} (f : X ⟶ V), f ≫ p = 0 → ∃ g : X ⟶ A, g ≫ i = f
  desc : ∀ {X : D} (f : V ⟶ X), i ≫ f = 0 → ∃ g : B ⟶ X, p ≫ g = f

/-- Equivalence of extensions allowing arbitrary endpoint automorphisms. -/
def EndpointOrbit {D : Type u} [Category.{v} D] [HasZeroMorphisms D] {A B : D}
    (e f : Extension A B) : Prop :=
  ∃ (a : A ≅ A) (b : B ≅ B) (h : e.V ≅ f.V),
    e.i ≫ h.hom = a.hom ≫ f.i ∧ h.hom ≫ f.p = e.p ≫ b.hom

theorem main : ∀ {D : Type u} [Category.{v} D] [HasZeroMorphisms D] {A B : D}
    (e f : Extension A B),
    (EndpointOrbit e f ↔ ∃ h : e.V ≅ f.V,
      e.i ≫ h.hom ≫ f.p = 0 ∧ f.i ≫ h.inv ≫ e.p = 0) ∧
    ((∀ t : A ⟶ B, t = 0) → (Nonempty (e.V ≅ f.V) ↔ EndpointOrbit e f)) := by
  sorry
end OMA.S_mo_255029
