import Mathlib

/-!
# Distinguishing the two reducible fibers by coherent cohomology

Source: https://mathoverflow.net/questions/321934

Let the two components be closed subschemes of a scheme locally of finite
type over an algebraically closed field. Their finite intersection consists
of closed points in both fiber types in the question. Endow this set with
its reduced closed subscheme structure, with inclusion `i : Z ⟶ X`.
The coherent sheaf on the ambient scheme is `i_* 𝒪_Z`. The finite
generation condition below expresses its local presentation by a quotient
on every affine open. Its zeroth cohomology is `Γ(Z, ⊤)`, with the scalar
action induced by the structure map. Its dimension is two for type I₂
and one for type III.
-/

namespace OMA.S_mo_321934

open AlgebraicGeometry CategoryTheory

universe u

theorem main :
    ∀ {k : Type u} [Field k] [IsAlgClosed k] {X C D : Scheme.{u}}
      (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f]
      (c : C ⟶ X) (d : D ⟶ X) [IsClosedImmersion c] [IsClosedImmersion d],
    (Set.range c ∩ Set.range d).Finite →
    (∀ x ∈ Set.range c ∩ Set.range d, IsClosed ({x} : Set X)) →
    ∃ (Z : Scheme.{u}) (i : Z ⟶ X),
      IsClosedImmersion i ∧ AlgebraicGeometry.IsReduced Z ∧
      Set.range i = Set.range c ∩ Set.range d ∧
      (∀ U : X.affineOpens, (RingHom.ker (i.app U.1).hom).FG) ∧
      (letI : Algebra k Γ(Z, ⊤) :=
        ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (i ≫ f).appTop).hom.toAlgebra
       Module.finrank k Γ(Z, ⊤) = Nat.card ↥(Set.range c ∩ Set.range d)) := by
  sorry

end OMA.S_mo_321934
