import Mathlib
/-! # What is the colimit closure of the finite endomorphism spectra?
https://mathoverflow.net/questions/416366

Interface formulation, using the homotopy category for maps. `J`, `Ix`, `obj`,
`hcol` index small homotopy-coherent diagrams, their vertices and their actual
homotopy colimits (not ordinary colimits in the homotopy category). We only need
the finite-spectrum density theorem and sequential telescopes among those diagrams.
The telescope facts are the mapping-out existence part of Milnor's sequence and
the elementwise description of stable homotopy groups of a telescope.
-/
namespace OMA.S_mo_416366
open CategoryTheory
universe u v w z
structure SpectralData (C : Type u) [Category.{v} C] where
  finite : C → Prop
  sphere : C
  sphere_fin : finite sphere
  wedge : C → C → C
  wedge_fin : ∀ {A B}, finite A → finite B → finite (wedge A B)
  left : ∀ A B, Retract A (wedge A B)
  right : ∀ A B, Retract B (wedge A B)
  dual : Cᵒᵖ ⥤ C
  smash : C ⥤ C ⥤ C
  unitIso : ∀ A, (smash.obj (dual.obj (Opposite.op sphere))).obj A ≅ A
  piS : ℤ → C ⥤ Type v
  whitehead : ∀ {A B} (f : A ⟶ B), (∀ n, Function.Bijective ((piS n).map f)) → IsIso f
  J : Type w
  Ix : J → Type z
  obj : (j : J) → Ix j → C
  hcol : J → C
  density : ∀ X, ∃ j, (∀ i, finite (obj j i)) ∧ Nonempty (hcol j ≅ X)
  tel : ∀ {A : C}, (A ⟶ A) → J
  stages : ∀ {A} (e : A ⟶ A) i, Nonempty (obj (tel e) i ≅ A)
  inc : ∀ {A} (e : A ⟶ A), ℕ → (A ⟶ hcol (tel e))
  step : ∀ {A} (e : A ⟶ A) k, e ≫ inc e (k+1) = inc e k
  lift : ∀ {A X} (e : A ⟶ A) (p : A ⟶ X), e ≫ p = p → ∃ f : hcol (tel e) ⟶ X, ∀ k, inc e k ≫ f = p
  represented : ∀ {A} (e : A ⟶ A) n (x : (piS n).obj (hcol (tel e))), ∃ k a, (piS n).map (inc e k) a = x

theorem main : ∀ {C : Type u} [Category.{v} C] (S : SpectralData.{u,v,w,z} C) (P : C → Prop),
    (∀ {A B}, (A ≅ B) → P A → P B) →
    (∀ A, S.finite A → P ((S.smash.obj (S.dual.obj (Opposite.op A))).obj A)) →
    (∀ j, (∀ i, P (S.obj j i)) → P (S.hcol j)) → ∀ X, P X := by sorry
end OMA.S_mo_416366
