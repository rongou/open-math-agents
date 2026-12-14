import Mathlib

/-!
# Pseudo cartesian natural transformations and fibrations

Source: https://mathoverflow.net/questions/495658
Credit: @bufoproover

A natural transformation is cartesian if all its naturality squares are
pullbacks. A pseudonatural transformation is pseudocartesian if all its
naturality squares are pseudopullbacks. Given pseudofunctors F and G from
Cᵒᵖ to Cat and a pseudonatural transformation α from F to G, what property
of the induced morphism of fibrations over C corresponds to
pseudocartesianness? The same question is asked for a natural transformation
between set-valued presheaves, using pullbacks instead of pseudopullbacks.

For each base arrow u : c ⟶ d, the pseudopullback condition means that the
comparison from F(d) to the iso-comma category of α at c and reindexing
along u in G is an equivalence. Write H for the functor induced by α on the
contravariant Grothendieck constructions. A map is vertical over an object
if it lies over the identity of that object. The characterization is that
both of the following hold for every u:
* Each cartesian arrow over u with source H(x) lifts to a cartesian arrow
  over u with source x, up to a vertical isomorphism on the target.
* Given two cartesian arrows over u in the source fibration, a vertical map
  between their sources, and a vertical map between their image targets
  making the image square commute, there is a unique vertical map between
  the original targets that makes the original square commute and maps to
  the given target map. The map between the sources need not be invertible.

For presheaves, the categories of elements are oriented over C, not Cᵒᵖ.
The induced functor is a discrete opfibration exactly when all the
naturality squares are pullbacks. A discrete opfibration lifts every arrow
out of the image of an object uniquely with that object as source, with
uniqueness including the target.
-/

namespace OMA.S_mo_495658

open CategoryTheory CategoryTheory.Limits

variable {A B T X : Type*} [Category A] [Category B] [Category T] [Category X]

abbrev IsoComma (L : A ⥤ T) (R : B ⥤ T) :=
  ObjectProperty.FullSubcategory (fun z : Comma L R => IsIso z.hom)

def isoCommaComparison (U : X ⥤ A) (V : X ⥤ B) (L : A ⥤ T) (R : B ⥤ T)
    (e : U ⋙ L ≅ V ⋙ R) : X ⥤ IsoComma L R where
  obj x := ⟨⟨U.obj x, V.obj x, e.hom.app x⟩, by
    let i : L.obj (U.obj x) ≅ R.obj (V.obj x) :=
      { hom := e.hom.app x
        inv := e.inv.app x
        hom_inv_id := congrArg (fun η : (U ⋙ L) ⟶ (U ⋙ L) => η.app x) e.hom_inv_id
        inv_hom_id := congrArg (fun η : (V ⋙ R) ⟶ (V ⋙ R) => η.app x) e.inv_hom_id }
    exact (inferInstance : IsIso i.hom)⟩
  map f := ⟨⟨U.map f, V.map f, e.hom.naturality f⟩⟩
  map_id x := by
    apply ObjectProperty.hom_ext
    apply CommaMorphism.ext
    · exact U.map_id x
    · exact V.map_id x
  map_comp f g := by
    apply ObjectProperty.hom_ext
    apply CommaMorphism.ext
    · exact U.map_comp f g
    · exact V.map_comp f g

variable {C E D : Type*} [Category C] [Category E] [Category D]

def HasCartesianArrowLifting (p : E ⥤ C) (q : D ⥤ C) (H : E ⥤ D) : Prop :=
  ∀ (c d : C) (u : c ⟶ d),
    (∀ (x : E) (z : D) (f : H.obj x ⟶ z),
      p.obj x = c → q.IsStronglyCartesian u f →
      ∃ (y : E) (g : x ⟶ y) (i : H.obj y ≅ z),
        p.IsStronglyCartesian u g ∧ q.IsHomLift (𝟙 d) i.hom ∧
          H.map g ≫ i.hom = f) ∧
    (∀ (x₁ y₁ x₂ y₂ : E) (f₁ : x₁ ⟶ y₁) (f₂ : x₂ ⟶ y₂)
        (h : x₁ ⟶ x₂) (k : H.obj y₁ ⟶ H.obj y₂),
      p.IsStronglyCartesian u f₁ → p.IsStronglyCartesian u f₂ →
      p.IsHomLift (𝟙 c) h → q.IsHomLift (𝟙 d) k →
      H.map h ≫ H.map f₂ = H.map f₁ ≫ k →
      ∃! l : y₁ ⟶ y₂, p.IsHomLift (𝟙 d) l ∧ h ≫ f₂ = f₁ ≫ l ∧ H.map l = k)

variable {F G : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}

def naturalityIso (α : Pseudofunctor.StrongTrans F G)
    {a b : LocallyDiscrete Cᵒᵖ} (u : a ⟶ b) :
    (F.map u).toFunctor ⋙ (α.app b).toFunctor ≅
      (α.app a).toFunctor ⋙ (G.map u).toFunctor where
  hom := (α.naturality u).hom.toNatTrans
  inv := (α.naturality u).inv.toNatTrans
  hom_inv_id := by
    simpa using congrArg
      (fun η : (F.map u ≫ α.app b) ⟶ (F.map u ≫ α.app b) => η.toNatTrans)
      (α.naturality u).hom_inv_id
  inv_hom_id := by
    simpa using congrArg
      (fun η : (α.app a ≫ G.map u) ⟶ (α.app a ≫ G.map u) => η.toNatTrans)
      (α.naturality u).inv_hom_id

def IsPseudocartesian (α : Pseudofunctor.StrongTrans F G) : Prop :=
  ∀ (a b : LocallyDiscrete Cᵒᵖ) (u : a ⟶ b),
    (isoCommaComparison (F.map u).toFunctor (α.app a).toFunctor
      (α.app b).toFunctor (G.map u).toFunctor (naturalityIso α u)).IsEquivalence

def IsDiscreteOpfibration (H : E ⥤ D) : Prop :=
  ∀ (x : E) (z : D) (f : H.obj x ⟶ z),
    ∃! k : Σ y : E, x ⟶ y, H.IsHomLift f k.2

variable (S : Type*) [Category S]

theorem main :
    (∀ (F G : Pseudofunctor (LocallyDiscrete Sᵒᵖ) Cat)
        (α : Pseudofunctor.StrongTrans F G),
      IsPseudocartesian α ↔
        HasCartesianArrowLifting (Pseudofunctor.CoGrothendieck.forget F)
          (Pseudofunctor.CoGrothendieck.forget G)
          (Pseudofunctor.CoGrothendieck.map α)) ∧
    (let Presheaves := Sᵒᵖ ⥤ Type*
     ∀ (P Q : Presheaves) (β : P ⟶ Q),
       (∀ (a b : Sᵒᵖ) (u : a ⟶ b),
         IsPullback (P.map u) (β.app a) (β.app b) (Q.map u)) ↔
         IsDiscreteOpfibration (NatTrans.mapElements β).op) := by
  sorry

end OMA.S_mo_495658
