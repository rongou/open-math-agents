import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.Algebra.Homology.HomologySequence

open CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_28827

universe v u

/-- An object `X` of an abelian category `B` is `F`-acyclic if all positive
right derived functors `(R^p F)(X)` (`p ≠ 0`) vanish. -/
def IsFAcyclic {B C : Type u} [Category.{v} B] [Category.{v} C]
    [Abelian B] [EnoughInjectives B] [Abelian C]
    (F : B ⥤ C) [F.Additive] (X : B) : Prop :=
  ∀ p : ℕ, p ≠ 0 → IsZero ((F.rightDerived p).obj X)

/-- A morphism of `ℕ`-indexed cochain complexes is a quasi-isomorphism if it
induces an isomorphism on cohomology in every degree `n : ℕ`. -/
def IsQuasiIso {C : Type u} [Category.{v} C] [Abelian C]
    {K L : CochainComplex C ℕ} (q : K ⟶ L) : Prop :=
  ∀ n : ℕ, IsIso (HomologicalComplex.homologyMap q n)

/-- Canonical isomorphism identifying `((G ⋙ F).mapHomologicalComplex _).obj K`
with `(F.mapHomologicalComplex _).obj ((G.mapHomologicalComplex _).obj K)`. -/
noncomputable def compComplexIso {A B C : Type u}
    [Category.{v} A] [Category.{v} B] [Category.{v} C]
    [Abelian A] [Abelian B] [Abelian C]
    (G : A ⥤ B) [G.Additive] (F : B ⥤ C) [F.Additive]
    (K : CochainComplex A ℕ) :
    ((G ⋙ F).mapHomologicalComplex (ComplexShape.up ℕ)).obj K ≅
      (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj
        ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj K) :=
  ((Functor.mapHomologicalComplexCompIso (Iso.refl (G ⋙ F)) (ComplexShape.up ℕ)).symm).app K

/-- Characterizing property of the first Grothendieck spectral sequence edge map
`e₁ : G ⋙ R^p F ⟶ R^p(G ⋙ F)`: for every object `X : A`, injective resolution `I` of `X`,
injective resolution `J` of `G X`, injective cochain resolution `q : G(I) ⟶ K`, and cochain
lift `f : J ⟶ K` agreeing with `G(I.ι) ≫ q` in degree `0`, `e₁` intertwines the cohomology
maps induced by `F(q)` and `F(f)`. -/
def IsRightDerivedEdge1 {A B C : Type u}
    [Category.{v} A] [Category.{v} B] [Category.{v} C]
    [Abelian A] [EnoughInjectives A] [Abelian B] [EnoughInjectives B] [Abelian C]
    (G : A ⥤ B) [G.Additive] (F : B ⥤ C) [F.Additive] (p : ℕ)
    (e₁ : G ⋙ F.rightDerived p ⟶ (G ⋙ F).rightDerived p) : Prop :=
  ∀ (X : A) (I : InjectiveResolution X) (J : InjectiveResolution (G.obj X))
    (K : CochainComplex B ℕ) (_ : ∀ n, Injective (K.X n))
    (q : (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex ⟶ K)
    (_ : IsQuasiIso q)
    (f : J.cocomplex ⟶ K),
    J.ι.f 0 ≫ f.f 0 = G.map (I.ι.f 0) ≫ q.f 0 →
    e₁.app X ≫ (I.isoRightDerivedObj (G ⋙ F) p).hom ≫
        HomologicalComplex.homologyMap (compComplexIso G F I.cocomplex).hom p ≫
        HomologicalComplex.homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map q) p =
      (J.isoRightDerivedObj F p).hom ≫
        HomologicalComplex.homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map f) p

/-- Characterizing property of the second Grothendieck spectral sequence edge map
`e₂ : R^q(G ⋙ F) ⟶ R^q G ⋙ F`: for every object `X : A` and injective resolution `I` of `X`,
on the `q`-th cocycles of `G(I)`, `e₂` agrees with applying `F` to the canonical projection
from cocycles to cohomology. -/
def IsRightDerivedEdge2 {A B C : Type u}
    [Category.{v} A] [Category.{v} B] [Category.{v} C]
    [Abelian A] [EnoughInjectives A] [Abelian B] [Abelian C]
    (G : A ⥤ B) [G.Additive] (F : B ⥤ C) [F.Additive] (q : ℕ)
    (e₂ : (G ⋙ F).rightDerived q ⟶ G.rightDerived q ⋙ F) : Prop :=
  ∀ (X : A) (I : InjectiveResolution X),
    let S := ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).sc q
    (F.mapShortComplex.obj S).liftCycles (F.map S.iCycles)
        (by change F.map S.iCycles ≫ F.map S.g = 0; rw [← F.map_comp]; simp) ≫
      (F.mapShortComplex.obj S).homologyπ ≫
      HomologicalComplex.homologyMap (compComplexIso G F I.cocomplex).inv q ≫
      (I.isoRightDerivedObj (G ⋙ F) q).inv ≫
      e₂.app X ≫
      F.map (I.isoRightDerivedObj G q).hom =
    F.map S.homologyπ

/-- Cochain map `(G'.mapHomologicalComplex _).obj I'.cocomplex ⟶ (G.mapHomologicalComplex _).obj I.cocomplex`
induced by a natural transformation `β : G' ⟶ U ⋙ G` and a cochain lift `u : U(I') ⟶ I`. -/
noncomputable def baseChangeComplexMap {A' A B : Type u}
    [Category.{v} A'] [Category.{v} A] [Category.{v} B]
    [Abelian A'] [Abelian A] [Abelian B]
    (U : A' ⥤ A) [U.Additive]
    (G' : A' ⥤ B) [G'.Additive] (G : A ⥤ B) [G.Additive]
    (β : G' ⟶ U ⋙ G)
    {K' : CochainComplex A' ℕ} {K : CochainComplex A ℕ}
    (u : (U.mapHomologicalComplex (ComplexShape.up ℕ)).obj K' ⟶ K) :
    (G'.mapHomologicalComplex (ComplexShape.up ℕ)).obj K' ⟶
      (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj K :=
  (NatTrans.mapHomologicalComplex β (ComplexShape.up ℕ)).app K' ≫
    (compComplexIso U G K').hom ≫
    (G.mapHomologicalComplex (ComplexShape.up ℕ)).map u

/-- Main theorem for `mo-28827` (Natural morphisms in the Grothendieck spectral sequence):
In the setting of Weibel 5.8 (abelian categories with enough injectives and left exact additive
functors `G : A ⥤ B`, `F : B ⥤ C`):
1. Every `ℕ`-indexed cochain complex in `B` admits a quasi-isomorphism to a complex of
   injective objects, and any quasi-isomorphism between `F`-acyclic complexes stays a
   quasi-isomorphism after applying `F`.
2. When `G` sends injectives to `F`-acyclic objects, there exists a unique natural edge
   morphism `e₁ : G ⋙ R^p F ⟶ R^p(G ⋙ F)` satisfying `IsRightDerivedEdge1`; it reduces to
   the identity at `p = 0` under `rightDerivedZeroIsoSelf`, and is natural in both `F` and `G`.
3. For any left exact additive `G, F`, there exists a unique natural edge morphism
   `e₂ : R^q(G ⋙ F) ⟶ R^q G ⋙ F` satisfying `IsRightDerivedEdge2`; it reduces to the
   identity at `q = 0` under `rightDerivedZeroIsoSelf`, and is natural in both `F` and `G`.
4. (Leray / base-change naturality) Given an exact additive functor `U : A' ⥤ A` and a
   natural transformation `β : G' ⟶ U ⋙ G`, the induced maps on `R^q(G' ⋙ F)` and `R^q G'`
   commute with `e₂`. -/
theorem main :
    -- Part 1: Injective resolution of complexes and acyclic resolution lemma
    (∀ {B C : Type u} [Category.{v} B] [Category.{v} C]
      [Abelian B] [EnoughInjectives B] [Abelian C]
      (F : B ⥤ C) [F.Additive] [PreservesFiniteLimits F],
      (∀ (K : CochainComplex B ℕ),
        ∃ (I : CochainComplex B ℕ) (q : K ⟶ I),
          (∀ n, Injective (I.X n)) ∧ IsQuasiIso q) ∧
      (∀ (K L : CochainComplex B ℕ) (q : K ⟶ L),
        (∀ n, IsFAcyclic F (K.X n)) → (∀ n, IsFAcyclic F (L.X n)) →
        IsQuasiIso q →
        IsQuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map q))) ∧
    -- Part 2: First edge morphism e₁ : G ⋙ R^p F ⟶ R^p(G ⋙ F)
    (∀ {A B C : Type u} [Category.{v} A] [Category.{v} B] [Category.{v} C]
      [Abelian A] [EnoughInjectives A] [Abelian B] [EnoughInjectives B] [Abelian C],
      (∀ (G : A ⥤ B) [G.Additive] [PreservesFiniteLimits G]
        (F : B ⥤ C) [F.Additive] [PreservesFiniteLimits F]
        (_ : ∀ (I : A) [Injective I], IsFAcyclic F (G.obj I)) (p : ℕ),
        ∃! e₁ : G ⋙ F.rightDerived p ⟶ (G ⋙ F).rightDerived p,
          IsRightDerivedEdge1 G F p e₁) ∧
      (∀ (G : A ⥤ B) [G.Additive] [PreservesFiniteLimits G]
        (F : B ⥤ C) [F.Additive] [PreservesFiniteLimits F]
        (e₁ : G ⋙ F.rightDerived 0 ⟶ (G ⋙ F).rightDerived 0),
        IsRightDerivedEdge1 G F 0 e₁ →
        letI : PreservesFiniteLimits (G ⋙ F) := comp_preservesFiniteLimits G F
        e₁ ≫ (G ⋙ F).rightDerivedZeroIsoSelf.hom =
          Functor.whiskerLeft G F.rightDerivedZeroIsoSelf.hom) ∧
      (∀ (G : A ⥤ B) [G.Additive] [PreservesFiniteLimits G]
        (F F' : B ⥤ C) [F.Additive] [PreservesFiniteLimits F]
        [F'.Additive] [PreservesFiniteLimits F']
        (_ : ∀ (I : A) [Injective I], IsFAcyclic F (G.obj I))
        (_ : ∀ (I : A) [Injective I], IsFAcyclic F' (G.obj I))
        (α : F ⟶ F') (p : ℕ)
        (e₁ : G ⋙ F.rightDerived p ⟶ (G ⋙ F).rightDerived p)
        (e₁' : G ⋙ F'.rightDerived p ⟶ (G ⋙ F').rightDerived p),
        IsRightDerivedEdge1 G F p e₁ → IsRightDerivedEdge1 G F' p e₁' →
        e₁ ≫ NatTrans.rightDerived (Functor.whiskerLeft G α) p =
          Functor.whiskerLeft G (NatTrans.rightDerived α p) ≫ e₁') ∧
      (∀ (G G' : A ⥤ B) [G.Additive] [PreservesFiniteLimits G]
        [G'.Additive] [PreservesFiniteLimits G']
        (F : B ⥤ C) [F.Additive] [PreservesFiniteLimits F]
        (_ : ∀ (I : A) [Injective I], IsFAcyclic F (G.obj I))
        (_ : ∀ (I : A) [Injective I], IsFAcyclic F (G'.obj I))
        (β : G ⟶ G') (p : ℕ)
        (e₁ : G ⋙ F.rightDerived p ⟶ (G ⋙ F).rightDerived p)
        (e₁' : G' ⋙ F.rightDerived p ⟶ (G' ⋙ F).rightDerived p),
        IsRightDerivedEdge1 G F p e₁ → IsRightDerivedEdge1 G' F p e₁' →
        e₁ ≫ NatTrans.rightDerived (Functor.whiskerRight β F) p =
          Functor.whiskerRight β (F.rightDerived p) ≫ e₁')) ∧
    -- Part 3: Second edge morphism e₂ : R^q(G ⋙ F) ⟶ R^q G ⋙ F
    (∀ {A B C : Type u} [Category.{v} A] [Category.{v} B] [Category.{v} C]
      [Abelian A] [EnoughInjectives A] [Abelian B] [Abelian C],
      (∀ (G : A ⥤ B) [G.Additive] [PreservesFiniteLimits G]
        (F : B ⥤ C) [F.Additive] [PreservesFiniteLimits F] (q : ℕ),
        ∃! e₂ : (G ⋙ F).rightDerived q ⟶ G.rightDerived q ⋙ F,
          IsRightDerivedEdge2 G F q e₂) ∧
      (∀ (G : A ⥤ B) [G.Additive] [PreservesFiniteLimits G]
        (F : B ⥤ C) [F.Additive] [PreservesFiniteLimits F]
        (e₂ : (G ⋙ F).rightDerived 0 ⟶ G.rightDerived 0 ⋙ F),
        IsRightDerivedEdge2 G F 0 e₂ →
        letI : PreservesFiniteLimits (G ⋙ F) := comp_preservesFiniteLimits G F
        e₂ ≫ Functor.whiskerRight G.rightDerivedZeroIsoSelf.hom F =
          (G ⋙ F).rightDerivedZeroIsoSelf.hom) ∧
      (∀ (G : A ⥤ B) [G.Additive] [PreservesFiniteLimits G]
        (F F' : B ⥤ C) [F.Additive] [PreservesFiniteLimits F]
        [F'.Additive] [PreservesFiniteLimits F']
        (α : F ⟶ F') (q : ℕ)
        (e₂ : (G ⋙ F).rightDerived q ⟶ G.rightDerived q ⋙ F)
        (e₂' : (G ⋙ F').rightDerived q ⟶ G.rightDerived q ⋙ F'),
        IsRightDerivedEdge2 G F q e₂ → IsRightDerivedEdge2 G F' q e₂' →
        e₂ ≫ Functor.whiskerLeft (G.rightDerived q) α =
          NatTrans.rightDerived (Functor.whiskerLeft G α) q ≫ e₂') ∧
      (∀ (G G' : A ⥤ B) [G.Additive] [PreservesFiniteLimits G]
        [G'.Additive] [PreservesFiniteLimits G']
        (F : B ⥤ C) [F.Additive] [PreservesFiniteLimits F]
        (β : G ⟶ G') (q : ℕ)
        (e₂ : (G ⋙ F).rightDerived q ⟶ G.rightDerived q ⋙ F)
        (e₂' : (G' ⋙ F).rightDerived q ⟶ G'.rightDerived q ⋙ F),
        IsRightDerivedEdge2 G F q e₂ → IsRightDerivedEdge2 G' F q e₂' →
        e₂ ≫ Functor.whiskerRight (NatTrans.rightDerived β q) F =
          NatTrans.rightDerived (Functor.whiskerRight β F) q ≫ e₂')) ∧
    -- Part 4: Leray / base-change naturality square for e₂
    (∀ {A' A B C : Type u} [Category.{v} A'] [Category.{v} A] [Category.{v} B] [Category.{v} C]
      [Abelian A'] [EnoughInjectives A'] [Abelian A] [EnoughInjectives A] [Abelian B] [Abelian C]
      (U : A' ⥤ A) [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
      (G' : A' ⥤ B) [G'.Additive] [PreservesFiniteLimits G']
      (G : A ⥤ B) [G.Additive] [PreservesFiniteLimits G]
      (F : B ⥤ C) [F.Additive] [PreservesFiniteLimits F]
      (β : G' ⟶ U ⋙ G) (q : ℕ)
      (e₂' : (G' ⋙ F).rightDerived q ⟶ G'.rightDerived q ⋙ F)
      (e₂ : (G ⋙ F).rightDerived q ⟶ G.rightDerived q ⋙ F),
      IsRightDerivedEdge2 G' F q e₂' → IsRightDerivedEdge2 G F q e₂ →
      ∀ (X' : A') (I' : InjectiveResolution X') (I : InjectiveResolution (U.obj X'))
        (u : (U.mapHomologicalComplex (ComplexShape.up ℕ)).obj I'.cocomplex ⟶ I.cocomplex),
        U.map (I'.ι.f 0) ≫ u.f 0 = I.ι.f 0 →
        let ψ := baseChangeComplexMap U G' G β u
        let βFG : ((G' ⋙ F).rightDerived q).obj X' ⟶ ((G ⋙ F).rightDerived q).obj (U.obj X') :=
          (I'.isoRightDerivedObj (G' ⋙ F) q).hom ≫
            HomologicalComplex.homologyMap (compComplexIso G' F I'.cocomplex).hom q ≫
            HomologicalComplex.homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ) q ≫
            HomologicalComplex.homologyMap (compComplexIso G F I.cocomplex).inv q ≫
            (I.isoRightDerivedObj (G ⋙ F) q).inv
        let βG : (G'.rightDerived q).obj X' ⟶ (G.rightDerived q).obj (U.obj X') :=
          (I'.isoRightDerivedObj G' q).hom ≫
            HomologicalComplex.homologyMap ψ q ≫
            (I.isoRightDerivedObj G q).inv
        βFG ≫ e₂.app (U.obj X') = e₂'.app X' ≫ F.map βG) := by
  sorry

end OMA.S_mo_28827
