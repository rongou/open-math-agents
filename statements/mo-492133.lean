import Mathlib

/-!
# A spectral sequence in Faisceaux pervers by Beilinson, Bernstein, Deligne, Gabber

Asked by asv. Source https://mathoverflow.net/questions/492133
Credit @evnsnclr.

For a ringed space or topos, the sheaf cohomology of the local Ext sheaves of
a bounded-above derived object K and a bounded-below derived object L forms
the second page of a spectral sequence converging to the global Ext groups.

The sentence introducing S and its sheaf of rings is represented by a
Grothendieck topos presented on a small site. A topological space uses its
site of opens. RingCat describes unital rings and the modules are left
modules. The sentence placing K in D⁻ and L in D⁺ specifies cohomological
bounds. These give a bounded-above complex representing K and a
bounded-below complex of injectives representing L. The local Ext in the
displayed formula is the cohomology sheaf of their internal Hom complex.
It is computed by forming the Hom complex on each slice and sheafifying
its cohomology presheaf. See https://mathoverflow.net/posts/comments/1284131

Sheaf cohomology uses the underlying abelian sheaf. Global Ext in degree n
is the additive group of maps K ⟶ L[n] in the derived category.

The displayed formula uses cohomological indexing. The differential
has bidegree (r, 1 − r), the p < 0 columns are zero, and q can be any
integer because K and L are complexes. The convergence arrow means
that the stable page identifies with the associated graded groups of a
finite decreasing filtration in each total degree.

Controls checked numerically over the field of three elements on a point.
For K in degree 0 of dimension 2 and L in degree −2 of dimension 3,
the Hom complex gave dimension 6 in degree −2 only. For a second pair
with nonzero differentials, its cohomology dimensions in degrees −3
through 2 were 1, 2, 3, 3, 2, 1. In both cases these dimensions agreed
with global Ext computed by splitting complexes over a field, and the
second page had only column zero because sections on a point are exact.
-/

namespace OMA.S_mo_492133

open CategoryTheory CategoryTheory.Limits
open Opposite CochainComplex.HomComplex

universe u v

section LocalHom

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{u}}

abbrev restrictModules (U : C) :=
  SheafOfModules.forget.{u} R ⋙ PresheafOfModules.pushforward₀ (Over.forget U) R.obj

abbrev restrictAlong {U V : C} (f : U ⟶ V) :=
  PresheafOfModules.pushforward₀.{u} (Over.map f) ((Over.forget V).op ⋙ R.obj)

instance (U : C) :
    (PresheafOfModules.pushforward₀.{u} (Over.forget U) R.obj).Additive where
  map_add := by intros; ext; rfl

instance {U V : C} (f : U ⟶ V) : (restrictAlong (R := R) f).Additive where
  map_add := by intros; ext; rfl

variable (A B : CochainComplex (SheafOfModules.{u} R) ℤ)

/-- Sections of the internal Hom complex on U. Module sheaves form a full
subcategory of module presheaves, where the restrictions are computed. -/
abbrev localComplex (U : C) :=
  CochainComplex.HomComplex
    (((restrictModules (R := R) U).mapHomologicalComplex _).obj A)
    (((restrictModules (R := R) U).mapHomologicalComplex _).obj B)

def localCochainRestriction {U V : C} (f : U ⟶ V) (n : ℤ) :
    (localComplex A B V).X n →+ (localComplex A B U).X n where
  toFun z := z.map (restrictAlong (R := R) f)
  map_zero' := Cochain.map_zero _ _ _ _
  map_add' z w := Cochain.map_add z w _

def localHomTerm (n : ℤ) : Cᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj U := (localComplex A B U.unop).X n
  map f := AddCommGrpCat.ofHom (localCochainRestriction A B f.unop n)
  map_id U := by
    apply AddCommGrpCat.ext
    intro z
    apply Cochain.ext
    intro p q hpq
    apply PresheafOfModules.hom_ext
    intro W
    change (z.v p q hpq).app (op ((Over.map (𝟙 U.unop)).obj W.unop)) =
      (z.v p q hpq).app W
    apply eq_of_heq
    congr 1
    simp [Over.mapId_eq]
  map_comp f g := by
    apply AddCommGrpCat.ext
    intro z
    apply Cochain.ext
    intro p q hpq
    apply PresheafOfModules.hom_ext
    intro W
    change (z.v p q hpq).app (op ((Over.map (g.unop ≫ f.unop)).obj W.unop)) =
      (z.v p q hpq).app (op ((Over.map f.unop).obj ((Over.map g.unop).obj W.unop)))
    apply eq_of_heq
    congr 1
    rw [Over.mapComp_eq]
    rfl

def localHomDifferential (n m : ℤ) : localHomTerm A B n ⟶ localHomTerm A B m where
  app U := (localComplex A B U.unop).d n m
  naturality U V f := by
    apply AddCommGrpCat.ext
    intro z
    exact δ_map n m z (restrictAlong (R := R) f.unop)

def localHomPresheaf : CochainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℤ where
  X := localHomTerm A B
  d := localHomDifferential A B
  shape n m h := by
    apply NatTrans.ext
    funext U
    exact (localComplex A B U.unop).shape n m h
  d_comp_d' n m k _ _ := by
    apply NatTrans.ext
    funext U
    exact (localComplex A B U.unop).d_comp_d n m k

noncomputable def sheafExt (q : ℤ) : Sheaf J AddCommGrpCat.{u} :=
  (presheafToSheaf J _).obj ((localHomPresheaf A B).homology q)

end LocalHom

noncomputable def sheafCohomology {C : Type u} [SmallCategory C]
    {J : GrothendieckTopology C} (F : Sheaf J AddCommGrpCat.{u}) (p : ℤ) :
    AddCommGrpCat.{u + 1} :=
  letI : HasExt.{u + 1} (Sheaf J AddCommGrpCat.{u}) := HasExt.standard _
  if p < 0 then AddCommGrpCat.of (ULift.{u + 1} PUnit.{1}) else AddCommGrpCat.of (F.H p.toNat)

/-- The stable page gives the successive quotients of a finite filtration
in each total degree. -/
def Abuts (E : E₂CohomologicalSpectralSequence AddCommGrpCat.{v})
    (H : ℤ → AddCommGrpCat.{v}) : Prop :=
  ∃ F : (n : ℤ) → ℤ → AddSubgroup (H n),
    (∀ n, Antitone (F n)) ∧
    (∀ n, ∃ a b : ℤ, F n a = ⊤ ∧ F n b = ⊥) ∧
    ∀ p q : ℤ, ∃ (r₀ : ℤ) (h₀ : 2 ≤ r₀),
      (∀ (r : ℤ) (hr : r₀ ≤ r),
        (E.page r (h₀.trans hr)).d (p - r, q + r - 1) (p, q) = 0 ∧
        (E.page r (h₀.trans hr)).d (p, q) (p + r, q + 1 - r) = 0) ∧
      Nonempty ((E.page r₀ h₀).X (p, q) ≅
        AddCommGrpCat.of ((F (p + q) p) ⧸ ((F (p + q) (p + 1)).comap (F (p + q) p).subtype)))

theorem main :
    ∀ {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)
      (R : Sheaf J RingCat.{u}),
    letI : HasDerivedCategory.{u + 1} (SheafOfModules.{u} R) := HasDerivedCategory.standard _
    ∀ (K L : DerivedCategory (SheafOfModules.{u} R)),
      (∃ a : ℤ, K.IsLE a) → (∃ b : ℤ, L.IsGE b) →
      ∃ (A I : CochainComplex (SheafOfModules.{u} R) ℤ),
        (∃ a : ℤ, A.IsStrictlyLE a) ∧ (∃ b : ℤ, I.IsStrictlyGE b) ∧
        (∀ i, Injective (I.X i)) ∧
        Nonempty (DerivedCategory.Q.obj A ≅ K) ∧ Nonempty (DerivedCategory.Q.obj I ≅ L) ∧
        ∃ E : E₂CohomologicalSpectralSequence AddCommGrpCat.{u + 1},
          (∀ p q : ℤ, Nonempty ((E.page 2).X (p, q) ≅ sheafCohomology (sheafExt A I q) p)) ∧
          Abuts E (fun n => AddCommGrpCat.of (K ⟶ L⟦n⟧)) := by
  sorry

end OMA.S_mo_492133
