import Mathlib

/-!
# A functorial injective resolution for pro-étale cohomology
Source: https://mathoverflow.net/questions/332846

We take canonical to mean strictly functorial in the coefficient sheaf on each
fixed scheme, with comparison independent of choices up to chain homotopy.
No base change compatibility or finite geometric model is asserted.
Using continuous sections retains the topology of both coefficient groups.
The result for arbitrary schemes includes all three characteristic regimes.
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
open CochainComplex.HomComplex

namespace OMA.S_mo_332846

universe u v

noncomputable section

/-- A resolution with strict maps, unique up to homotopy even when comparing
with an arbitrary other resolution of the target. -/
def Canonical {C : Type u} [Category.{v} C] [Abelian C]
    (R : ∀ F : C, InjectiveResolution F) : Prop :=
  ∃ m : ∀ {F G : C}, (F ⟶ G) → ((R F).cocomplex ⟶ (R G).cocomplex),
    (∀ F, m (𝟙 F) = 𝟙 _) ∧
    (∀ {F G H : C} (f : F ⟶ G) (g : G ⟶ H), m (f ≫ g) = m f ≫ m g) ∧
    (∀ {F G : C} (f : F ⟶ G),
      (R F).ι ≫ m f = (CochainComplex.single₀ C).map f ≫ (R G).ι) ∧
    (∀ {F G : C} (f : F ⟶ G) (J : InjectiveResolution G),
      ∃ a : (R F).cocomplex ⟶ J.cocomplex,
        (R F).ι ≫ a = (CochainComplex.single₀ C).map f ≫ J.ι ∧
        ∀ b : (R F).cocomplex ⟶ J.cocomplex,
          (R F).ι ≫ b = (CochainComplex.single₀ C).map f ≫ J.ι → Nonempty (Homotopy a b))

abbrev Coeff (X : Scheme.{u}) := Sheaf (ProEt.topology X) Ab.{u + 1}

def integral (X : Scheme.{u}) (ℓ : ℕ) [Fact ℓ.Prime] : Coeff X :=
  (sheafCompose _ AddCommGrpCat.uliftFunctor.{u + 1}).obj (X.ellAdicSheaf ℓ)

def rational (X : Scheme.{u}) (ℓ : ℕ) [Fact ℓ.Prime] : Coeff X :=
  (sheafCompose _ AddCommGrpCat.uliftFunctor.{u + 1}).obj
    (((ProEt.forget X ⋙ Over.forget _).sheafPushforwardContinuous _ _ proetaleTopology).obj
      ⟨continuousMapPresheafAb (ℚ_[ℓ]), .of_le proetaleTopology_le_fpqcTopology <|
        isSheaf_fpqcTopology_continuousMapPresheafAb _⟩)

/-- Cohomology of the Hom complex from the constant integral sheaf. -/
abbrev classes (X : Scheme.{u}) {F : Coeff X} (I : InjectiveResolution F) (n : ℕ) :=
  CohomologyClass ((CochainComplex.singleFunctor (Coeff X) 0).obj
    ((constantSheaf (ProEt.topology X) Ab.{u + 1}).obj
      (AddCommGrpCat.of (ULift.{u + 1} ℤ)))) I.cochainComplex (n : ℤ)

theorem main :
    ∀ X : Scheme.{u}, ∃ R : ∀ F : Coeff X, InjectiveResolution F,
      Canonical R ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ),
        Nonempty (X.EllAdicCohomology ℓ n ≃+ classes X (R (integral X ℓ)) n) ∧
        Nonempty ((rational X ℓ).H n ≃+ classes X (R (rational X ℓ)) n) := by
  sorry

end

end OMA.S_mo_332846
