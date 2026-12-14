import Mathlib

namespace OMA.S_mo_490367

open CategoryTheory Limits

universe u v w

/-- An object predicate presenting a weak Serre subcategory, with its full morphisms inherited
from the ambient category. Exactness of a five-term sequence means exactness at its three
interior objects. -/
def IsWeakSerre {A : Type u} [Category.{v} A] [Abelian A]
    (B : ObjectProperty A) : Prop :=
  (∃ M : A, B M) ∧
    ∀ ⦃M₀ M₁ M₂ M₃ M₄ : A⦄
      (f₀ : M₀ ⟶ M₁) (f₁ : M₁ ⟶ M₂) (f₂ : M₂ ⟶ M₃) (f₃ : M₃ ⟶ M₄)
      (h₀ : f₀ ≫ f₁ = 0) (h₁ : f₁ ≫ f₂ = 0) (h₂ : f₂ ≫ f₃ = 0),
      (ShortComplex.mk f₀ f₁ h₀).Exact →
      (ShortComplex.mk f₁ f₂ h₁).Exact →
      (ShortComplex.mk f₂ f₃ h₂).Exact →
      B M₀ → B M₁ → B M₃ → B M₄ → B M₂

/-- Membership of all cohomology objects in the given subcategory. -/
def HasCohomologyIn {A : Type u} [Category.{v} A] [Abelian A]
    [HasDerivedCategory.{w} A] (B : ObjectProperty A) (K : DerivedCategory A) : Prop :=
  ∀ i : ℤ, B ((DerivedCategory.homologyFunctor A i).obj K)

/--
Generating triangulated subcategory, asked by Doug Liu at
https://mathoverflow.net/questions/490367.

For any abelian category and weak Serre subcategory, every nonzero bounded-above
derived object with cohomology in the subcategory receives a nonzero map from a
bounded derived object with cohomology in the same subcategory.

The opening assumptions on A and B are represented by Abelian A and IsWeakSerre B.
The latter uses the nonempty full subcategory convention and closure under five-term
exact sequences from https://stacks.math.columbia.edu/tag/02MN.
The standard localization supplies D(A) for each abelian category.
The sentence defining the full subcategories D^*_B(A) uses integer cohomological bounds.
K.IsLE n means that cohomology is zero in every degree above n, and
X.IsGE m means that cohomology is zero in every degree below m. Morphisms
are those of D(A) because the subcategories are full.
The final sentence identifies a nonzero object by ¬ IsZero K and a nonzero
morphism by f ≠ 0.

Controls. Checked the bound conventions against Mathlib's cohomology
characterizations and compiled with the statement checker. Over the field of
two elements, checked the tensor complexes of one through three copies of
the two-term dual-number complex with differential multiplication by ε.
The computed cohomology dimensions matched the binomial coefficients, and the
projection removing the last factor induced surjections in cohomology. For one
factor, applying Hom from the periodic free resolution of the residue field
gave an induced map of rank zero in degrees −2 through 5.
-/
theorem main :
    ∀ (A : Type u) [Category.{v} A] [Abelian A],
      letI := HasDerivedCategory.standard A
      ∀ (B : ObjectProperty A), IsWeakSerre B →
        ∀ (K : DerivedCategory A), (∃ n : ℤ, K.IsLE n) →
          HasCohomologyIn B K → ¬ IsZero K →
          ∃ (X : DerivedCategory A) (m n : ℤ), X.IsGE m ∧ X.IsLE n ∧
            HasCohomologyIn B X ∧ ∃ f : X ⟶ K, f ≠ 0 := by
  sorry

end OMA.S_mo_490367
