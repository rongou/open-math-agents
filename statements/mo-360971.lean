import Mathlib

namespace OMA.S_mo_360971

open AlgebraicGeometry CategoryTheory

universe u

/-- Projective n-space over an affine base, with the total-degree grading. -/
noncomputable def projectiveSpace (R : CommRingCat.{u}) (n : ℕ) : Scheme.{u} :=
  letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) :=
    MvPolynomial.gradedAlgebra
  Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)

/-- The absolute convention for quasi-projectivity, with an unspecified affine base. -/
def IsQuasiProjective (X : Scheme.{u}) : Prop :=
  ∃ (R : CommRingCat.{u}) (n : ℕ) (i : X ⟶ projectiveSpace R n), IsImmersion i

/-- An augmented resolution in homological degrees zero and above. -/
structure LocallyFreeResolution {X : Scheme.{u}} (F : X.Modules) where
  L : ℕ → X.Modules
  locallyFree (n : ℕ) : SheafOfModules.IsLocallyFree (R := X.ringCatSheaf) (L n)
  d (n : ℕ) : L (n + 1) ⟶ L n
  augment : L 0 ⟶ F
  epi_augment : Epi augment
  d_augment : d 0 ≫ augment = 0
  exact_zero : (ShortComplex.mk (d 0) augment d_augment).Exact
  d_squared (n : ℕ) : d (n + 1) ≫ d n = 0
  exact_succ (n : ℕ) : (ShortComplex.mk (d (n + 1)) (d n) (d_squared n)).Exact

/--
Jiaxi Mo, https://mathoverflow.net/questions/360971

Every quasi-coherent module on a quasi-projective noetherian scheme admits a
locally free resolution. The question names no base, so quasi-projective is
taken in the absolute sense of admitting an immersion into finite-dimensional
projective space over an affine base. The reference to infinite rank allows
local direct sums of arbitrarily many copies of the structure sheaf. The
reference to bounded above resolutions is expressed by putting the locally
free terms in homological degrees zero and above, with an epimorphic
augmentation. Exactness is in the category of sheaves of modules, where
kernels and cokernels of maps between quasi-coherent modules give the
same exactness condition as in quasi-coherent modules.

As an affine check, for the parity augmentation from ℤ/4 onto ℤ/2 and
multiplication by two in each positive degree, enumeration gave image and
kernel {0, 2} for the differential, kernel {0, 2} for the augmentation, and
image {0, 1} for the augmentation.

Not stated here: The follow-up questions about cohomological computations and
infinite direct sums concern the use and construction of these resolutions.
-/
theorem main :
    ∀ (X : Scheme.{u}) [IsNoetherian X], IsQuasiProjective X →
      ∀ (F : X.Modules), SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) F →
        Nonempty (LocallyFreeResolution F) := by
  sorry

end OMA.S_mo_360971
