import Mathlib

/-!
# Integrals of products of characters of GL(N, C)

Source: https://mathoverflow.net/questions/339497

The method uses the fixed vectors and fixed linear functionals of a rectangular
matrix representation. A matrix coefficient integral is obtained from a matrix
unit. The product of characters uses the Kronecker product of the two
representations, with distinct factors at the squared arguments.

The first coefficient formula covers the order of the representation factors
in the displayed four-entry integral. The second covers the order that occurs
in the product of characters. In both cases the prescription is linear
algebra on finite-dimensional complex vector spaces, using the action and
its dual on a spanning set of action matrices.
-/

namespace OMA.S_mo_339497

open MeasureTheory
open scoped Matrix.Norms.Elementwise Kronecker

abbrev U (N : ℕ) := ↥(Matrix.unitaryGroup (Fin N) ℂ)
abbrev GeneralLinear (N : ℕ) := (Matrix (Fin N) (Fin N) ℂ)ˣ

noncomputable instance unitaryMeasurable (N : ℕ) : MeasurableSpace (U N) := borel _

/-- The natural inclusion of the unitary group into the general linear group. -/
noncomputable def incl (N : ℕ) : U N →* GeneralLinear N := Unitary.toUnits

variable {G M I J : Type*} [Group G] [Monoid M]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- The matrix of the tensor product in the product basis. -/
def tensor (R : M →* Matrix I I ℂ) (S : M →* Matrix J J ℂ) :
    M →* Matrix (I × J) (I × J) ℂ where
  toFun x := R x ⊗ₖ S x
  map_one' := by simp
  map_mul' x y := by simp only [map_mul, Matrix.mul_kronecker_mul]

/-- The rectangular matrix action associated with two representations. -/
def orbit (P : G →* Matrix I I ℂ) (Q : G →* Matrix J J ℂ) (g : G)
    (X : Matrix I J ℂ) : Matrix I J ℂ :=
  P g * X * Q g⁻¹

/-- The rectangular action, viewed as a linear operator. -/
def orbitLinear (P : G →* Matrix I I ℂ) (Q : G →* Matrix J J ℂ) (g : G) :
    Matrix I J ℂ →ₗ[ℂ] Matrix I J ℂ where
  toFun := orbit P Q g
  map_add' X Y := by simp only [orbit, Matrix.mul_add, Matrix.add_mul]
  map_smul' a X := by simp only [orbit, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

/-- The algebraic prescription for the averaged matrix. First find the
fixed matrices and the invariant linear functionals. On the former space,
solve for the matrix with the same values as the input under the latter. -/
def Solves (P : G →* Matrix I I ℂ) (Q : G →* Matrix J J ℂ)
    (X Y : Matrix I J ℂ) : Prop :=
  (∀ g, orbit P Q g Y = Y) ∧
    ∀ L : Matrix I J ℂ →ₗ[ℂ] ℂ, (∀ g Z, L (orbit P Q g Z) = L Z) → L Y = L X

/-- A finite set of group action differences suffices for both linear systems.
The equations on linear functionals can be imposed on any basis of the
rectangular matrices. -/
def FiniteTests (P : G →* Matrix I I ℂ) (Q : G →* Matrix J J ℂ) : Prop :=
  ∃ t : Finset (Matrix I J ℂ →ₗ[ℂ] Matrix I J ℂ),
    ↑t ⊆ Set.range (fun g => orbitLinear P Q g - LinearMap.id) ∧
    ∀ X Y, Solves P Q X Y ↔
      (∀ D ∈ t, D Y = 0) ∧
      ∀ L : Matrix I J ℂ →ₗ[ℂ] ℂ, (∀ D ∈ t, ∀ Z, L (D Z) = 0) → L Y = L X

/-- Matrix units extract individual products of entries from the mixed action. -/
def KernelFormula [MeasurableSpace G] (μ : Measure G)
    (P : G →* Matrix I I ℂ) (Q : G →* Matrix J J ℂ) : Prop :=
  FiniteTests P Q ∧ (∀ X, ∃! Y, Solves P Q X Y) ∧
    ∀ i j k l Y, Solves P Q (Matrix.single j k 1) Y →
      (∫ g, P g i j * Q g⁻¹ k l ∂μ) = Y i l

/-- The two coefficient kernels and the contracted formula for the product
of characters, for any pair of representations continuous on the unitary group. -/
def Answer [MeasurableSpace G] (μ : Measure G) (e : G →* M)
    (R : M →* Matrix I I ℂ) (S : M →* Matrix J J ℂ) : Prop :=
  let P := (tensor R R).comp e
  let Q := (tensor S S).comp e
  let T := (tensor R S).comp e
  KernelFormula μ P Q ∧ KernelFormula μ T T ∧
    (∀ (i j : I) (k l : J) (m n : I) (r s : J) Y,
      Solves P Q (Matrix.single (j, n) (k, r) 1) Y →
      (∫ g, R (e g) i j * S (e g⁻¹) k l * R (e g) m n * S (e g⁻¹) r s ∂μ) =
        Y (i, m) (l, s)) ∧
    ∀ A B Y, Solves T T (R B ⊗ₖ S (B ^ 2)) Y →
      (∫ g, (R (A * e g * B * e g⁻¹)).trace *
        (S (A ^ 2 * e g * B ^ 2 * e g⁻¹)).trace ∂μ) =
          ((R A ⊗ₖ S (A ^ 2)) * Y).trace

/-- The measure on the unitary group is normalized Haar measure.
The formula applies to arbitrary finite-dimensional continuous
representations on restriction to this group, including polynomial
representations evaluated at singular matrices. -/
theorem main : ∀ (N d e : ℕ) (μ : Measure (U N))
    [IsProbabilityMeasure μ] [μ.IsHaarMeasure],
    (∀ (R : GeneralLinear N →* Matrix (Fin d) (Fin d) ℂ)
       (S : GeneralLinear N →* Matrix (Fin e) (Fin e) ℂ),
       Continuous (R.comp (incl N)) → Continuous (S.comp (incl N)) →
       Answer μ (incl N) R S) ∧
    (∀ (R : Matrix (Fin N) (Fin N) ℂ →* Matrix (Fin d) (Fin d) ℂ)
       (S : Matrix (Fin N) (Fin N) ℂ →* Matrix (Fin e) (Fin e) ℂ),
       Continuous (R.comp ((Units.coeHom _).comp (incl N))) →
       Continuous (S.comp ((Units.coeHom _).comp (incl N))) →
       Answer μ ((Units.coeHom _).comp (incl N)) R S) ∧
    (∀ g : U N, ((incl N g⁻¹ : GeneralLinear N) : Matrix (Fin N) (Fin N) ℂ) =
      (g : Matrix (Fin N) (Fin N) ℂ).conjTranspose) := by sorry

end OMA.S_mo_339497
