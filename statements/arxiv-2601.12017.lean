import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Lie.Semisimple.Defs
import Mathlib.Algebra.Lie.TraceForm
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Factorial.Basic

/-!
# First-order rigidity of proper simple affine quotients

Linshaw and Qi, *Deformation rigidity of some simple affine VOAs*,
conjecture in the introduction, with the conventions of Sections 2.1–2.3.
Source: https://arxiv.org/abs/2601.12017

The universal affine vertex algebra is characterized by its current universal
property, with its simple graded quotient as in Section 3.1 of Arakawa and
Moreau's *Arc spaces and vertex algebras*.
The scalar multiplying the Killing form ranges over all real numbers.
The basic form used to label the levels in the paper differs from the Killing
form by the fixed nonzero real factor determined by the dual Coxeter number, so
this reparametrizes all the real levels in Section 2.3.

The deformation uses the full Jacobi identity in mode form on the dual numbers.
The translation operator and grading are kept fixed as in Section 2.1.
-/

namespace OMA.S_arxiv_2601_12017

open scoped BigOperators

universe u

noncomputable section

/-- The coefficient of index `i` in the binomial expansion with integer exponent `a`. -/
def binomial (a : ℤ) (i : ℕ) : ℂ :=
  (∏ j ∈ Finset.range i, ((a - (j : ℤ) : ℤ) : ℂ)) / (i.factorial : ℂ)

/-- The mode form of the Jacobi identity. Truncation makes the sums eventually constant. -/
def Borcherds {V : Type u} [AddCommGroup V] [Module ℂ V]
    (mode : ℤ → V → V → V) : Prop :=
  ∀ (m n k : ℤ) (a b c : V), ∃ N : ℕ, ∀ M ≥ N,
    (∑ i ∈ Finset.range M,
      binomial m i • mode (m + k - i) (mode (n + i) a b) c) =
      ∑ i ∈ Finset.range M,
        ((-1 : ℂ) ^ i * binomial n i) •
          (mode (m + n - i) a (mode (k + i) b c) -
            (-1 : ℂ) ^ n • mode (n + k - i) b (mode (m + i) a c))

abbrev Modes (V : Type u) [AddCommGroup V] [Module ℂ V] :=
  ℤ → V →ₗ[ℂ] V →ₗ[ℂ] V

def RespectsGrading {V : Type u} [AddCommGroup V] [Module ℂ V]
    (grade : ℤ → Submodule ℂ V) (mode : Modes V) : Prop :=
  ∀ (p q n : ℤ) (a b : V), a ∈ grade p → b ∈ grade q →
    mode n a b ∈ grade (p + q - n - 1)

def Truncated {V : Type u} [AddCommGroup V] [Module ℂ V]
    (mode : Modes V) : Prop :=
  ∀ a b : V, ∃ N : ℤ, ∀ n ≥ N, mode n a b = 0

def TranslationRule {V : Type u} [AddCommGroup V] [Module ℂ V]
    (D : V →ₗ[ℂ] V) (mode : Modes V) : Prop :=
  ∀ (n : ℤ) (a b : V),
    D (mode n a b) - mode n a (D b) = (-(n : ℂ)) • mode (n - 1) a b ∧
    mode n (D a) b = (-(n : ℂ)) • mode (n - 1) a b

/-- A grading-restricted vertex algebra in the sense used in Section 2.1. -/
structure VertexAlgebra (V : Type u) [AddCommGroup V] [Module ℂ V] where
  grade : ℤ → Submodule ℂ V
  direct_sum : DirectSum.IsInternal grade
  finite_grade : ∀ n, FiniteDimensional ℂ (grade n)
  bounded_below : ∃ N : ℤ, ∀ n < N, grade n = ⊥
  vacuum : V
  vacuum_grade : vacuum ∈ grade 0
  mode : Modes V
  grading : RespectsGrading grade mode
  truncation : Truncated mode
  vacuum_mode : ∀ n (a : V), mode n vacuum a = if n = -1 then a else 0
  creation : ∀ a : V, mode (-1) a vacuum = a ∧ ∀ n ≥ 0, mode n a vacuum = 0
  translation : V →ₗ[ℂ] V
  translation_def : ∀ a : V, translation a = mode (-2) a vacuum
  translation_rule : TranslationRule translation mode
  jacobi : Borcherds (fun n a b => mode n a b)

variable {V W : Type u} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Graded vertex-algebra morphisms preserve the vacuum and all modes. -/
structure GradedHom (A : VertexAlgebra V) (B : VertexAlgebra W) where
  map : V →ₗ[ℂ] W
  grading : ∀ n (a : V), a ∈ A.grade n → map a ∈ B.grade n
  vacuum : map A.vacuum = B.vacuum
  modes : ∀ n (a b : V), map (A.mode n a b) = B.mode n (map a) (map b)

/-- Simplicity of the nonzero graded quotient. -/
def GradedSimple (A : VertexAlgebra V) : Prop :=
  A.vacuum ≠ 0 ∧ ∀ I : Submodule ℂ V,
    (⨆ n : ℤ, I ⊓ A.grade n) = I →
    (∀ (n : ℤ) (a b : V), b ∈ I → A.mode n a b ∈ I ∧ A.mode n b a ∈ I) →
    I = ⊥ ∨ I = ⊤

/-- Weight-one currents with the singular products of the affine current algebra. -/
structure Currents {𝔤 : Type u} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
    (level : ℝ) (A : VertexAlgebra V) where
  map : 𝔤 →ₗ[ℂ] V
  weight_one : ∀ x, map x ∈ A.grade 1
  zero_mode : ∀ x y, A.mode 0 (map x) (map y) = map ⁅x, y⁆
  first_mode : ∀ x y, A.mode 1 (map x) (map y) =
    ((level : ℂ) * LieModule.traceForm ℂ 𝔤 𝔤 x y) • A.vacuum
  higher_modes : ∀ (n : ℤ), 2 ≤ n → ∀ x y, A.mode n (map x) (map y) = 0

/-- The current universal property of the universal affine vertex algebra. -/
def Universal {𝔤 : Type u} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
    {level : ℝ} (A : VertexAlgebra V) (j : Currents (𝔤 := 𝔤) level A) : Prop :=
  ∀ (X : Type u) [AddCommGroup X] [Module ℂ X]
    (B : VertexAlgebra X) (j' : Currents (𝔤 := 𝔤) level B),
    ∃! f : GradedHom A B, ∀ x, f.map (j.map x) = j'.map x

/-- Multiplication of modes on `V ⊕ ε V` with `ε² = 0`. -/
def deformedMode (A : VertexAlgebra V) (infinitesimal : Modes V)
    (n : ℤ) (a b : V × V) : V × V :=
  (A.mode n a.1 b.1,
    A.mode n a.1 b.2 + A.mode n a.2 b.1 + infinitesimal n a.1 b.1)

def FirstOrderDeformation (A : VertexAlgebra V) (infinitesimal : Modes V) : Prop :=
  RespectsGrading A.grade infinitesimal ∧ Truncated infinitesimal ∧
    (∀ (n : ℤ) (a : V),
      infinitesimal n A.vacuum a = 0 ∧ infinitesimal n a A.vacuum = 0) ∧
    TranslationRule A.translation infinitesimal ∧
    Borcherds (deformedMode A infinitesimal)

/-- The coefficient equation for equivalence with the zero deformation, Section 2.2. -/
def TrivialDeformation (A : VertexAlgebra V) (infinitesimal : Modes V) : Prop :=
  ∃ f : V →ₗ[ℂ] V,
    (∀ (n : ℤ) (a : V), a ∈ A.grade n → f a ∈ A.grade n) ∧ f A.vacuum = 0 ∧
    ∀ (n : ℤ) (a b : V),
      infinitesimal n a b =
        A.mode n (f a) b - f (A.mode n a b) + A.mode n a (f b)

theorem main : ∀ {𝔤 V W : Type u}
    [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤] [LieAlgebra.IsSimple ℂ 𝔤]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (level : ℝ) (U : VertexAlgebra V) (L : VertexAlgebra W)
    (j : Currents (𝔤 := 𝔤) level U), Universal U j →
    ∀ π : GradedHom U L, Function.Surjective π.map → ¬Function.Injective π.map →
    GradedSimple L → ∀ infinitesimal : Modes W,
      FirstOrderDeformation L infinitesimal → TrivialDeformation L infinitesimal := by
  sorry

end

end OMA.S_arxiv_2601_12017
