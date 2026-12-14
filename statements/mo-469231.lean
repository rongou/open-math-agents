import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Basis.Defs

namespace OMA.S_mo_469231

/-- A finite-dimensional associative Q-algebra A is a Frobenius algebra if there exists
a linear functional lam : A -> Q whose associated associative bilinear form (u, v) |-> lam (u * v)
is non-degenerate (induces a Q-linear isomorphism A ~= Hom_Q(A, Q)). -/
def IsFrobeniusAlg (A : Type*) [Ring A] [Algebra ℚ A] : Prop :=
  ∃ (lam : A →ₗ[ℚ] ℚ) (Phi : A ≃ₗ[ℚ] (A →ₗ[ℚ] ℚ)),
    ∀ u v : A, Phi u v = lam (u * v)

/-- Defining relations of the algebra Q<x, y> / (x^2, y^2, (x + y)^m) attached to the
dihedral presentation D_{2m} = <a, b | a^2 = 1, b^2 = 1, (ab)^m = 1> (Dynkin type D_{m+2}). -/
inductive DihedralRel (m : ℕ) : FreeAlgebra ℚ (Fin 2) → FreeAlgebra ℚ (Fin 2) → Prop
  | x_sq : DihedralRel m (FreeAlgebra.ι ℚ 0 ^ 2) 0
  | y_sq : DihedralRel m (FreeAlgebra.ι ℚ 1 ^ 2) 0
  | sum_pow : DihedralRel m ((FreeAlgebra.ι ℚ 0 + FreeAlgebra.ι ℚ 1) ^ m) 0

/-- The noncommutative quotient algebra Q<x, y> / (x^2, y^2, (x + y)^m) for D_{2m}. -/
abbrev DihedralAlg (m : ℕ) : Type := RingQuot (DihedralRel m)

/-- The commutative quotient algebra Q[x_0, ..., x_{k-1}] / (x_i^{n_i}) attached to the
standard presentation of the finite abelian group prod_i Z / n_i Z. -/
abbrev AbelianAlg {k : ℕ} (n : Fin k → ℕ) : Type :=
  MvPolynomial (Fin k) ℚ ⧸
    Ideal.span (Set.range fun i : Fin k => (MvPolynomial.X i : MvPolynomial (Fin k) ℚ) ^ (n i))

/-- Defining relations of Q<x, y> / (x^2, y^2, (x + y)^2, xy - yx) obtained by applying the
presentation rule to the redundant presentation <a, b | a^2 = b^2 = (ab)^2 = 1, ab = ba> of V_4. -/
inductive RedundantV4Rel : FreeAlgebra ℚ (Fin 2) → FreeAlgebra ℚ (Fin 2) → Prop
  | x_sq : RedundantV4Rel (FreeAlgebra.ι ℚ 0 ^ 2) 0
  | y_sq : RedundantV4Rel (FreeAlgebra.ι ℚ 1 ^ 2) 0
  | sum_sq : RedundantV4Rel ((FreeAlgebra.ι ℚ 0 + FreeAlgebra.ι ℚ 1) ^ 2) 0
  | comm : RedundantV4Rel
      (FreeAlgebra.ι ℚ 0 * FreeAlgebra.ι ℚ 1)
      (FreeAlgebra.ι ℚ 1 * FreeAlgebra.ι ℚ 0)

/-- The quotient algebra Q<x, y> / (x^2, y^2, (x + y)^2, xy - yx) attached to the
redundant presentation of V_4. -/
abbrev RedundantV4Alg : Type := RingQuot RedundantV4Rel

/-- Admissible Frobenius presentations of finite groups (MO-469231):
1. For every m >= 1, the dihedral presentation D_{2m} = <a, b | a^2, b^2, (ab)^m> produces
   a Frobenius algebra Q<x, y> / (x^2, y^2, (x + y)^m) of Q-dimension 2m = |D_{2m}|.
2. For every finite abelian group prod_{i < k} Z / n_i Z (n_i >= 1), the standard presentation
   produces a Frobenius algebra Q[x_0, ..., x_{k-1}] / (x_i^{n_i}) of Q-dimension prod_i n_i.
3. Presentation sensitivity & failure without a unique longest element: adding the redundant
   relation ab = ba to V_4 = <a, b | a^2, b^2, (ab)^2> collapses the algebra to dimension 3 != 4
   with a 2-dimensional socle, which is NOT a Frobenius algebra (every associative bilinear form
   lam (u * v) is degenerate). -/
theorem main :
    (∀ m : ℕ, 1 ≤ m →
      Nonempty (Module.Basis (Fin (2 * m)) ℚ (DihedralAlg m)) ∧
      IsFrobeniusAlg (DihedralAlg m)) ∧
    (∀ (k : ℕ) (n : Fin k → ℕ), (∀ i, 1 ≤ n i) →
      Nonempty (Module.Basis (∀ i : Fin k, Fin (n i)) ℚ (AbelianAlg n)) ∧
      IsFrobeniusAlg (AbelianAlg n)) ∧
    (Nonempty (Module.Basis (Fin 3) ℚ RedundantV4Alg) ∧
      ¬ IsFrobeniusAlg RedundantV4Alg ∧
      ∀ lam : RedundantV4Alg →ₗ[ℚ] ℚ, ∃ v : RedundantV4Alg, v ≠ 0 ∧ ∀ u : RedundantV4Alg, lam (u * v) = 0) := by
  sorry

end OMA.S_mo_469231
