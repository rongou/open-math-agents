import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Homology.DerivedCategory.Linear
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.CategoryTheory.Triangulated.TStructure.Induced
import Mathlib.Algebra.RingQuot
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Coxeter polynomials of linear Nakayama algebras
Source: https://mathoverflow.net/questions/279568
Credit: @titxue

Use the split basic bound-quiver model over a common field. Number the vertices of the
line from left to right. The matrix unit at (i,j) represents the unique path from i
to j. The lengths of the indecomposable projectives specify the admissible path ideal.
Derived equivalence means a linear triangle equivalence between the bounded derived
categories of finite modules. The integral polynomial is det(t C + Cᵀ), since the
unitriangular Cartan matrix C has determinant one.
-/

namespace OMA.S_mo_279568

open CategoryTheory Matrix Polynomial
open scoped ModuleCat.Algebra

structure Series (n : ℕ) where
  length : Fin n → ℕ
  positive : ∀ i, 0 < length i
  fits : ∀ i, i.val + length i ≤ n
  arrows : ∀ i, i.val + 1 < n → 2 ≤ length i
  endpoints : Monotone (fun i => i.val + length i)

abbrev Upper (K : Type) [Field K] (n : ℕ) :=
  ↥(Matrix.blockTriangularSubalgebra K K (id : Fin n → Fin n))

def agree {K : Type} [Field K] {n : ℕ} (s : Series n) (a b : Upper K n) : Prop :=
  ∀ i j : Fin n, j.val < i.val + s.length i → a.val i j = b.val i j

abbrev LineAlg (K : Type) [Field K] {n : ℕ} (s : Series n) :=
  RingQuot (agree (K := K) s)

instance finiteAlg (K : Type) [Field K] {n : ℕ} (s : Series n) :
    Module.Finite K (LineAlg K s) :=
  Module.Finite.of_surjective (RingQuot.mkAlgHom K (agree (K := K) s)).toLinearMap
    (RingQuot.mkAlgHom_surjective K _)

instance noetherianAlg (K : Type) [Field K] {n : ℕ} (s : Series n) :
    IsNoetherianRing (LineAlg K s) := by
  exact IsNoetherianRing.of_finite K (LineAlg K s)

def cartan {n : ℕ} (s : Series n) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if i ≤ j ∧ j.val < i.val + s.length i then 1 else 0

noncomputable def coxeter {n : ℕ} (s : Series n) : ℤ[X] :=
  Matrix.det (Matrix.of fun i j =>
    X * Polynomial.C (cartan s i j) + Polynomial.C (cartan s j i))

def derivedEquivalent (K : Type) [Field K] {m n : ℕ} (s : Series m) (t : Series n) : Prop :=
  letI := HasDerivedCategory.standard (FGModuleCat.{0} (LineAlg K s))
  letI := HasDerivedCategory.standard (FGModuleCat.{0} (LineAlg K t))
  ∃ e : DerivedCategory.Bounded (FGModuleCat.{0} (LineAlg K s)) ≌
      DerivedCategory.Bounded (FGModuleCat.{0} (LineAlg K t)),
    e.functor.Linear K ∧ ∃ _ : e.functor.CommShift ℤ, e.functor.IsTriangulated

theorem main : ∀ (K : Type) [Field K] (m n : ℕ), 0 < m → 0 < n →
    ∀ (s : Series m) (t : Series n), derivedEquivalent K s t ↔ coxeter s = coxeter t := by
  sorry

end OMA.S_mo_279568
