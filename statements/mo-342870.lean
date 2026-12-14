import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Cartan matrices of Schurian algebras

Source: https://mathoverflow.net/questions/342870
Credit: @titxue

For a finite-dimensional bound quiver algebra, the complete set of vertex
idempotents maps to the coordinate idempotents in the split basic semisimple
quotient. Conversely this description gives split basic algebras, equivalently
finite-dimensional bound quiver algebras over the chosen field. The Cartan
entries are dimensions of the corner spaces, counting independent surviving
paths. Rows are targets and columns are sources. Transposing does not affect
either question, since one can pass to the opposite algebra.

The two proposals are the determinant-one assertion and the proposed
realizability criterion. In the latter we retain finite global dimension from
the opening sentence of Question 2. The source does not fix a field for the
realization. Omitting finite global dimension gives a weaker question.
-/

namespace OMA.S_mo_342870

def vertices {K A : Type} [Field K] [Ring A] [Algebra K A]
    {n : ℕ} (e : Fin n → A) : Prop :=
  CompleteOrthogonalIdempotents e ∧
  ∃ q : A →ₐ[K] (Fin n → K), Function.Surjective q ∧
    (∀ x, q x = 0 → IsNilpotent x) ∧
    ∀ i j, q (e i) j = if i = j then 1 else 0

noncomputable def cartan (K : Type) {A : Type} [Field K] [Ring A] [Algebra K A]
    {n : ℕ} (e : Fin n → A) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => (Module.finrank K (LinearMap.range (LinearMap.mulLeftRight K (e i, e j))) : ℤ)

def zeroOne {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ i j, C i j = 0 ∨ C i j = 1

def finiteGlobalDimension (A : Type) [Ring A] : Prop :=
  ∃ d : ℕ, ∀ X : ModuleCat.{0} A, CategoryTheory.HasProjectiveDimensionLE X d

def realized {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∃ (K A : Type) (_ : Field K) (_ : Ring A) (_ : Algebra K A) (_ : Module.Finite K A)
    (e : Fin n → A), vertices (K := K) e ∧ cartan K e = C ∧ finiteGlobalDimension A

theorem main :
    (∀ (K A : Type) [Field K] [Ring A] [Algebra K A] [Module.Finite K A]
      (n : ℕ) (e : Fin n → A), vertices (K := K) e → zeroOne (cartan K e) →
        finiteGlobalDimension A → (cartan K e).det = 1) ∧
    (∀ (n : ℕ) (C : Matrix (Fin n) (Fin n) ℤ), zeroOne C → (∀ i, C i i = 1) →
      C.det = 1 → realized C) := by
  sorry

end OMA.S_mo_342870
