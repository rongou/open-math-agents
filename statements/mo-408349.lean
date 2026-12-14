import Mathlib

/-!
# Nonunique direct-sum decompositions over a product of two fields

Source: Ran Gutin, https://mathoverflow.net/questions/408349.
The question asks about general rings. For the direct sum of ordinary
square matrices, and of Hermitian matrices with unitary conjugacy, does
the class monoid always admit a free commutative description? Here the
ring is the product of two copies of the real numbers, with componentwise
multiplication and the identity involution. Lean also checks that the
ring is Artinian.

In the two-by-two matrix with diagonal (0,0),(1,1), retain the first real
coordinate and interchange the basis vectors in the second real
coordinate. This orthogonal involution gives diagonal (0,1),(1,0). All
four scalar classes are different. A size-one block has no decomposition
into two positive-size blocks. Thus this relation is impossible in a free
commutative monoid, where each indecomposable has a singleton label.

FreeLabels spells out the proposed monoid isomorphism on representatives:
every multiset occurs, equality of labels is precisely the indicated
matrix equivalence, the size-zero matrix has empty label, and adjoining
blocks adds their multisets. This uses square matrices on free modules
throughout, as in the question.

Literature: R. Gutin, Towards a Singular Value Decomposition and spectral
theory for all rings, https://arxiv.org/abs/2112.10247, formulates these
monoids in Section 2. The ordinary-similarity example contradicts the
literal all-Artinian-rings assertion of Section 4, Theorem 1, for those
free-module block sizes. U. First gave a different general-ring example
using a Dedekind domain in https://mathoverflow.net/a/409211.
Gutin's later paper, Unitary canonical forms over Clifford algebras
(https://doi.org/10.1080/03081087.2023.2252979), Example 3.1, already
identifies the Hermitian monoid of this product with the identity
involution as only subfree. The explicit relation below formalizes
its nonfreeness and also handles ordinary similarity.
-/

noncomputable section
open Matrix
open scoped Matrix
namespace OMA.S_mo_408349

abbrev R := ℝ × ℝ

structure Object (hermitian : Bool) where
  size : ℕ
  mat : Matrix (Fin size) (Fin size) R
  selfAdj : hermitian = true → mat.IsHermitian

def equivalent {h : Bool} (A B : Object h) : Prop :=
  A.size = B.size ∧
  ∃ (P : Matrix (Fin A.size) (Fin B.size) R) (Q : Matrix (Fin B.size) (Fin A.size) R),
    P * Q = 1 ∧ Q * P = 1 ∧ (h = true → Q = Pᴴ) ∧ P * B.mat * Q = A.mat

def empty (h : Bool) : Object h := ⟨0, 0, fun _ => Matrix.isHermitian_zero⟩

def scalar (h : Bool) (r : R) : Object h :=
  ⟨1, fun _ _ => r, fun _ => by rfl⟩

def block {h : Bool} (A B : Object h) : Object h :=
  ⟨A.size + B.size, (Matrix.fromBlocks A.mat 0 0 B.mat).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm, fun ht => by
      apply Matrix.IsHermitian.submatrix
      exact Matrix.IsHermitian.fromBlocks (A.selfAdj ht) (by simp) (B.selfAdj ht)⟩

def FreeLabels (h : Bool) (I : Type*) : Prop :=
  ∃ f : Object h → Multiset I, Function.Surjective f ∧
    (∀ A B, f A = f B ↔ equivalent A B) ∧ f (empty h) = 0 ∧
    ∀ A B, f (block A B) = f A + f B

theorem main : IsArtinianRing R ∧ (∀ h : Bool, equivalent (block (scalar h (0,0)) (scalar h (1,1)))
    (block (scalar h (0,1)) (scalar h (1,0)))) ∧
    (∀ (I : Type*), ¬ FreeLabels false I) ∧ (∀ (I : Type*), ¬ FreeLabels true I) := by
  sorry

end OMA.S_mo_408349
