import Mathlib

namespace OMA.S_mo_383416

universe u v

/-- AF in the sequential sense, with the unit included in every stage. -/
def IsAF (A : Type u) [CStarAlgebra A] : Prop :=
  ∃ F : ℕ → StarSubalgebra ℂ A,
    Monotone F ∧
    (∀ n, FiniteDimensional ℂ (F n)) ∧
    Dense (⋃ n, (F n : Set A))

abbrev MatrixProjection (A : Type u) [Ring A] [StarRing A] (n : ℕ) :=
  {p : Matrix (Fin n) (Fin n) A // p * p = p ∧ p.conjTranspose = p}

abbrev Projection (A : Type u) [Ring A] [StarRing A] :=
  Σ n : ℕ, MatrixProjection A n

section

variable {A : Type u} [CStarAlgebra A]

/-- A rectangular partial isometry identifies its initial and final projections. -/
def MurrayVonNeumannEquivalent (p q : Projection A) : Prop :=
  ∃ w : Matrix (Fin q.1) (Fin p.1) A,
    w.conjTranspose * w = p.2.val ∧ w * w.conjTranspose = q.2.val

/-- The matrix underlying the block sum of two projections. -/
def blockSumMatrix (p q : Projection A) :
    Matrix (Fin (p.1 + q.1)) (Fin (p.1 + q.1)) A :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks p.2.val 0 0 q.2.val)

/-- The relations for the Grothendieck group of stable projection classes. -/
def kZeroRelations (A : Type u) [CStarAlgebra A] :
    AddSubgroup (FreeAbelianGroup (Projection A)) :=
  AddSubgroup.closure
    {x | (∃ p q : Projection A, MurrayVonNeumannEquivalent p q ∧
      x = FreeAbelianGroup.of p - FreeAbelianGroup.of q) ∨
    (∃ p q r : Projection A, ∃ h : r.1 = p.1 + q.1,
      (h ▸ r.2.val) = blockSumMatrix p q ∧
      x = FreeAbelianGroup.of r - (FreeAbelianGroup.of p + FreeAbelianGroup.of q))}

abbrev KZero (A : Type u) [CStarAlgebra A] :=
  FreeAbelianGroup (Projection A) ⧸ kZeroRelations A

def projectionClass (p : Projection A) : KZero A :=
  QuotientAddGroup.mk (FreeAbelianGroup.of p)

def positiveCone (A : Type u) [CStarAlgebra A] : Set (KZero A) :=
  Set.range (projectionClass (A := A))

def unitClass (A : Type u) [CStarAlgebra A] : KZero A :=
  projectionClass ⟨1, ⟨1, by simp⟩⟩

variable {B : Type v} [CStarAlgebra B]

/-- The entrywise image of a projection under a star homomorphism. -/
noncomputable def mapProjection (h : A →⋆ₙₐ[ℂ] B) (p : Projection A) : Projection B := by
  refine ⟨p.1, ⟨p.2.val.map h, ?_, ?_⟩⟩
  · ext i j
    have hp := congrFun (congrFun p.2.property.1 i) j
    simpa [Matrix.mul_apply] using congrArg h hp
  · ext i j
    have hp := congrFun (congrFun p.2.property.2 i) j
    simpa [Matrix.conjTranspose_apply, map_star] using congrArg h hp

end

/--
Peg Leg Jonathan, MathOverflow 383416
https://mathoverflow.net/questions/383416

Given two unital AF C*-algebras, every positive group homomorphism between their
K₀ groups carrying the unit class to the unit class is induced by a
*-homomorphism between the algebras.

The question calls A and B unital AF algebras. Here they are complex unital
C*-algebras with a dense increasing sequence of unital finite-dimensional
*-subalgebras, as in the asker's comment about a sequence with unital connecting
*-homomorphisms. The question's K₀ is presented by matrix projections modulo
rectangular Murray–von Neumann equivalence and block-sum additivity. The
order homomorphism in the question is an additive homomorphism carrying the
positive cone (the classes of projections) into the positive cone. The class
of the identity in the one-by-one matrix algebra represents [1]. The equation
h_* = α is expressed on all matrix projection classes, which generate K₀.
The existential uses a complex *-homomorphism as in the question. The unit-class
condition forces its image of 1 to equal 1 in the AF target.

Finite-dimensional controls compared positive integer K₀ maps preserving
the dimension vector with the ranks of images of rank-one generators in
unital block representations. For M₂ → M₄ both gave multiplicity 2. For
ℂ ⊕ ℂ → M₃ both gave (0,3), (1,2), (2,1), (3,0). For M₂ ⊕ M₃ → M₅ both
gave (1,1). For M₂ → M₃ both sets were empty.

Gabe's comment identifies the existence claim with Exercise 7.7 of Rørdam,
Larsen and Laustsen.
https://mathoverflow.net/questions/383416#comment975547_383416

The same lifting property underlies the categorical form of Elliott's theorem
described by Eagle, Goldbring and McNicholl.
https://arxiv.org/abs/2602.06882
-/
theorem main :
    ∀ (A : Type u) (B : Type v) [CStarAlgebra A] [CStarAlgebra B],
    IsAF A → IsAF B → ∀ (α : KZero A →+ KZero B),
    (∀ x ∈ positiveCone A, α x ∈ positiveCone B) →
    α (unitClass A) = unitClass B →
    ∃ h : A →⋆ₙₐ[ℂ] B,
      ∀ p : Projection A, projectionClass (mapProjection h p) = α (projectionClass p) := by
  sorry

end OMA.S_mo_383416
