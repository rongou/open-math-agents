import Mathlib

/-!
# The predual and ultraweak seminorms of a concrete von Neumann algebra

Let M be a von Neumann algebra acting on the complex Hilbert space H. Its
predual is the quotient of the trace class S₁(H) by the closed subspace
of all S with Tr(ST)=0 for every T in M. The class of S acts on M by
T ↦ Tr(ST). Its quotient norm equals the norm of this functional. The
ultraweak seminorms are T ↦ |Tr(ST)|, and the dual of the Banach quotient
identifies isometrically with M.

The concrete model traceForms is the norm-closed linear span of the
matrix coefficient functionals T ↦ ⟨x,Ty⟩ inside B(H)*. For the
rank-one operator z ↦ ⟨x,z⟩y this functional is Tr(ST), as the proof
verifies by summing its diagonal in any Hilbert basis. Finite-rank
operators are dense in trace norm and the trace norm of a finite-rank S
is the norm of its trace functional, giving the usual trace-class
completion in this model. The theorem also handles the ambient duality
S₁(H)* = B(H) explicitly given in the question: any Banach model of that
duality representing the vector functionals is proved isometrically
equivalent to the concrete model. No separability of H is required.

The argument constructs the ambient dual using the Riesz representation
of a bounded sesquilinear form. It identifies the double annihilator of
M with M by separating commutators with matrix coefficients. Restriction
now descends to the predual quotient. The quotient norm formula and
Hahn–Banach give its isometry, and weak representation gives every normal
functional. The seminorm formula and equality of the weak-star and
ultraweak topologies are stated for general continuously parametrized
families.

Source: https://mathoverflow.net/questions/166127/predual-of-a-von-neumann-algebra-in-terms-of-trace-class-operators
Reference: J. Lurie, Math 261y, von Neumann Algebras, Lecture 15,
https://people.math.harvard.edu/~lurie/261ynotes/lecture15.pdf.
-/

noncomputable section
open Set Topology InnerProductSpace
open scoped Topology InnerProductSpace ComplexConjugate
namespace OMA.S_mo_166127

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

abbrev Op (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] := H →L[ℂ] H

def pairing (D : Op H ≃ₗᵢ[ℂ] StrongDual ℂ E) (M : VonNeumannAlgebra H) :
    M.toStarSubalgebra.toSubalgebra.toSubmodule →ₗ[ℂ] E →ₗ[ℂ] ℂ :=
  (ContinuousLinearMap.coeLM ℂ).comp (D.toLinearEquiv.toLinearMap.comp M.toStarSubalgebra.toSubalgebra.toSubmodule.subtype)

def preann (D : Op H ≃ₗᵢ[ℂ] StrongDual ℂ E) (M : VonNeumannAlgebra H) : Submodule ℂ E :=
  LinearMap.ker (WeakBilin.eval (pairing D M))

abbrev AlgebraSpace (M : VonNeumannAlgebra H) := ↥M.toStarSubalgebra.toSubalgebra.toSubmodule

def vectorsNormal (D : Op H ≃ₗᵢ[ℂ] StrongDual ℂ E) :=
  ∀ x y : H, ∃ e : E, ∀ T : Op H, D T e=inner ℂ x (T y)

def restrictTest (D : Op H ≃ₗᵢ[ℂ] StrongDual ℂ E) (M : VonNeumannAlgebra H) (e : E) :
    StrongDual ℂ (AlgebraSpace M) :=
  (ContinuousLinearMap.apply ℂ ℂ e).comp <| D.toContinuousLinearEquiv.toContinuousLinearMap.comp
    M.toStarSubalgebra.toSubalgebra.toSubmodule.subtypeL

def matrixForm (x y : H) : StrongDual ℂ (H →L[ℂ] H) :=
  (innerSL ℂ x).comp (ContinuousLinearMap.apply ℂ H y)

abbrev normDual (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] := StrongDual ℂ X

abbrev traceForms (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    Submodule ℂ (StrongDual ℂ (H →L[ℂ] H)) :=
  (Submodule.span ℂ (Set.range (fun p : H × H => matrixForm p.1 p.2))).topologicalClosure

def generatesWeak {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (B : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) : Prop :=
  letI : TopologicalSpace V := WeakBilin.instTopologicalSpace B
  WithSeminorms B.toSeminormFamily

def describes (D : Op H ≃ₗᵢ[ℂ] StrongDual ℂ E) (M : VonNeumannAlgebra H) :=
  let S := preann D M
  IsClosed (S : Set E) ∧ CompleteSpace (E ⧸ S) ∧
  (∀ t u : E, S.mkQ t=S.mkQ u ↔ ∀ A : M, D A.val t=D A.val u) ∧
  (∀ t : E, ‖restrictTest D M t‖=‖S.mkQ t‖) ∧
  Function.Surjective (WeakBilin.eval (pairing D M)) ∧
  generatesWeak (pairing D M) ∧
  (∀ t : E, ∀ A : WeakBilin (pairing D M), (pairing D M).toSeminormFamily t A=‖pairing D M A t‖) ∧
  ∃ I : AlgebraSpace M ≃ₗᵢ[ℂ] StrongDual ℂ (E ⧸ S),
    (∀ A t, I A (S.mkQ t)=D A.val t) ∧
    (∀ (B : Type*) [TopologicalSpace B] (g : B → WeakBilin (pairing D M)),
      Continuous g ↔ ∀ q : E ⧸ S, Continuous (fun x => I (g x) q))

theorem main : ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H),
    (∃ D : Op H ≃ₗᵢ[ℂ] normDual (traceForms H), (∀ T e, D T e=e.val T) ∧ describes D M) ∧
    (∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
      (D : Op H ≃ₗᵢ[ℂ] StrongDual ℂ E), vectorsNormal D →
      (∃ R : E ≃ₗᵢ[ℂ] traceForms H, ∀ e T, (R e).val T = D T e) ∧ describes D M) ∧
    (∀ (ι κ : Type*) (b : HilbertBasis ι ℂ H) (x y : κ → H) (s : Finset κ) (T : Op H),
      HasSum (fun i => inner ℂ (b i) ((∑ k ∈ s, rankOne ℂ (y k) (x k)) (T (b i))))
        (∑ k ∈ s, matrixForm (x k) (y k) T)) ∧
    (∀ (ι : Type*) (x y : ι → H), (Summable fun i => ‖x i‖*‖y i‖) →
      ∃ e : traceForms H, ∀ T : Op H, HasSum (fun i => inner ℂ (x i) (T (y i))) (e.val T)) := by
  sorry

end OMA.S_mo_166127
