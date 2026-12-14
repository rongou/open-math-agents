import Mathlib

/-! # Strongly simple fusion categories: the known examples?
https://mathoverflow.net/questions/422308

An example beyond those in the question is any category with Fibonacci fusion
rules (including its Yang–Lee Galois conjugate). The basis here consists of
the simple objects, `mul` gives tensor multiplicities and `dim` gives
Frobenius–Perron dimensions. Since FP dimension is Morita invariant, proving
simplicity for *every* fusion datum of the same dimension is stronger than
restricting to members of the Morita class.
-/
namespace OMA.S_mo_422308
structure FusionData (I : Type) [Fintype I] where
  unit : I
  dual : I → I
  mul : I → I → I → ℕ
  dim : I → ℝ
  dim_unit : dim unit = 1
  dim_ge_one : ∀ i, 1 ≤ dim i
  dim_dual : ∀ i, dim (dual i) = dim i
  dim_mul : ∀ i j, ∑ k, (mul i j k : ℝ) * dim k = dim i * dim j
  reciprocity : ∀ i j k, mul i j k = mul k (dual j) i
  left_reciprocity : ∀ i j k, mul i j k = mul (dual i) k j

def Simple {I : Type} [Fintype I] [DecidableEq I] (F : FusionData I) : Prop :=
  ∀ S : Finset I, F.unit ∈ S → (∀ i ∈ S, F.dual i ∈ S) →
    (∀ i ∈ S, ∀ j ∈ S, ∀ k, 0 < F.mul i j k → k ∈ S) →
    S = {F.unit} ∨ S = Finset.univ

def FPDim {I : Type} [Fintype I] (F : FusionData I) : ℝ := ∑ i, F.dim i ^ 2

/-- Any fusion category of the same FP dimension as a Fibonacci category
(`X ⊗ X = 1 ⊕ X`) is simple; in particular every Morita partner is simple. -/
theorem main : ∀ (C : FusionData Bool), C.unit = false →
    C.mul true true false = 1 → C.mul true true true = 1 →
    ∀ (I : Type) [Fintype I] [DecidableEq I] (F : FusionData I),
    FPDim F = FPDim C → Simple F := by sorry
end OMA.S_mo_422308
