import Mathlib

/-!
# Quaternion basis operator on symmetric spinor tensors

Igor Frenkel and Matvei Libine, *Quaternionic Analysis, Representation Theory and Physics II*,
Lemma 5.
https://arxiv.org/abs/1907.01594

In the complex two-dimensional spinor bases, the sum of the four Kronecker squares
of the quaternion basis matrices annihilates symmetric tensors. This holds for both
the column spinors under left multiplication and the row spinors under right multiplication.
-/

namespace OMA.S_arxiv_1907_01594

open scoped Kronecker

def e0 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 1]
def e1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; -Complex.I, 0]
def e2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, -1; 1, 0]
def e3 : Matrix (Fin 2) (Fin 2) ℂ := !![-Complex.I, 0; 0, Complex.I]

def basisOperator : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (e0 ⊗ₖ e0) + (e1 ⊗ₖ e1) + (e2 ⊗ₖ e2) + (e3 ⊗ₖ e3)

theorem main : ∀ (t row : Fin 2 × Fin 2 → ℂ),
    t (0, 1) = t (1, 0) → row (0, 1) = row (1, 0) →
    basisOperator.mulVec t = 0 ∧ basisOperator.vecMul row = 0 := by
  sorry

end OMA.S_arxiv_1907_01594
