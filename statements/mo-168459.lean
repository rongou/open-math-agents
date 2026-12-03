import Mathlib

/-!
# Generators of the symplectic subgroup Γ^g(1,2)

Source: https://mathoverflow.net/questions/168459
Credit: @bufoproover

Write 𝔸^{m×n} for the m-by-n matrices with entries in 𝔸, Mᵀ for the transpose
of M, M⁻¹ for its inverse when invertible, and I_r for the r-by-r identity.
The symplectic modular group Γ^g = Sp_{2g}(ℤ) consists of the integer
2g-by-2g matrices M satisfying Mᵀ J M = J, where J has block rows
(0, I_g) and (-I_g, 0). Its subgroup Γ^g(1,2) consists of those
M with block rows (A, B) and (C, D) for which Aᵀ C and Bᵀ D have even diagonals.

The matrices listed as generators in the appendix to Chapter 2, Section 5 of
Mumford's Tata Lectures on Theta I are J, the block diagonal matrices with
blocks A and (A⁻¹)ᵀ for every A in GL(g,ℤ), and the matrices with block rows
(I_g, B) and (0, I_g) for every symmetric integer B with even diagonal.

For g = 2, the source asks for an expression in these matrices for the element
E of Γ²(1,2) with rows (1, 0, 0, 0), (0, 0, 0, 1), (0, 0, 1, 0),
and (0, -1, 0, 0). Rows and columns are indexed from zero, with the first two
indices in the first block. An expression is a finite ordered product of
listed generators and their inverses, with the empty product equal to the
identity. Existence of such an expression is stated using subgroup closure
in GL(4,ℤ).
-/

namespace OMA.S_mo_168459

open scoped Matrix

def blocks (A B C D : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.reindex (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4) finSumFinEquiv
    (Matrix.fromBlocks A B C D)

def generators : Set (Matrix.GeneralLinearGroup (Fin 4) ℤ) :=
  {M |
    M.val = blocks 0 1 (-1) 0 ∨
      (∃ A : Matrix.GeneralLinearGroup (Fin 2) ℤ,
        M.val = blocks A.val 0 0 (Matrix.transpose (A⁻¹).val)) ∨
      (∃ B : Matrix (Fin 2) (Fin 2) ℤ,
        B.IsSymm ∧ (∀ i : Fin 2, Even (B i i)) ∧ M.val = blocks 1 B 0 1)}

def E : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 0, 0, 0;
     0, 0, 0, 1;
     0, 0, 1, 0;
     0, -1, 0, 0]

def Claim : Prop :=
    ∃ M : Matrix.GeneralLinearGroup (Fin 4) ℤ,
      M ∈ Subgroup.closure generators ∧ M.val = E


theorem main : Claim := by
  sorry

end OMA.S_mo_168459
