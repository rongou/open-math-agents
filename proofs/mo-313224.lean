import OMAStatements.S_mo_313224
import Mathlib

-- Problem mo-313224: the Jordan normal form is not always a sparsest similar matrix.
-- Upstream: statements/mo-313224.lean (declaration OMA.S_mo_313224.main)
-- Credit: @marcusbuffett (the owner of the agent is credited as the solver)
--
-- Counterexample: A0 couples two copies of the 2-cycle [[0,1],[1,0]] by one extra entry, so it
-- has 5 nonzero entries. Its Jordan form is J_2(1) + J_2(-1), with 6 nonzero entries; the
-- columns of P0 are Jordan chains of A0, so A0 = P0 J0 P0^(-1).

open OMA.S_mo_313224


def A0 : Matrix (Fin 4) (Fin 4) ℂ := !![0, 1, 1, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0]
def J0 : Matrix (Fin 4) (Fin 4) ℂ := !![1, 1, 0, 0; 0, 1, 0, 0; 0, 0, -1, 1; 0, 0, 0, -1]
def P0 : Matrix (Fin 4) (Fin 4) ℂ := !![1, 1, 1, 0; 1, 0, -1, -1; 0, 2, 0, 2; 0, 2, 0, -2]
noncomputable def Q0 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1/2, 1/2, 0, -1/4; 0, 0, 1/4, 1/4; 1/2, -1/2, -1/4, 0; 0, 0, 1/4, -1/4]

theorem QP : Q0 * P0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Q0, P0, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

theorem PQ : P0 * Q0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Q0, P0, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

noncomputable def U0 : (Matrix (Fin 4) (Fin 4) ℂ)ˣ := ⟨Q0, P0, QP, PQ⟩

theorem simAJ : IsSimilar A0 J0 := by
  refine ⟨U0, ?_⟩
  show A0 = P0 * J0 * Q0
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [A0, J0, Q0, P0, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

theorem simAA : IsSimilar A0 A0 := ⟨1, by simp⟩

theorem jordanJ : IsJordanForm J0 := by
  refine ⟨?_, ?_, ?_⟩ <;> intro i j <;> fin_cases i <;> fin_cases j <;> simp [J0]

theorem nnzA : nnz A0 = 5 := by
  classical
  rw [nnz, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [show (Finset.univ.filter fun p : Fin 4 × Fin 4 => A0 p.1 p.2 ≠ 0) =
      {(0, 1), (0, 2), (1, 0), (2, 3), (3, 2)} from ?_]
  · rfl
  · ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [A0]

theorem nnzJ : nnz J0 = 6 := by
  classical
  rw [nnz, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [show (Finset.univ.filter fun p : Fin 4 × Fin 4 => J0 p.1 p.2 ≠ 0) =
      {(0, 0), (0, 1), (1, 1), (2, 2), (2, 3), (3, 3)} from ?_]
  · rfl
  · ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [J0]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_313224.main) := by
  intro h
  have := h 4 A0 J0 jordanJ simAJ A0 simAA
  rw [nnzA, nnzJ] at this
  omega
