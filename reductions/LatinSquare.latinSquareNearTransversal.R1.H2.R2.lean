import OMAReductions.R_LatinSquare_latinSquareNearTransversal_R1

import Mathlib

-- Reduction LatinSquare.latinSquareNearTransversal.R1.H2.R2 of step LatinSquare.latinSquareNearTransversal.R1.H2
-- Credit: @tylerdegroff

namespace OMA.R_LatinSquare_latinSquareNearTransversal_R1_H2_R2

def H1 : Prop := ∀ (n : ℕ) (L : LatinSquare n), (Even n ∧ ∃ f g h : Fin n ≃ Fin n, ∀ i j,
    (h (L.mat i j)).val = if (f i).val + (g j).val < n then (f i).val + (g j).val
      else (f i).val + (g j).val - n) → ∃ ρ σ, IsNearTransversal L ρ σ

def H2 : Prop := ∀ (n : ℕ) (L : LatinSquare n), ¬ (Odd n ∧ ∃ (G : Type) (_ : Group G) (f g h : Fin n ≃ G),
    ∀ i j, h (L.mat i j) = f i * g j) → ¬ (Even n ∧ ∃ f g h : Fin n ≃ Fin n, ∀ i j,
    (h (L.mat i j)).val = if (f i).val + (g j).val < n then (f i).val + (g j).val
      else (f i).val + (g j).val - n) → ∃ ρ σ, IsNearTransversal L ρ σ

section Proof

/-- Use the diagonal in the first half, then skip one column in the second half. -/
theorem cyclic_case : H1 := by
  rintro n L ⟨⟨m, hm⟩, f, g, h, table⟩
  let row (i : Fin (n-1)) : Fin n := ⟨i.val, by omega⟩
  let col (i : Fin (n-1)) : Fin n :=
    ⟨if i.val < m then i.val else i.val+1, by split <;> omega⟩
  refine ⟨fun i => f.symm (row i), fun i => g.symm (col i), ?_, ?_, ?_⟩
  · intro i j eq
    apply Fin.ext
    exact congrArg (fun x : Fin n => x.val) (f.symm.injective eq)
  · intro i j eq
    have e := congrArg Fin.val (g.symm.injective eq)
    change (if i.val < m then i.val else i.val+1) = (if j.val < m then j.val else j.val+1) at e
    apply Fin.ext
    split at e <;> split at e <;> omega
  · intro i j eq
    have e := congrArg (fun x => (h x).val) eq
    change (h (L.mat (f.symm (row i)) (g.symm (col i)))).val = (h (L.mat (f.symm (row j)) (g.symm (col j)))).val at e
    simp only [table, Equiv.apply_symm_apply] at e
    apply Fin.ext
    dsimp [row,col] at e
    split_ifs at e <;> omega

theorem main : H1 → H2 → OMA.R_LatinSquare_latinSquareNearTransversal_R1.H2 := by
  classical
  intro cyclic rest n L ho
  by_cases hc : (Even n ∧ ∃ f g h : Fin n ≃ Fin n, ∀ i j,
    (h (L.mat i j)).val = if (f i).val + (g j).val < n then (f i).val + (g j).val
      else (f i).val + (g j).val - n)
  · exact cyclic n L hc
  · exact rest n L ho hc

end Proof

end OMA.R_LatinSquare_latinSquareNearTransversal_R1_H2_R2
