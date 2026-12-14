import OMAStatements.S_mo_237999

open Matrix
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_237999.main) := fun h => by
  let A : Matrix _ _ ℝ := !![1, -1; 0, 0]
  have b := h 2 A (fun i => by fin_cases i <;> simp [A])
    (fun i => by rw [Finset.sum_erase_eq_sub (by simp)]; fin_cases i <;> norm_num [A])
    (by rintro ⟨R, D, S, -, hs, ht, hD, hA⟩
        have ⟨h0, h1⟩ := (by decide : ∀ T : Finset (Fin 2), T.Nonempty → T ≠ Finset.univ →
          ((0 : Fin 2) ∈ T ↔ (1 : Fin 2) ∉ T) ∧ ((1 : Fin 2) ∈ T ↔ (0 : Fin 2) ∉ T)) S hs ht
        have hD' : Dᵀ = D := by ext i j; fin_cases i <;> fin_cases j <;> simp [hD 0 1 h0, hD 1 0 h1]
        simpa [A] using congr($(show Aᵀ = A by simp [hA, hD', Matrix.mul_assoc]) 0 1)) ![1, 2]
  norm_num [A, dotProduct, mulVec] at b
