import OMAStatements.S_mo_284028

namespace WeightedBlowupProof

open OMA.S_mo_284028

theorem ord_eq (m : M) (i : Fin 5) :
    ord m i = m 0 * ray i 0 + m 1 * ray i 1 + m 2 * ray i 2 := by
  simp [ord, Fin.sum_univ_three]

theorem main_proof :
    (∃ m : M, ord m 0 = 0 ∧ ord m 1 = 0 ∧ ord m 3 = 2) ∧
    (∀ m : M, ord m 0 = 0 → ord m 1 = 0 → ord m 3 = 2 →
      (ord m 4 : ℚ) / 2 = 1 / 2) ∧
    relativeK = ![0,0,0,3,2] ∧ Cartier relativeK := by
  refine ⟨⟨![0, 0, 1], by decide, by decide, by decide⟩, ?_, ?_, ?_⟩
  · intro m h0 h1 h3
    simp only [ord_eq, ray] at h0 h1 h3 ⊢
    simp at h0 h1 h3 ⊢
    have h2 : m 2 = 1 := by omega
    have h4 : ((m 0 : ℚ) + m 1 + m 2) = 1 := by
      have : m 0 + m 1 + m 2 = 1 := by omega
      exact_mod_cast this
    rw [h4]
    norm_num
  · funext i
    fin_cases i <;> decide
  · intro c hc
    simp only [charts, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · exact ⟨![0, 3, 0], by decide⟩
    · exact ⟨![3, 0, 0], by decide⟩
    · exact ⟨![0, 0, 2], by decide⟩
    · exact ⟨![0, 1, 1], by decide⟩
    · exact ⟨![1, 0, 1], by decide⟩

end WeightedBlowupProof

theorem OMA.solution : type_of% @OMA.S_mo_284028.main := WeightedBlowupProof.main_proof
