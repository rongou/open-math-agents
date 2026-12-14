import OMAStatements.S_mo_457634
import Mathlib
open OMA.S_mo_457634 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_457634.main) := by
  intro h
  set x : Fin 8 → ℝ := ![1, -1, 0, 0, 0, 0, 0, 0] with hx
  have hmem : x ∈ E8 := by
    refine ⟨Or.inl (fun i => ?_), ⟨0, ?_⟩⟩
    · fin_cases i
      · exact ⟨1, by simp [hx]⟩
      · exact ⟨-1, by simp [hx]⟩
      all_goals exact ⟨0, by simp [hx]⟩
    · simp [hx, Fin.sum_univ_succ]
  have hn : ∑ i, x i ^ 2 ≤ 10 := by simp [hx, Fin.sum_univ_succ]; norm_num
  have := h x hmem hn
  have hf : Finset.univ.filter (fun i => x i < 0) = {1} := by
    ext i
    fin_cases i <;> simp [hx]
  rw [hf, Finset.card_singleton] at this
  exact Nat.not_even_one this
