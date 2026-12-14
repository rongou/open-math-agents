import OMAStatements.S_arxiv_2107_04542

open Finset Set

theorem OMA.solution : type_of% @OMA.S_arxiv_2107_04542.main := by
  classical
  intro Ω _ p q _ _ hp hq
  let d (w : Ω) := p w-q w
  let C := (∑ w, |d w|)/2
  have ht : ∑ w, d w = 0 := by simp [d,sum_sub_distrib,hp,hq]
  have he : ∑ w, max (d w) 0 = C := by
    have h (x : ℝ) : max x 0 = (|x|+x)/2 := by
      rcases le_total x 0 with h | h
      · simp [max_eq_right h,abs_of_nonpos h]
      · rw [max_eq_left h,abs_of_nonneg h]
        ring
    simp_rw [h]
    rw [← sum_div,sum_add_distrib,ht,add_zero]
  have hb (E : Finset Ω) : ∑ w ∈ E, d w ≤ C := by
    calc
      _ ≤ ∑ w ∈ E, max (d w) 0 := sum_le_sum fun w _ => le_max_left _ _
      _ ≤ ∑ w, max (d w) 0 := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => le_max_right _ _)
      _ = _ := he
  have hs (E : Finset Ω) : |∑ w ∈ E, d w| ≤ C := by
    have hh := sum_add_sum_compl E d
    rw [ht] at hh
    exact abs_le.mpr ⟨by linarith [hb Eᶜ],hb E⟩
  let P := univ.filter (fun w => 0 ≤ d w)
  have hP : ∑ w ∈ P, d w = C := by
    dsimp only [P]
    rw [sum_filter,← he]
    apply sum_congr rfl
    intro w _
    rcases le_total 0 (d w) with h | h
    · simp [h,max_eq_left h]
    · rcases h.eq_or_lt with hh | hh
      · simp [hh]
      · simp [hh.not_ge,max_eq_right h]
  simp_rw [← sum_sub_distrib]
  apply le_antisymm
  · apply csSup_le
    · exact ⟨_,mem_range_self (∅ : Finset Ω)⟩
    · rintro _ ⟨E,rfl⟩
      exact hs E
  · apply le_csSup
    · exact ⟨C,by rintro _ ⟨E,rfl⟩; exact hs E⟩
    · refine ⟨P,?_⟩
      change |∑ w ∈ P,d w| = C
      rw [hP,abs_of_nonneg]
      exact div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
