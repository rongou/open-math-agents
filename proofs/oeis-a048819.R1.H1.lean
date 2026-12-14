import OMAReductions.R_oeis_a048819_R1

theorem OMA.solution : OMA.R_oeis_a048819_R1.H1 := by
  rintro f ⟨hc, hL, hS⟩
  have a := hS (1/2); have b := hL (1/2); have c := hS (1/3); have d := hL (1/3); have e := hS (1/4)
  have g := hL (2/3); have k := hL (3/4); have l := hL 0; have m := hS 0
  norm_num [Set.mem_Icc] at a b c d e g k l m
  obtain ⟨x, ⟨h1, h2⟩, he⟩ := intermediate_value_Ioo (by norm_num : (2/5:ℝ) ≤ 3/7) ((hc.mono (Set.Icc_subset_Icc (by norm_num) (by norm_num))).sub continuousOn_id) (show (0:ℝ) ∈ Set.Ioo (f (2/5) - 2/5) (f (3/7) - 3/7) by constructor <;> linarith)
  have := hS x ⟨by linarith, by linarith⟩
  replace he : f x = x := sub_eq_zero.1 he
  refine ⟨x, ⟨by linarith, h2.le⟩, ?_, fun z hz => ?_⟩
  · clear hL hS hc
    repeat rw [Finset.card_insert_of_notMem (by simp; grind)]
    rfl
  simp at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl <;> exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
