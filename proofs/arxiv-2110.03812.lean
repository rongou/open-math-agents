import OMAStatements.S_arxiv_2110_03812

open OMA.S_arxiv_2110_03812

lemma spec2 (G : Digraph 2) (a : G 0 0 = false) (b : G 1 0 = false) (c : G 1 1 = false) :
    spectrum G = {0} := by
  ext lam
  change (∃ _, _) ↔ lam = 0
  constructor
  · rintro ⟨x, hx, hnn, hrs, ho⟩
    have r0 := hrs 0; have r1 := hrs 1
    simp [Fin.sum_univ_two, rowSlack, a, b, c] at r0 r1 ho
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := fun h0 => hx (by ext i; fin_cases i <;> assumption)
      simpa [hx1, hx0] using ho
    · nlinarith [mul_nonneg (hnn 0) (sub_nonneg.mpr r0), mul_nonpos_of_nonneg_of_nonpos (hnn 1) r1, sq_pos_of_ne_zero hx1]
  · rintro rfl
    refine ⟨![1, 0], fun h => by simpa using congrFun h 0, ?_, ?_, ?_⟩
    all_goals first | intro i; fin_cases i <;> simp [rowSlack, Fin.sum_univ_two, a, b, c] | simp [rowSlack, Fin.sum_univ_two, a]

theorem OMA.solution : type_of% @OMA.S_arxiv_2110_03812.main := by
  refine ⟨2, fun _ _ => false, fun i j => decide (i = 0 ∧ j = 1), by decide, by decide, by decide, ?_⟩
  rw [spec2 (fun _ _ => false) rfl rfl rfl, spec2 (fun i j => decide (i = 0 ∧ j = 1)) rfl rfl rfl]
