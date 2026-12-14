import OMAStatements.S_mo_393774

open OMA.S_mo_393774
open Set MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_393774.main) := by
  intro h
  let G : ℝ → ℝ := fun y => (1 - |y|) / 2
  have hc : ContinuousOn G (Icc (-1) 1) := by
    dsimp [G]
    fun_prop
  have ha : G (-1) = 0 := by norm_num [G]
  have hb : G 1 = 0 := by norm_num [G]
  have hp : ∀ y ∈ Icc (-1 : ℝ) 0,
      HasDerivWithinAt G ((1 / 2 : ℝ) / 1) (Icc (-1) 0) y := by
    intro y hy
    have hd : HasDerivAt (fun z : ℝ => (1 + z) / 2) ((1 / 2 : ℝ) / 1) y := by
      simpa using (((hasDerivAt_id y).const_add 1).div_const 2)
    apply hd.hasDerivWithinAt.congr
    · intro z hz
      simp [G, abs_of_nonpos hz.2, sub_neg_eq_add]
    · simp [G, abs_of_nonpos hy.2, sub_neg_eq_add]
  have hq : ∀ y ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt G ((-(1 / 2 : ℝ)) / 1) (Icc 0 1) y := by
    intro y hy
    have hd : HasDerivAt (fun z : ℝ => (1 - z) / 2) ((-(1 / 2 : ℝ)) / 1) y := by
      simpa [neg_div] using (((hasDerivAt_id y).const_sub 1).div_const 2)
    apply hd.hasDerivWithinAt.congr
    · intro z hz
      simp [G, abs_of_nonneg hz.1]
    · simp [G, abs_of_nonneg hy.1]
  have hu : ∀ y ∈ Icc (-1 : ℝ) 1,
      HasDerivWithinAt (fun _ : ℝ => (1 : ℝ)) ((0 : ℝ) / 1) (Icc (-1) 1) y := by
    intro y hy
    simpa using (hasDerivWithinAt_const y (Icc (-1 : ℝ) 1) (1 : ℝ))
  have he := h (-1) 1 0 1 (by norm_num) (by norm_num) (by norm_num)
    G (1 / 2) (-(1 / 2)) hc ha hb hp hq (by norm_num) (fun _ => 1) 0 hu
  have hi : (∫ y in frontier (Ioo (-1 : ℝ) 1),
      (1 : ℝ) * (if y = -1 then -(1 / 2) else -(1 / 2)) ∂Measure.count) ≤ 0 := by
    apply integral_nonpos
    intro y
    simp
  change (1 : ℝ) = _ at he
  rw [← he] at hi
  norm_num at hi
