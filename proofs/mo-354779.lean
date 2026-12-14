import OMAStatements.S_mo_354779

open OMA.S_mo_354779

theorem OMA.solution : type_of% @OMA.S_mo_354779.main := by
  intro n aP aM c hpos
  constructor
  · intro h u v hu hv
    refine le_trans (h (u - v)) ?_
    apply add_le_add_right
    apply Finset.sum_le_sum
    intro i _
    have h1 := (hpos i).1
    have h2 := (hpos i).2
    have hu' := hu i
    have hv' := hv i
    simp only [Pi.sub_apply]
    split_ifs with hx
    · have hsq : (u i - v i) ^ 2 ≤ u i ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hsq h1.le, mul_nonneg h2.le (sq_nonneg (v i))]
    · have hsq : (u i - v i) ^ 2 ≤ v i ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hsq h2.le, mul_nonneg h1.le (sq_nonneg (u i))]
  · intro h x
    have key := h (fun i => max (x i) 0) (fun i => max (-x i) 0)
      (fun i => le_max_right _ _) (fun i => le_max_right _ _)
    have hx : ((fun i => max (x i) 0) - (fun i => max (-x i) 0) : Fin n → ℝ) = x := by
      funext i
      simp only [Pi.sub_apply]
      rcases le_total 0 (x i) with hxi | hxi
      · rw [max_eq_left hxi, max_eq_right (by linarith)]
        ring
      · rw [max_eq_right hxi, max_eq_left (by linarith)]
        ring
    rw [hx] at key
    convert key using 2
    refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs with hxi
    · rw [max_eq_left hxi, max_eq_right (by linarith)]
      ring
    · push_neg at hxi
      rw [max_eq_right hxi.le, max_eq_left (by linarith)]
      ring
