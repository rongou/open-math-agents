import OMAStatements.S_mo_249870
open OMA.S_mo_249870 Finset

theorem OMA.solution : type_of% @OMA.S_mo_249870.main := by
  intro V E _ _ _ ends w _ _
  classical
  let trees := spanningTrees ends
  let wt := fun t : Finset E => ∏ e ∈ t, w e
  let total := ∑ t ∈ trees, wt t
  dsimp only
  intro hpos
  change 0 < total at hpos
  change (∑ e : E, (1 - (∑ t ∈ trees, if e ∈ t then 0 else wt t) / total)) /
      (Fintype.card E : ℝ) = _

  have hsize (t) (ht : t ∈ trees) : t.card = Fintype.card V - 1 := by
    simp only [trees, spanningTrees, mem_filter, mem_univ, true_and] at ht
    obtain ⟨H, hH, hb⟩ := ht
    have h := (SimpleGraph.isTree_iff_connected_and_card.mp hH).2
    have hcard := Nat.card_congr hb.equiv
    rw [← hcard] at h
    change Nat.card t + 1 = Nat.card V at h
    simp only [Nat.card_eq_fintype_card, Fintype.card_coe] at h
    omega

  have hincl (e) : 1 - (∑ t ∈ trees, if e ∈ t then 0 else wt t) / total =
      (∑ t ∈ trees, if e ∈ t then wt t else 0) / total := by
    rw [← div_self hpos.ne', ← sub_div]
    congr 1
    simp [total, ← sum_sub_distrib, sub_ite]
  simp_rw [hincl]
  rw [← sum_div, sum_comm]
  have hinner (t) (ht : t ∈ trees) :
      (∑ e : E, if e ∈ t then wt t else 0) = ((Fintype.card V - 1 : ℕ) : ℝ) * wt t := by
    rw [← hsize t ht, ← sum_filter]
    simp
  rw [sum_congr rfl hinner, ← mul_sum]
  change _ * total / total / _ = _
  rw [mul_div_cancel_right₀ _ hpos.ne']

