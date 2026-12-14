import OMAStatements.S_wp_disk_covering_problem

open Set Metric OMA.S_wp_disk_covering_problem

theorem OMA.solution : type_of% @OMA.S_wp_disk_covering_problem.main := by
  classical
  have (n : ℕ) (hn : 0 < n) : ∃ r : ℝ, IsLeast {radius | IsCoveringRadius n radius} r := by
    obtain ⟨q, ⟨hK, hC⟩, hq⟩ := ((isCompact_Icc.prod (isCompact_univ_pi fun _ =>
      isCompact_closedBall (0 : Plane) 2)).inter_right (isClosed_biInter fun x (_ : x ∈ closedBall (0 : Plane) 1) =>
        isClosed_iUnion_of_finite fun i : Fin n => isClosed_le (by fun_prop) continuous_fst
          (f := fun q : ℝ × (Fin n → Plane) => dist x (q.2 i)))).exists_isMinOn
      ⟨(1, 0), ⟨⟨zero_le_one, le_rfl⟩, fun _ _ => mem_closedBall_self zero_le_two⟩, mem_iInter₂.2 fun x hx => mem_iUnion.2 ⟨⟨0, hn⟩, hx⟩⟩ continuous_fst.continuousOn
    refine ⟨q.1, ⟨q.2, fun x hx => let ⟨i, h⟩ := mem_iUnion.1 (mem_iInter₂.1 hC x hx); mem_iUnion.2 ⟨i, h⟩⟩, ?_⟩
    rintro r' ⟨c, hc⟩
    by_cases h : r' ≤ 1
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hc (mem_closedBall_self zero_le_one))
      refine isMinOn_iff.1 hq (r', fun j => if ‖c j‖ ≤ 2 then c j else 0)
        ⟨⟨⟨dist_nonneg.trans hi, h⟩, fun j _ => ?_⟩, mem_iInter₂.2 fun x hx => ?_⟩
      · dsimp only
        split_ifs with h' <;> simp [h']
      · obtain ⟨j, hj⟩ := mem_iUnion.1 (hc hx)
        have : ‖c j‖ ≤ 2 := by
          linarith [dist_triangle (c j) x 0, dist_comm x (c j), dist_zero_right (c j), mem_closedBall.1 hx, mem_closedBall.1 hj]
        exact mem_iUnion.2 ⟨j, by simpa [this] using hj⟩
    · linarith [hK.1.2]
  choose! r hr using this
  exact ⟨r, hr⟩
