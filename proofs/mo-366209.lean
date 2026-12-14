import OMAStatements.S_mo_366209

private lemma ball_subset_of_infDist_frontier {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Set E} {x : E} (hx : x ∈ M) :
    Metric.ball x (Metric.infDist x (frontier M)) ⊆ M := by
  set r := Metric.infDist x (frontier M)
  by_cases hr : r ≤ 0
  · rw [Metric.ball_eq_empty.mpr hr]
    exact Set.empty_subset _
  · push_neg at hr
    have hdisj : Disjoint (Metric.ball x r) (frontier M) := by
      rw [Set.disjoint_left]
      intro y hy hyf
      have hle : r ≤ dist x y := Metric.infDist_le_dist_of_mem hyf
      have hlt : dist y x < r := Metric.mem_ball.mp hy
      rw [dist_comm] at hlt
      linarith
    have hconn : IsConnected (Metric.ball x r) :=
      (convex_ball x r).isConnected ⟨x, Metric.mem_ball_self hr⟩
    have hsub : Metric.ball x r ⊆ interior M ∪ (closure M)ᶜ := by
      intro y hy
      by_cases hcl : y ∈ closure M
      · left
        by_contra hint
        exact Set.disjoint_left.mp hdisj hy ⟨hcl, hint⟩
      · right
        exact hcl
    have hxint : x ∈ interior M := by
      by_contra hint
      exact Set.disjoint_left.mp hdisj (Metric.mem_ball_self hr) ⟨subset_closure hx, hint⟩
    have hball_int : Metric.ball x r ⊆ interior M := by
      refine hconn.isPreconnected.subset_left_of_subset_union isOpen_interior
        isClosed_closure.isOpen_compl ?_ hsub ⟨x, Metric.mem_ball_self hr, hxint⟩
      rw [Set.disjoint_left]
      intro y hy1 hy2
      exact hy2 (subset_closure (interior_subset hy1))
    exact hball_int.trans interior_subset

theorem OMA.solution : type_of% @OMA.S_mo_366209.main := by
  intro n M hconv _hcomp hbd
  refine ⟨hconv, ?_⟩
  intro x hx y hy a b ha hb hab
  set r := Metric.infDist x (frontier M)
  set s := Metric.infDist y (frontier M)
  have hr : 0 ≤ r := Metric.infDist_nonneg
  have hs : 0 ≤ s := Metric.infDist_nonneg
  have hbx : Metric.ball x r ⊆ M := ball_subset_of_infDist_frontier hx
  have hby : Metric.ball y s ⊆ M := ball_subset_of_infDist_frontier hy
  set z := a • x + b • y
  set t := a * r + b * s
  change t ≤ Metric.infDist z (frontier M)
  by_cases ht : t ≤ 0
  · exact ht.trans Metric.infDist_nonneg
  · push_neg at ht
    have hbz : Metric.ball z t ⊆ M := by
      intro w hw
      have hdist : ‖w - z‖ < t := by
        simpa [Metric.mem_ball, dist_eq_norm] using hw
      set u := t⁻¹ • (w - z)
      have hu : ‖u‖ < 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
        exact (inv_mul_lt_iff₀ ht).mpr (by simpa using hdist)
      have hxu : x + r • u ∈ M := by
        rcases eq_or_lt_of_le hr with hr0 | hrpos
        · simpa [← hr0] using hx
        · apply hbx
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_eq_abs, abs_of_pos hrpos]
          exact mul_lt_of_lt_one_right hrpos hu
      have hyu : y + s • u ∈ M := by
        rcases eq_or_lt_of_le hs with hs0 | hspos
        · simpa [← hs0] using hy
        · apply hby
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_eq_abs, abs_of_pos hspos]
          exact mul_lt_of_lt_one_right hspos hu
      have hcomb : a • (x + r • u) + b • (y + s • u) = w := by
        calc a • (x + r • u) + b • (y + s • u)
            = (a • x + b • y) + (a * r + b * s) • u := by
              rw [smul_add, smul_add, smul_smul a r u, smul_smul b s u, add_smul]
              abel
          _ = z + t • (t⁻¹ • (w - z)) := rfl
          _ = z + (w - z) := by rw [smul_smul, mul_inv_cancel₀ (ne_of_gt ht), one_smul]
          _ = w := add_sub_cancel z w
      rw [← hcomb]
      exact hconv hxu hyu ha hb hab
    have hbz_int : Metric.ball z t ⊆ interior M :=
      interior_maximal hbz Metric.isOpen_ball
    rw [Metric.le_infDist hbd]
    intro p hp
    by_contra hlt
    push_neg at hlt
    have hpball : p ∈ Metric.ball z t := by
      rw [Metric.mem_ball, dist_comm]
      exact hlt
    exact hp.2 (hbz_int hpball)
