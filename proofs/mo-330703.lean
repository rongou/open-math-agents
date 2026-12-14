import OMAStatements.S_mo_330703

-- Credit: @Aranduil
open Set Filter Topology OMA.S_mo_330703
open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_330703.main := by
  classical
  intro m n Y z
  let F : Set (V n) := {w | ∀ i, 0 ≤ Y i w}
  have closed : IsClosed F := by
    dsimp [F]
    rw [Set.ofPred_forall]
    exact isClosed_iInter (fun i => isClosed_le continuous_const (Y i).continuous)
  have convex : Convex ℝ F := by
    intro x hx y hy a b ha hb _ i
    simp only [map_add, map_smul, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))
  have h0 : (0 : V n) ∈ F := by intro i; simp
  obtain ⟨y, hy, hmin⟩ := exists_norm_eq_iInf_of_complete_convex ⟨0,h0⟩ closed.isComplete convex z
  have hvar := (norm_eq_iInf_iff_real_inner_le_zero convex hy).mp hmin
  let s := Finset.univ.filter (fun i => Y i y = 0)
  let K : Submodule ℝ (V n) := ⨅ i : s, (Y i).ker
  have hyK : y ∈ K := by
    apply (Submodule.mem_iInf _).mpr
    intro i
    exact (Finset.mem_filter.mp i.property).2
  have inward (v : V n) (hv : v ∈ K) : ⟪z - y, v⟫_ℝ ≤ 0 := by
    have hfeas : ∀ᶠ t : ℝ in 𝓝 0, y + t • v ∈ F := by
      change ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 0 ≤ Y i (y + t • v)
      apply Filter.eventually_all.mpr
      intro i
      by_cases hi : Y i y = 0
      · have hv' : Y i v = 0 := (Submodule.mem_iInf _).mp hv ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
        filter_upwards with t
        simp [map_add, map_smul, hi, hv']
      · have hpos : 0 < Y i y := lt_of_le_of_ne (hy i) (Ne.symm hi)
        have hc : Continuous (fun t : ℝ => Y i (y + t • v)) := by fun_prop
        have hlim : Tendsto (fun t : ℝ => Y i (y + t • v)) (𝓝 0) (𝓝 (Y i y)) := by
          simpa using (hc.continuousAt (x := 0)).tendsto
        exact (hlim.eventually_const_lt hpos).mono (fun _ ht => ht.le)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hfeas
    have ht : 0 < ε/2 := by linarith
    have hmem : y + (ε/2) • v ∈ F := hball (y := ε/2) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht]; linarith)
    have hsign := hvar _ hmem
    rw [add_sub_cancel_left, real_inner_smul_right] at hsign
    exact nonpos_of_mul_nonpos_right hsign ht
  have hproj : candidate Y z s = y := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero hyK
    intro v hv
    apply le_antisymm (inward v hv)
    have hneg := inward (-v) (K.neg_mem hv)
    simpa using hneg
  refine ⟨s, ?_, ?_⟩
  · rw [hproj]
    exact hy
  · intro x hx
    rw [hproj, dist_eq_norm, dist_eq_norm, hmin]
    exact ciInf_le ⟨0, Set.forall_mem_range.mpr (fun _ => norm_nonneg _)⟩ (⟨x,hx⟩ : F)
