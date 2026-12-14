import OMAStatements.S_mo_415296

open OMA.S_mo_415296

private def IsEpsSeparated {M : Type*} [MetricSpace M] (ε : ℝ) (s : Finset M) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ε ≤ dist x y

private lemma separated_card_mul_le {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    (X : BoundedVolumeSpace M) {ε : ℝ}
    {V_lo : ENNReal} (hlo : ∀ x : M, V_lo ≤ X.vol (Metric.ball x (ε / 2)))
    {s : Finset M} (hs : IsEpsSeparated ε s) :
    (s.card : ENNReal) * V_lo ≤ X.vol Set.univ := by
  have hdisj : (s : Set M).PairwiseDisjoint (fun x => Metric.ball x (ε / 2)) := by
    intro x hx y hy hxy
    rw [Function.onFun, Set.disjoint_left]
    intro z hzx hzy
    rw [Metric.mem_ball] at hzx hzy
    have h1 : ε ≤ dist x y := hs x hx y hy hxy
    have h2 : dist x y ≤ dist x z + dist z y := dist_triangle x z y
    rw [dist_comm x z] at h2
    linarith
  have hsum : (s.card : ENNReal) * V_lo ≤ ∑ x ∈ s, X.vol (Metric.ball x (ε / 2)) := by
    calc (s.card : ENNReal) * V_lo
        = ∑ _x ∈ s, V_lo := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ s, X.vol (Metric.ball x (ε / 2)) := Finset.sum_le_sum (fun x _ => hlo x)
  have hmeas : ∀ x ∈ s, MeasurableSet (Metric.ball x (ε / 2)) :=
    fun x _ => Metric.isOpen_ball.measurableSet
  have hunion : ∑ x ∈ s, X.vol (Metric.ball x (ε / 2)) = X.vol (⋃ x ∈ s, Metric.ball x (ε / 2)) := by
    rw [MeasureTheory.measure_biUnion_finset hdisj hmeas]
  exact hsum.trans (hunion.le.trans (MeasureTheory.measure_mono (Set.subset_univ _)))

theorem OMA.solution : type_of% @OMA.S_mo_415296.main := by
  classical
  intro M _ _ _ X ε hε V_lo V_hi hV_lo hV_lo_top hlo hhi
  -- Bound the cardinality of any ε-separated finite set
  have hbound : ∃ K : ℕ, ∀ s : Finset M, IsEpsSeparated ε s → s.card ≤ K := by
    have hfin : X.vol Set.univ / V_lo < ⊤ :=
      ENNReal.div_lt_top X.vol_univ_lt_top.ne hV_lo.ne'
    obtain ⟨K, hK⟩ := ENNReal.exists_nat_gt hfin.ne
    refine ⟨K, fun s hs => ?_⟩
    have hmul := separated_card_mul_le X hlo hs
    have hdiv : (s.card : ENNReal) ≤ X.vol Set.univ / V_lo := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl hV_lo.ne') (Or.inl hV_lo_top.ne)]
      exact hmul
    have hlt : (s.card : ENNReal) < (K : ENNReal) := hdiv.trans_lt hK
    exact Nat.le_of_lt (by exact_mod_cast hlt)
  obtain ⟨K, hK⟩ := hbound
  -- Choose a maximal-cardinality ε-separated finite set
  let P : ℕ → Prop := fun n => ∃ s : Finset M, IsEpsSeparated ε s ∧ s.card = n
  have hP0 : P 0 := ⟨∅, fun _ hx => absurd hx (Finset.notMem_empty _), rfl⟩
  have hPmax : ∃ m : ℕ, P m ∧ ∀ n : ℕ, P n → n ≤ m := by
    have hne : (Finset.filter P (Finset.range (K + 1))).Nonempty := by
      refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ K), hP0⟩⟩
    obtain ⟨m, hm, hm_max⟩ := Finset.exists_max_image _ id hne
    refine ⟨m, (Finset.mem_filter.mp hm).2, fun n hn => ?_⟩
    obtain ⟨s, hs, rfl⟩ := hn
    have hmem : s.card ∈ Finset.filter P (Finset.range (K + 1)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hK s hs)), ⟨s, hs, rfl⟩⟩
    exact hm_max s.card hmem
  obtain ⟨m, ⟨s₀, hs₀_sep, hs₀_card⟩, hm_max⟩ := hPmax
  -- A maximal ε-separated set is an ε-cover
  have hs₀_cover : IsEpsCover ε s₀ := by
    intro p
    by_contra hnot
    push Not at hnot
    have hp_not_mem : p ∉ s₀ := by
      intro hp
      have := hnot p hp
      rw [dist_self] at this
      linarith
    have hsep' : IsEpsSeparated ε (insert p s₀) := by
      intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with rfl | hx' <;>
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact absurd rfl hxy
      · exact le_of_lt (hnot y hy')
      · rw [dist_comm]; exact le_of_lt (hnot x hx')
      · exact hs₀_sep x hx' y hy' hxy
    have hcard' : (insert p s₀).card = m + 1 := by
      rw [Finset.card_insert_of_notMem hp_not_mem, hs₀_card]
    have hle := hm_max (m + 1) ⟨insert p s₀, hsep', hcard'⟩
    omega
  -- Now establish both bounds on coveringNumber M ε
  let S : Set ℕ := { N : ℕ | ∃ s : Finset M, s.card = N ∧ IsEpsCover ε s }
  have hS_ne : S.Nonempty := ⟨m, s₀, hs₀_card, hs₀_cover⟩
  have hmem_inf : coveringNumber M ε ∈ S := Nat.sInf_mem hS_ne
  have hle_m : coveringNumber M ε ≤ m := Nat.sInf_le ⟨s₀, hs₀_card, hs₀_cover⟩
  constructor
  · obtain ⟨s, hs_card, hs_cover⟩ := hmem_inf
    have huniv : Set.univ ⊆ ⋃ q ∈ s, Metric.closedBall q ε := by
      intro p _
      obtain ⟨q, hq, hdist⟩ := hs_cover p
      exact Set.mem_biUnion hq hdist
    calc X.vol Set.univ
        ≤ X.vol (⋃ q ∈ s, Metric.closedBall q ε) := MeasureTheory.measure_mono huniv
      _ ≤ ∑ q ∈ s, X.vol (Metric.closedBall q ε) := MeasureTheory.measure_biUnion_finset_le s _
      _ ≤ ∑ _q ∈ s, V_hi := Finset.sum_le_sum (fun q _ => hhi q)
      _ = (s.card : ENNReal) * V_hi := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (coveringNumber M ε : ENNReal) * V_hi := by rw [hs_card]
  · calc (coveringNumber M ε : ENNReal) * V_lo
        ≤ (m : ENNReal) * V_lo := by
          gcongr
      _ = (s₀.card : ENNReal) * V_lo := by rw [hs₀_card]
      _ ≤ X.vol Set.univ := separated_card_mul_le X hlo hs₀_sep
