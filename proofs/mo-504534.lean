import OMAStatements.S_mo_504534

open OMA.S_mo_504534

namespace OMA.P_mo_504534

lemma layer_eq (r : ℝ) (hr0 : 0 < r) (hr : r < 1 / 2) :
    {x ∈ Set.Ioo (0:ℝ) 1 | 0 < Metric.infDist x ({0, 1} : Set ℝ) ∧
        Metric.infDist x ({0, 1} : Set ℝ) < r} = Set.Ioo 0 r ∪ Set.Ioo (1 - r) 1 := by
  have hne : ({0, 1} : Set ℝ).Nonempty := ⟨0, by simp⟩
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_Ioo, Set.mem_union]
  constructor
  · rintro ⟨⟨h0, h1⟩, -, hd⟩
    obtain ⟨y, hy, hxy⟩ := (Metric.infDist_lt_iff hne).1 hd
    rcases hy with hy | hy
    · subst hy
      rw [Real.dist_eq, abs_lt] at hxy
      left; constructor <;> linarith
    · rw [Set.mem_singleton_iff] at hy
      subst hy
      rw [Real.dist_eq, abs_lt] at hxy
      right; constructor <;> linarith
  · intro hx
    have hx01 : 0 < x ∧ x < 1 := by
      rcases hx with ⟨a, b⟩ | ⟨a, b⟩ <;> constructor <;> linarith
    refine ⟨hx01, ?_, ?_⟩
    · have hm : 0 < min x (1 - x) := lt_min hx01.1 (by linarith)
      refine lt_of_lt_of_le hm ?_
      by_contra hc
      push_neg at hc
      obtain ⟨y, hy, hxy⟩ := (Metric.infDist_lt_iff hne).1 hc
      rcases hy with hy | hy
      · subst hy
        rw [Real.dist_eq, abs_lt] at hxy
        have := min_le_left x (1 - x)
        linarith [hxy.2]
      · rw [Set.mem_singleton_iff] at hy
        subst hy
        rw [Real.dist_eq, abs_lt] at hxy
        have := min_le_right x (1 - x)
        linarith [hxy.1]
    · rw [Metric.infDist_lt_iff hne]
      rcases hx with ⟨a, b⟩ | ⟨a, b⟩
      · refine ⟨0, by simp, ?_⟩
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith
      · refine ⟨1, by simp, ?_⟩
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith

lemma frontier_layer (r : ℝ) (hr0 : 0 < r) (hr : r < 1 / 2) :
    frontier (Set.Ioo (0:ℝ) r ∪ Set.Ioo (1 - r) 1) = {0, r, 1 - r, 1} := by
  have hop : IsOpen (Set.Ioo (0:ℝ) r ∪ Set.Ioo (1 - r) 1) := isOpen_Ioo.union isOpen_Ioo
  rw [hop.frontier_eq, closure_union, closure_Ioo hr0.ne, closure_Ioo (by linarith)]
  ext x
  simp only [Set.mem_diff, Set.mem_union, Set.mem_Icc, Set.mem_Ioo, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hc, hn⟩
    push_neg at hn
    rcases hc with ⟨a, b⟩ | ⟨a, b⟩
    · rcases eq_or_lt_of_le a with h | h
      · left; exact h.symm
      · rcases eq_or_lt_of_le b with h' | h'
        · right; left; exact h'
        · exact absurd (hn.1 h) (not_le.2 h')
    · rcases eq_or_lt_of_le a with h | h
      · right; right; left; exact h.symm
      · rcases eq_or_lt_of_le b with h' | h'
        · right; right; right; exact h'
        · exact absurd (hn.2 h) (not_le.2 h')
  · rintro (h | h | h | h) <;> subst h
    · refine ⟨Or.inl ⟨le_refl _, hr0.le⟩, ?_⟩
      rintro (⟨a, b⟩ | ⟨a, b⟩) <;> linarith
    · refine ⟨Or.inl ⟨hr0.le, le_refl _⟩, ?_⟩
      rintro (⟨a, b⟩ | ⟨a, b⟩) <;> linarith
    · refine ⟨Or.inr ⟨le_refl _, by linarith⟩, ?_⟩
      rintro (⟨a, b⟩ | ⟨a, b⟩) <;> linarith
    · refine ⟨Or.inr ⟨by linarith, le_refl _⟩, ?_⟩
      rintro (⟨a, b⟩ | ⟨a, b⟩) <;> linarith

lemma ncard_four (r : ℝ) (hr0 : 0 < r) (hr : r < 1 / 2) :
    ({0, r, 1 - r, 1} : Set ℝ).ncard = 4 := by
  have h1 : (0:ℝ) ∉ ({r, 1 - r, 1} : Set ℝ) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    refine ⟨by linarith, by linarith, by norm_num⟩
  have h2 : r ∉ ({1 - r, 1} : Set ℝ) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    refine ⟨by linarith, by linarith⟩
  rw [Set.ncard_insert_of_notMem h1, Set.ncard_insert_of_notMem h2,
    Set.ncard_pair (by linarith)]

end OMA.P_mo_504534

theorem OMA.solution : type_of% @OMA.S_mo_504534.main := by
  refine ⟨0, 1, one_pos, ?_⟩
  intro h
  simp only [frontier_Ioo (one_pos : (0:ℝ) < 1)] at h
  have hev : (fun r : ℝ ↦ (Set.ncard (frontier {x ∈ Set.Ioo (0:ℝ) 1 |
      0 < Metric.infDist x ({0, 1} : Set ℝ) ∧ Metric.infDist x ({0, 1} : Set ℝ) < r}) : ℝ))
      =ᶠ[nhdsWithin 0 (Set.Ioi 0)] fun _ ↦ (4 : ℝ) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 / 2 by norm_num)] with r hr
    rw [OMA.P_mo_504534.layer_eq r hr.1 hr.2, OMA.P_mo_504534.frontier_layer r hr.1 hr.2,
      OMA.P_mo_504534.ncard_four r hr.1 hr.2]
    norm_num
  have h4 := (tendsto_const_nhds (x := (4 : ℝ))).congr' hev.symm
  have := tendsto_nhds_unique h h4
  rw [Set.ncard_pair (by norm_num)] at this
  norm_num at this
