import OMAStatements.S_arxiv_2611_19679

open OMA.S_arxiv_2611_19679

private theorem ttc_of_firstContact {Z : Prediction} {T s : ℝ} {x : State} {c : ℝ}
    (h : firstContact Z T s x c) : ttc Z T s x = c - s := by
  rcases h with ⟨hl, hT, hv⟩
  have hmin : IsLeast (insert T {r | r ∈ Set.Icc s T ∧ (Z s x r).1 = 0 ∧ (Z s x r).2 < 0}) c := by
    refine ⟨Set.mem_insert_of_mem _ ⟨hl.1.1, hl.1.2, hv⟩, ?_⟩
    intro r hr
    rcases Set.mem_insert_iff.mp hr with rfl | hr
    · exact hT.le
    · exact hl.2 ⟨hr.1, hr.2.1⟩
  unfold ttc
  rw [hmin.csInf_eq]

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_19679.main := by
  intro Z T hstart hflow hcont s x hs k hk hkt
  obtain ⟨hs₀, hsT, hx₀, c, hcontact⟩ := hs
  have ht := ttc_of_firstContact hcontact
  rcases hcontact with ⟨hl, hcT, hcv⟩
  have hc := hl.1.1
  rw [ht] at hkt
  have hsc : s + k < c := by linarith
  have hT' : T ≤ T + 1 := by linarith
  have hs' : s ∈ Set.Icc 0 (T + 1) := ⟨hs₀, hsT.le.trans hT'⟩
  have hsk : s ≤ s + k := by linarith
  have hsk' : s + k ∈ Set.Icc 0 (T + 1) :=
    ⟨hs₀.trans hsk, hsc.le.trans (hc.2.trans hT')⟩
  have hc' : c ∈ Set.Icc 0 (T + 1) := ⟨hs₀.trans hc.1, hc.2.trans hT'⟩
  let y := Z s x (s + k)
  have hsame (r : ℝ) (hr : r ∈ Set.Icc 0 (T + 1)) : Z (s + k) y r = Z s x r :=
    hflow s hs' x (s + k) hsk' r hr
  have hy₀ : 0 < y.1 := by
    by_contra! hy
    have hzero : (Z s x s).1 = x.1 := congrArg Prod.fst (hstart s hs' x)
    have hinterval : Set.Icc s (s + k) ⊆ Set.Icc 0 (T + 1) :=
      fun _ hr => ⟨hs₀.trans hr.1, hr.2.trans hsk'.2⟩
    have hsub := intermediate_value_Icc' hsk ((hcont s hs' x).mono hinterval)
    have hmem : (0 : ℝ) ∈ Set.Icc (Z s x (s + k)).1 (Z s x s).1 :=
      ⟨hy, hzero ▸ hx₀.le⟩
    obtain ⟨r, hr, hz⟩ := hsub hmem
    exact (not_le_of_gt (hr.2.trans_lt hsc))
      (hl.2 ⟨⟨hr.1, hr.2.trans (hsc.le.trans hc.2)⟩, hz⟩)
  have hyContact : firstContact Z T (s + k) y c := by
    refine ⟨⟨⟨⟨hsc.le, hc.2⟩, ?_⟩, ?_⟩, hcT, ?_⟩
    · rw [hsame c hc']
      exact hl.1.2
    · intro r hr
      have hr' : r ∈ Set.Icc 0 (T + 1) :=
        ⟨hsk'.1.trans hr.1.1, hr.1.2.trans hT'⟩
      refine hl.2 ⟨⟨hsk.trans hr.1.1, hr.1.2⟩, ?_⟩
      rw [← hsame r hr']
      exact hr.2
    · rw [hsame c hc']
      exact hcv
  refine ⟨⟨hsk'.1, hsc.trans hcT, hy₀, c, hyContact⟩, ?_⟩
  rw [ttc_of_firstContact hyContact, ht]
  ring
