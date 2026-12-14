import OMAStatements.S_arxiv_2012_02751
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_02751.main := by
  intro X _ _ hX A hA z hz
  by_contra hzS
  obtain ⟨C, ⟨hCn, hCc⟩, hCsub⟩ :=
    (closed_nhds_basis z).mem_iff.mp (isClosed_closure.isOpen_compl.mem_nhds hzS)
  have hB : IsClosed (A ∩ C) := by
    apply hX
    intro κ hκ _ f x hf hfx
    by_contra hxB
    have hxC : x ∈ C :=
      hCc.mem_of_tendsto hfx (Filter.Eventually.of_forall fun i => (hf i).2)
    have hxA : x ∉ A := fun h => hxB ⟨h, hxC⟩
    have hAne : A.Nonempty := ⟨f (Classical.arbitrary _), (hf _).1⟩
    obtain ⟨e, he⟩ := hA.exists_eq_range hAne
    have key : ∀ n, ∃ i0, ∀ i, i0 ≤ i → f i ≠ e n := by
      intro n
      have hne : x ≠ e n := by
        intro h
        apply hxA
        rw [h, he]
        exact Set.mem_range_self n
      have h1 := hfx.eventually (compl_singleton_mem_nhds hne)
      obtain ⟨i0, hi0⟩ := Filter.eventually_atTop.mp h1
      exact ⟨i0, fun i hi => hi0 i hi⟩
    choose i0 hi0 using key
    have hj : Filter.Tendsto
        (fun n : ℕ => (Finset.range (n + 1)).sup' ⟨0, by simp⟩ i0) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      have hb : f b ∈ Set.range e := he ▸ (hf b).1
      obtain ⟨m, hm⟩ := hb
      refine ⟨m, fun n hn => ?_⟩
      have h1 : i0 m ≤ (Finset.range (n + 1)).sup' ⟨0, by simp⟩ i0 :=
        Finset.le_sup' i0 (Finset.mem_range.mpr (by omega))
      have h2 : b < i0 m := by
        by_contra h
        exact hi0 m b (not_lt.mp h) hm.symm
      exact (h2.trans_le h1).le
    have hxs : x ∈ seqClosure A := ⟨_, fun n => (hf _).1, hfx.comp hj⟩
    have h3 : x ∈ closure (seqClosure A \ A) := subset_closure ⟨hxs, hxA⟩
    exact hCsub hxC h3
  have hzB : z ∈ closure (A ∩ C) := by
    rw [mem_closure_iff_nhds]
    intro t ht
    obtain ⟨y, hy1, hy2⟩ := mem_closure_iff_nhds.mp hz.1 (t ∩ C) (Filter.inter_mem ht hCn)
    exact ⟨y, hy1.1, hy2, hy1.2⟩
  rw [hB.closure_eq] at hzB
  exact hz.2 hzB.1
