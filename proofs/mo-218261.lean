import OMAStatements.S_mo_218261
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_218261.main := fun X _ _ => by
  classical
  refine ⟨fun ⟨_, _⟩ => ?_, fun ⟨f, hc, _, _, hl⟩ => ?_⟩
  · let K := CompactExhaustion.choice X
    choose f hone hzero hc hb using fun n => exists_continuous_one_zero_of_isCompact (K.isCompact n) (isOpen_interior (s := K (n+1))).isClosed_compl (Set.disjoint_compl_right_iff_subset.2 (K.subset_interior_succ n))
    refine ⟨f, hc, hb, fun x => monotone_nat_of_le_succ fun n => ?_, fun x => ?_⟩
    · by_cases hx : x ∈ K (n+1)
      · simpa only [hone (n+1) hx, Pi.one_apply] using (hb n x).2
      · rw [hzero n fun h => hx (interior_subset h)]; exact (hb _ x).1
    · obtain ⟨k, hk⟩ := K.exists_mem x
      exact tendsto_const_nhds.congr' (Filter.eventually_atTop.2 ⟨k, fun n hn => (hone n (K.subset hn hk)).symm⟩)
  have hp x : ∃ n, 0 < f n x := ((hl x).eventually (lt_mem_nhds one_pos)).exists
  have : WeaklyLocallyCompactSpace X := ⟨fun x => let ⟨n, hn⟩ := hp x; ⟨_, hc n, Filter.mem_of_superset ((isOpen_lt continuous_const (f n).continuous).mem_nhds hn) fun z hz => subset_tsupport _ hz.ne'⟩⟩
  exact ⟨inferInstance, ⟨⟨_, hc, Set.iUnion_eq_univ_iff.2 fun x => let ⟨n, hn⟩ := hp x; ⟨n, subset_tsupport _ hn.ne'⟩⟩⟩⟩
