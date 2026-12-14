import OMAStatements.S_mo_384536

open MeasureTheory Set
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_384536.main := by
  intro X Y _ _ _ _ _ _ _ μ _ f g _ _
  simp only
  refine ⟨fun hK => ⟨?_, ?_⟩, fun δ hδ hno => ⟨?_, ?_⟩⟩
  · apply le_antisymm
    · apply ENNReal.le_of_forall_pos_le_add
      intro ε hε _
      apply sInf_le
      refine ⟨?_, fun K _ x _ => le_trans (le_iSup (fun x => edist (f x) (g x)) x) le_self_add⟩
      exact lt_of_lt_of_le (by exact_mod_cast hε) le_add_self
    · apply le_sInf
      rintro δ ⟨hδ, hall⟩
      apply iSup_le
      intro x
      obtain ⟨K, hKc, hf, hg, hm⟩ := hK δ hδ
      have hc : IsClosed K := hKc.isClosed
      refine hall (K ∪ {x}) ⟨hKc.union isCompact_singleton,
        hf.union_of_isClosed (continuousOn_singleton _ _) hc isClosed_singleton,
        hg.union_of_isClosed (continuousOn_singleton _ _) hc isClosed_singleton, ?_⟩ x (by simp)
      exact lt_of_le_of_lt (measure_mono (compl_subset_compl.mpr subset_union_left)) hm
  · congr 1
    ext δ
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨hδ, K, ⟨_, _, _, hm⟩, hD⟩
      refine ⟨hδ, lt_of_le_of_lt (measure_mono ?_) hm⟩
      intro x hx hxK
      exact absurd (hD x hxK) (not_le.mpr hx)
    · rintro ⟨hδ, hS⟩
      set S := {x | δ < edist (f x) (g x)}
      have hSne : μ S ≠ ⊤ := ne_top_of_lt hS
      obtain ⟨K, hKc, hf, hg, hm⟩ := hK (δ - μ S) (tsub_pos_of_lt hS)
      refine ⟨hδ, K ∩ {x | edist (f x) (g x) ≤ δ}, ⟨?_, hf.mono inter_subset_left,
        hg.mono inter_subset_left, ?_⟩, fun x hx => hx.2⟩
      · have : IsClosed (K ∩ (fun x => edist (f x) (g x)) ⁻¹' Iic δ) :=
          (continuous_edist.comp_continuousOn (hf.prodMk hg)).preimage_isClosed_of_isClosed hKc.isClosed isClosed_Iic
        exact hKc.of_isClosed_subset this inter_subset_left
      · have hsub : (K ∩ {x | edist (f x) (g x) ≤ δ})ᶜ ⊆ Kᶜ ∪ S := by
          intro x hx
          simp only [compl_inter, mem_union, mem_compl_iff, mem_ofPred_eq, not_le] at hx
          exact hx
        calc μ (K ∩ {x | edist (f x) (g x) ≤ δ})ᶜ ≤ μ (Kᶜ ∪ S) := measure_mono hsub
          _ ≤ μ Kᶜ + μ S := measure_union_le _ _
          _ < (δ - μ S) + μ S := ENNReal.add_lt_add_right hSne hm
          _ = δ := tsub_add_cancel_of_le hS.le
  · apply le_antisymm _ (zero_le)
    apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _
    rw [zero_add]
    apply sInf_le_of_le (b := min δ ε)
    · refine ⟨lt_min hδ (by exact_mod_cast hε), fun K ⟨h1, h2, h3, h4⟩ => ?_⟩
      exact absurd ⟨K, h1, h2, h3, lt_of_lt_of_le h4 (min_le_left _ _)⟩ hno
    · exact min_le_right _ _
  · apply le_sInf
    rintro δ' ⟨_, K, ⟨h1, h2, h3, h4⟩, _⟩
    by_contra hlt
    push Not at hlt
    exact hno ⟨K, h1, h2, h3, lt_of_lt_of_le h4 hlt.le⟩
