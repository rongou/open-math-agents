import OMAReductions.R_mo_420992_R1

-- Credit: @bigdegenenergy for the Frattini reduction.

private theorem normal_le_frattini_of_minimal {G : Type} [Group G]
    (h : OMA.S_mo_420992.MinimalNonsolvable G) (N : Subgroup G) [N.Normal]
    (hN : N ≠ ⊤) : N ≤ frattini G := by
  classical
  unfold frattini Order.radical
  simp only [le_iInf_iff]
  intro M hM
  by_contra hNM
  have hsup : M ⊔ N = ⊤ := by
    apply (hM.ne_iff_eq_top le_sup_left).mp
    intro heq
    exact hNM (heq ▸ le_sup_right)
  let p := QuotientGroup.mk' N
  have hpN : N.map p = ⊥ :=
    (Subgroup.map_eq_bot_iff (f := p) N).2 (QuotientGroup.ker_mk' N).ge
  have hpM : M.map p = ⊤ := by
    simpa only [Subgroup.map_sup, hpN, sup_bot_eq,
      Subgroup.map_top_of_surjective p (QuotientGroup.mk'_surjective N)]
      using congrArg (Subgroup.map p) hsup
  letI : Group.IsSolvable M := h.2 M hM.ne_top
  have hQ : Group.IsSolvable (G ⧸ N) := by
    apply Group.isSolvable_of_surjective (f := p.domRestrict M)
    apply MonoidHom.range_eq_top.mp
    rw [MonoidHom.domRestrict_range, hpM]
  exact h.1 ((Group.isSolvable_iff_subgroup_quotient N).mpr ⟨h.2 N hN, hQ⟩)

theorem OMA.solution : OMA.R_mo_420992_R1.H1 := by
  intro G _ _
  classical
  let π := QuotientGroup.mk' (frattini G)
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective _
  have hπker : π.ker = frattini G := QuotientGroup.ker_mk' _
  letI : Group.IsNilpotent (frattini G) := frattini_nilpotent
  have hΦ : Group.IsSolvable (frattini G) := inferInstance
  change OMA.S_mo_420992.MinimalNonsolvable G ↔
    IsSimpleGroup (G ⧸ frattini G) ∧ OMA.S_mo_420992.MinimalNonsolvable (G ⧸ frattini G)
  constructor
  · intro h
    have hn : ¬ Group.IsSolvable (G ⧸ frattini G) := fun hQ =>
      h.1 ((Group.isSolvable_iff_subgroup_quotient (frattini G)).mpr ⟨hΦ, hQ⟩)
    have hproper (K : Subgroup (G ⧸ frattini G)) (hK : K ≠ ⊤) : K.comap π ≠ ⊤ := by
      intro heq
      apply hK
      rw [← Subgroup.map_comap_eq_self_of_surjective hπ K, heq,
        Subgroup.map_top_of_surjective π hπ]
    refine ⟨?_, ⟨hn, ?_⟩⟩
    · have hnt : Nontrivial (G ⧸ frattini G) := by
        apply not_subsingleton_iff_nontrivial.mp
        intro hs
        exact hn (by letI := hs; infer_instance)
      refine { toNontrivial := hnt, eq_bot_or_eq_top_of_normal := ?_ }
      intro K hKnormal
      by_cases hK : K = ⊤
      · exact Or.inr hK
      · left
        letI : (K.comap π).Normal := hKnormal.comap π
        have hle := normal_le_frattini_of_minimal h (K.comap π) (hproper K hK)
        rw [← Subgroup.map_comap_eq_self_of_surjective hπ K, Subgroup.map_eq_bot_iff, hπker]
        exact hle
    · intro K hK
      letI : Group.IsSolvable (K.comap π) := h.2 _ (hproper K hK)
      let f := π.domRestrict (K.comap π)
      have hrange : f.range = K := by
        rw [show f.range = (K.comap π).map π from MonoidHom.domRestrict_range _ _,
          Subgroup.map_comap_eq_self_of_surjective hπ]
      rw [← hrange]
      exact Group.isSolvable_of_surjective f.rangeRestrict_surjective
  · rintro ⟨_, hn, hproper⟩
    refine ⟨fun h => hn ((Group.isSolvable_iff_subgroup_quotient (frattini G)).mp h).2, ?_⟩
    intro H hH
    have hmap : H.map π ≠ ⊤ := by
      intro heq
      apply hH
      apply frattini_nongenerating
      rw [← hπker, ← Subgroup.comap_map_eq, heq, Subgroup.comap_top]
    let f := π.domRestrict H
    letI : Group.IsSolvable f.range := by
      rw [show f.range = H.map π from MonoidHom.domRestrict_range _ _]
      exact hproper _ hmap
    let K := (frattini G).subgroupOf H
    let j : K →* frattini G := (H.subtype.comp K.subtype).codRestrict _ fun x => x.property
    letI : Group.IsSolvable K := Group.isSolvable_of_isSolvable_injective (f := j)
      (by
        intro x y h
        apply Subtype.ext
        apply Subtype.ext
        exact congrArg (fun z : frattini G => (z : G)) h)
    apply Group.isSolvable_of_ker_le_range K.subtype f.rangeRestrict
    rw [Subgroup.range_subtype, MonoidHom.ker_rangeRestrict]
    change (π.domRestrict H).ker ≤ (frattini G).subgroupOf H
    rw [MonoidHom.ker_domRestrict, hπker]
