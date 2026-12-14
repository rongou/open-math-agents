import OMAReductions.R_arxiv_2501_09455_R1

/-!
# Proof of H1 for arXiv:2501.09455 (Conjecture 4.2 of Agostini, Medini, and Zdomskyy)

Credit: @bigdegenenergy

We prove the special case `H1` of Conjecture 4.2: every separable metrizable topological group `G`
in `Type` with no isolated points that is either completely metrizable or has a nontrivial identity
path-component contains a topological copy of the Cantor space `ℕ → Bool`.
-/

open TopologicalSpace

theorem OMA.solution : OMA.R_arxiv_2501_09455_R1.H1 := by
  intro G _ _ _ _ _ hNoIso hSpec
  rcases hSpec with hComp | hPath
  · let := upgradeIsCompletelyMetrizable G
    have hPre : Preperfect (Set.univ : Set G) := by
      rw [preperfect_iff_nhds]
      intro x _ U hU
      obtain ⟨V, hVU, hVopen, hxV⟩ := mem_nhds_iff.mp hU
      by_contra hnone
      have hVeq : V = {x} := by
        ext y
        constructor
        · intro hyV
          by_contra hyx
          exact hnone ⟨y, ⟨hVU hyV, Set.mem_univ y⟩, hyx⟩
        · rintro rfl
          exact hxV
      exact hNoIso x (hVeq ▸ hVopen)
    have hPerf : Perfect (Set.univ : Set G) := ⟨isClosed_univ, hPre⟩
    obtain ⟨f, _, hf_cont, hf_inj⟩ := hPerf.exists_nat_bool_injection ⟨1, Set.mem_univ 1⟩
    exact ⟨f, (hf_cont.isClosedEmbedding hf_inj).isEmbedding⟩
  · obtain ⟨x, hx, y, hy, hxy⟩ := hPath
    have hne1 : x ≠ (1 : G) ∨ y ≠ (1 : G) := by
      by_cases hx1 : x = 1
      · right
        intro hy1
        exact hxy (hx1.trans hy1.symm)
      · left
        exact hx1
    obtain ⟨g, hg_mem, hg_ne⟩ : ∃ g : G, g ∈ pathComponent (1 : G) ∧ g ≠ 1 := by
      rcases hne1 with hx1 | hy1
      · exact ⟨x, hx, hx1⟩
      · exact ⟨y, hy, hy1⟩
    obtain ⟨γ⟩ := mem_pathComponent_iff.mp hg_mem
    let : MetricSpace G := metrizableSpaceMetric G
    let K : Set G := Set.range γ
    have hK_compact : IsCompact K := isCompact_range γ.continuous
    have : CompleteSpace K := hK_compact.isComplete.completeSpace_coe
    have : PreconnectedSpace K :=
      isPreconnected_iff_preconnectedSpace.mp (isPreconnected_range γ.continuous)
    have h1K : (1 : G) ∈ K := ⟨0, γ.source⟩
    have hgK : g ∈ K := ⟨1, γ.target⟩
    have hK_nontriv : (Set.univ : Set K).Nontrivial := by
      refine ⟨⟨1, h1K⟩, Set.mem_univ _, ⟨g, hgK⟩, Set.mem_univ _, ?_⟩
      intro hEq
      exact hg_ne.symm (congrArg Subtype.val hEq)
    have hK_perf : Perfect (Set.univ : Set K) :=
      ⟨isClosed_univ, isPreconnected_univ.preperfect_of_nontrivial hK_nontriv⟩
    obtain ⟨f₀, _, hf₀_cont, hf₀_inj⟩ :=
      hK_perf.exists_nat_bool_injection ⟨⟨1, h1K⟩, Set.mem_univ _⟩
    let f : (ℕ → Bool) → G := Subtype.val ∘ f₀
    have hf_cont : Continuous f := continuous_subtype_val.comp hf₀_cont
    have hf_inj : Function.Injective f := Subtype.val_injective.comp hf₀_inj
    exact ⟨f, (hf_cont.isClosedEmbedding hf_inj).isEmbedding⟩
