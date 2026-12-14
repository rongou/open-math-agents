import OMAStatements.S_mo_454325

namespace OMA.S_mo_454325

/-- Credit: idea from Nuno Hultberg, https://mathoverflow.net/a/456470 -/
lemma imp_closed {X : Type} (G : GTop X) (P : Set (Set X)) (hP : G.IsClosedSieve P)
    (E : Set X) (hE : E ∈ G.adm) :
    G.IsClosedSieve {W | W ∈ G.adm ∧ W ∩ E ∈ P} ∧ P ⊆ {W | W ∈ G.adm ∧ W ∩ E ∈ P} := by
  obtain ⟨h1, h2, h3⟩ := hP
  refine ⟨⟨fun W hW => hW.1, ?_, ?_⟩, ?_⟩
  · intro U hU W hW hWU
    exact ⟨hW, h2 _ hU.2 _ (G.inter_mem _ _ hW hE) (Set.inter_subset_inter_left _ hWU)⟩
  · intro U C hC hCS
    have hU := G.cov_mem _ _ hC
    refine ⟨hU, ?_⟩
    have hpb := G.cov_pullback U (U ∩ E) C hC (G.inter_mem _ _ hU hE) Set.inter_subset_left
    apply h3 _ _ hpb
    rintro _ ⟨W, hW, rfl⟩
    have := hCS hW
    refine h2 _ this.2 _ (G.inter_mem _ _ (G.inter_mem _ _ hU hE) this.1) ?_
    intro x hx
    exact ⟨hx.2, hx.1.2⟩
  · intro W hW
    exact ⟨h1 hW, h2 _ hW _ (G.inter_mem _ _ (h1 hW) hE) Set.inter_subset_left⟩

end OMA.S_mo_454325

open OMA.S_mo_454325 in
theorem OMA.solution : type_of% @OMA.S_mo_454325.main := by
  intro X G hfin S T hS hT hST
  obtain ⟨V, hVS, hVT⟩ := Set.not_subset.mp hST
  have hVadm : V ∈ G.adm := hS.1 hVS
  let Y : Set (Set (Set X)) := {Q | G.IsClosedSieve Q ∧ T ⊆ Q ∧ V ∉ Q}
  obtain ⟨P, -, hPmax⟩ := zorn_subset_nonempty Y (by
    intro c hcY hc hne
    refine ⟨⋃₀ c, ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · intro W hW
      obtain ⟨Q, hQ, hWQ⟩ := hW
      exact (hcY hQ).1.1 hWQ
    · intro U hU W hW hWU
      obtain ⟨Q, hQ, hUQ⟩ := hU
      exact ⟨Q, hQ, (hcY hQ).1.2.1 U hUQ W hW hWU⟩
    · intro U C hC hCS
      have hCf := hfin U C hC
      obtain ⟨Q, hQ, hsub⟩ := DirectedOn.exists_mem_subset_of_finset_subset_biUnion
        (f := id) hne hc.directedOn (s := hCf.toFinset) (by
          intro W hW
          rw [Set.Finite.coe_toFinset] at hW
          obtain ⟨Q, hQ, hWQ⟩ := hCS hW
          exact Set.mem_biUnion hQ hWQ)
      rw [Set.Finite.coe_toFinset] at hsub
      exact ⟨Q, hQ, (hcY hQ).1.2.2 U C hC hsub⟩
    · obtain ⟨Q, hQ⟩ := hne
      exact (hcY hQ).2.1.trans (Set.subset_sUnion_of_mem hQ)
    · rintro ⟨Q, hQ, hVQ⟩
      exact (hcY hQ).2.2 hVQ) T ⟨hT, le_rfl, hVT⟩
  obtain ⟨⟨hPc, hTP, hVP⟩, hmax⟩ := hPmax
  have keyA : ∀ E ∈ G.adm, ∀ W, W ∈ G.adm → W ∩ E ∈ P → W ∉ P → V ∩ E ∈ P := by
    intro E hE W hW hWE hWP
    obtain ⟨hc, hsub⟩ := imp_closed G P hPc E hE
    by_contra hVE
    have hmem : {W | W ∈ G.adm ∧ W ∩ E ∈ P} ∈ Y :=
      ⟨hc, hTP.trans hsub, fun h => hVE h.2⟩
    exact hWP (hmax hmem hsub ⟨hW, hWE⟩)
  refine ⟨G.adm \ P, ⟨Set.diff_subset, ⟨V, hVadm, hVP⟩, ?_, ?_, ?_⟩, ⟨V, hVS, hVadm, hVP⟩, ?_⟩
  · intro U hU W hW hUW
    refine ⟨hW, fun hWP => ?_⟩
    exact hU.2 (hPc.2.1 W hWP U hU.1 hUW)
  · intro U hU W hW
    refine ⟨G.inter_mem _ _ hU.1 hW.1, fun hUWP => ?_⟩
    have h1 := keyA U hU.1 W hW.1 (by rw [Set.inter_comm]; exact hUWP) hW.2
    have h2 := keyA V hVadm U hU.1 (by rw [Set.inter_comm]; exact h1) hU.2
    rw [Set.inter_self] at h2
    exact hVP h2
  · intro U C hU hC
    by_contra hno
    exact hU.2 (hPc.2.2 U C hC fun W hW => by
      by_contra hWP
      exact hno ⟨W, hW, G.cov_sub U C hC hW, hWP⟩)
  · rw [Set.disjoint_left]
    intro W hW hWT
    exact hW.2 (hTP hWT)
