import OMAReductions.R_arxiv_1807_04826_R1
import Mathlib

theorem greedy_aux {α : Type*} (E : Finset (Finset α))
    (hE : ∀ F ⊆ E, F.Nonempty → ∃ e ∈ F, ∃ v ∈ e, ∀ f ∈ F, ¬ Disjoint e f → v ∈ f) :
    ∃ (T : Finset α) (M : Finset (Finset α)), (∀ e ∈ E, ∃ v ∈ T, v ∈ e) ∧
      (M ⊆ E ∧ Set.PairwiseDisjoint (M : Set (Finset α)) id) ∧ T.card ≤ M.card := by
  classical
  revert hE
  induction E using Finset.strongInduction with
  | H E ih =>
    intro hE
    rcases E.eq_empty_or_nonempty with rfl | hne
    · refine ⟨∅, ∅, ?_, ⟨Finset.empty_subset _, ?_⟩, le_refl _⟩
      · intro e he
        exact absurd he (Finset.notMem_empty e)
      · rw [Finset.coe_empty]
        exact Set.pairwiseDisjoint_empty
    · obtain ⟨e, heE, v, hve, hv⟩ := hE E (Finset.Subset.refl _) hne
      obtain ⟨E', hE'⟩ : ∃ E' : Finset (Finset α), ∀ f, f ∈ E' ↔ f ∈ E ∧ Disjoint e f :=
        ⟨E.filter (fun f => Disjoint e f), fun f => Finset.mem_filter⟩
      have heE' : e ∉ E' := by
        intro h
        have hd : Disjoint e e := ((hE' e).mp h).2
        rw [Finset.disjoint_self_iff_empty] at hd
        exact Finset.ne_empty_of_mem hve hd
      have hsub : E' ⊆ E := fun f hf => ((hE' f).mp hf).1
      have hss : E' ⊂ E := (Finset.ssubset_iff_of_subset hsub).mpr ⟨e, heE, heE'⟩
      obtain ⟨T', M', hT', ⟨hM'sub, hM'disj⟩, hcard⟩ :=
        ih E' hss (fun F hF hFne => hE F (hF.trans hsub) hFne)
      refine ⟨insert v T', insert e M', ?_, ⟨?_, ?_⟩, ?_⟩
      · intro f hf
        by_cases hdis : Disjoint e f
        · obtain ⟨w, hw, hwf⟩ := hT' f ((hE' f).mpr ⟨hf, hdis⟩)
          exact ⟨w, Finset.mem_insert_of_mem hw, hwf⟩
        · exact ⟨v, Finset.mem_insert_self _ _, hv f hf hdis⟩
      · exact Finset.insert_subset heE (hM'sub.trans hsub)
      · rw [Finset.coe_insert]
        refine hM'disj.insert ?_
        intro j hj _
        exact ((hE' j).mp (hM'sub (Finset.mem_coe.mp hj))).2
      · have hnot : e ∉ M' := fun h => heE' (hM'sub h)
        rw [Finset.card_insert_of_notMem hnot]
        have := Finset.card_insert_le v T'
        omega

theorem OMA.solution : OMA.R_arxiv_1807_04826_R1.H1 := by
  intro E hE
  exact greedy_aux E hE
