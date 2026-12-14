import OMAStatements.S_arxiv_1812_09396
open Finset
-- Credit: @Oceanswave

/-! Deleting a universal vertex decreases the tuple domination number and multiplicity by one. -/

open scoped Classical
open OMA.S_arxiv_1812_09396 (hits tupleDominates remaining tupleNumber)

theorem OMA.solution : type_of% @OMA.S_arxiv_1812_09396.main := by
  intro V _ G u k hu hk ⟨D0, hD0⟩
  have hhit : ∀ {D : Finset V} {v w : V}, w ∈ hits G D v ↔ w ∈ D ∧ (w = v ∨ G.Adj w v) :=
    fun {_ _ _} => by simp only [hits, mem_filter]
  have hrem : ∀ {v : V}, v ∈ remaining u ↔ v ≠ u := fun {_} => by
    simp only [remaining, mem_erase, mem_univ, and_true]
  have hdown : ∀ D : Finset V, tupleDominates G univ k D →
      ∃ D' : Finset V, tupleDominates G (remaining u) (k - 1) D' ∧ D'.card + 1 = D.card := by
    intro D ⟨_, hcard, hdom⟩
    obtain ⟨x, hxD, hxu⟩ : ∃ x ∈ D, u ∈ D → x = u := by
      by_cases huD : u ∈ D
      · exact ⟨u, huD, fun _ => rfl⟩
      · obtain ⟨x, hx⟩ := card_pos.1 (by omega : 0 < D.card)
        exact ⟨x, hx, fun h => (huD h).elim⟩
    refine ⟨D.erase x, ⟨fun v hv => ?_, ?_, fun v _ => ?_⟩, ?_⟩
    · have hv' := mem_erase.1 hv
      exact hrem.2 fun h => by subst h; exact hv'.1 (hxu hv'.2).symm
    · rw [card_erase_of_mem hxD]; omega
    · have hsub : hits G D v ⊆ insert x (hits G (D.erase x) v) := by
        intro w hw; obtain ⟨hwD, hwv⟩ := hhit.1 hw
        by_cases hwx : w = x
        · exact mem_insert.2 (Or.inl hwx)
        · exact mem_insert.2 (Or.inr (hhit.2 ⟨mem_erase.2 ⟨hwx, hwD⟩, hwv⟩))
      have hle := (card_le_card hsub).trans (card_insert_le _ _)
      have := hdom v (mem_univ v); omega
    · have := card_erase_of_mem hxD; omega
  have hup : ∀ D' : Finset V, tupleDominates G (remaining u) (k - 1) D' →
      tupleDominates G univ k (insert u D') ∧ (insert u D').card = D'.card + 1 := by
    intro D' ⟨hsub, hcard, hdom⟩
    have huD' : u ∉ D' := fun h => hrem.1 (hsub h) rfl
    have hci : (insert u D').card = D'.card + 1 := card_insert_of_notMem huD'
    refine ⟨⟨subset_univ _, by omega, fun v _ => ?_⟩, hci⟩
    by_cases hvu : v = u
    · subst v
      have heq : hits G (insert u D') u = insert u D' := by
        ext w; simp only [hhit, and_iff_left_iff_imp]
        intro _; exact (hu w).elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)
      rw [heq]; omega
    · have hsub' : insert u (hits G D' v) ⊆ hits G (insert u D') v := by
        intro w hw; rcases mem_insert.1 hw with rfl | hw'
        · exact hhit.2 ⟨mem_insert.2 (Or.inl rfl), hu v⟩
        · obtain ⟨hwD', hwv⟩ := hhit.1 hw'
          exact hhit.2 ⟨mem_insert.2 (Or.inr hwD'), hwv⟩
      have hunot : u ∉ hits G D' v := fun h => huD' (hhit.1 h).1
      have hle := card_le_card hsub'; rw [card_insert_of_notMem hunot] at hle
      have := hdom v (hrem.2 hvu); omega
  obtain ⟨D1, hD1, hc1⟩ := csInf_mem (⟨D0.card, D0, hD0, rfl⟩ :
    {n | ∃ D : Finset V, tupleDominates G univ k D ∧ D.card = n}.Nonempty)
  obtain ⟨D1', hD1', hc1'⟩ := hdown D1 hD1
  obtain ⟨D2, hD2, hc2⟩ := csInf_mem (⟨D1'.card, D1', hD1', rfl⟩ :
    {n | ∃ D' : Finset V, tupleDominates G (remaining u) (k - 1) D' ∧ D'.card = n}.Nonempty)
  obtain ⟨hD2up, hc2up⟩ := hup D2 hD2
  have hle1 : tupleNumber G (remaining u) (k - 1) ≤ D1'.card := csInf_le' ⟨D1', hD1', rfl⟩
  have hle2 : tupleNumber G univ k ≤ (insert u D2).card :=
    csInf_le' ⟨insert u D2, hD2up, rfl⟩
  change D1.card = tupleNumber G univ k at hc1
  change D2.card = tupleNumber G (remaining u) (k - 1) at hc2; omega
