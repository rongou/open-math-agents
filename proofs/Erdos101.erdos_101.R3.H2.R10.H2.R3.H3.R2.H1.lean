import OMAReductions.R_Erdos101_erdos_101_R3_H2_R10_H2_R3_H3_R2

open scoped Classical

private lemma prune {α β : Type*} (r : α → β → Prop) (n k : ℕ)
    (S : Finset α) (F : Finset β) (hne : F.Nonempty)
    (budget : n * S.card ≤ k * F.card) :
    ∃ G ⊆ F, G.Nonempty ∧ ∀ p ∈ S,
      0 < (G.filter (r p)).card → n ≤ k * (G.filter (r p)).card := by
  classical
  by_cases good : ∀ p ∈ S, 0 < (F.filter (r p)).card → n ≤ k * (F.filter (r p)).card
  · exact ⟨F, Finset.Subset.rfl, hne, good⟩
  push_neg at good
  obtain ⟨p, hp, _, small⟩ := good
  let R := F.filter (fun b => ¬ r p b)
  have split : (F.filter (r p)).card + R.card = F.card :=
    Finset.card_filter_add_card_filter_not ..
  have points := Finset.card_erase_add_one hp
  rw [← points, Nat.mul_add, Nat.mul_one, ← split, Nat.mul_add] at budget
  have strict : n * (S.erase p).card < k * R.card := by omega
  have pos : 0 < R.card := by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at strict
  obtain ⟨G, hG, ne, deg⟩ := prune r n k (S.erase p) R
    (Finset.card_pos.mp pos) strict.le
  refine ⟨G, hG.trans (Finset.filter_subset ..), ne, ?_⟩
  intro q hq d
  by_cases eq : q = p
  · subst q
    obtain ⟨b, hb⟩ := Finset.card_pos.mp d
    obtain ⟨hbG, hpb⟩ := Finset.mem_filter.mp hb
    exact False.elim ((Finset.mem_filter.mp (hG hbG)).2 hpb)
  · exact deg q (Finset.mem_erase.mpr ⟨eq, hq⟩) d
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem hp

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R10_H2_R3_H3_R2.H1 := by
  classical
  intro T F k hT h
  have pos : 0 < F.card := by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz, Nat.ne_of_gt hT] at h
  exact prune (fun p L => p ∈ L) T.card k T F (Finset.card_pos.mp pos)
    (by simpa [pow_two] using h)
