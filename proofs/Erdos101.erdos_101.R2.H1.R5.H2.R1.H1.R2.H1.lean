import OMAReductions.R_Erdos101_erdos_101_R2_H1_R5_H2_R1_H1_R2

/-! Pruning sparse coordinate fibers while bounding the number of deleted triples. -/

open scoped Classical

private lemma prune {A L : Type} [DecidableEq A] [DecidableEq L]
    (hit : L → A → Prop) (d : ℝ) (hd : 0 ≤ d)
    (S : Finset L) (E : Finset A) :
    ∃ T ⊆ E, (E.card : ℝ) ≤ T.card + d * S.card ∧
      ∀ l ∈ S, ∀ e ∈ T, hit l e → d ≤ ((T.filter (hit l)).card : ℝ) := by
  classical
  by_cases good : ∀ l ∈ S, ∀ e ∈ E, hit l e → d ≤ ((E.filter (hit l)).card : ℝ)
  · exact ⟨E, Finset.Subset.rfl, by nlinarith [mul_nonneg hd (Nat.cast_nonneg S.card : (0 : ℝ) ≤ _)], good⟩
  push Not at good
  obtain ⟨l, hl, _, _, _, small⟩ := good
  let R := E.filter fun e => ¬ hit l e
  obtain ⟨T, hT, bound, degrees⟩ := prune hit d hd (S.erase l) R
  refine ⟨T, hT.trans (Finset.filter_subset _ _), ?_, ?_⟩
  · have partition : (E.filter (hit l)).card + R.card = E.card :=
      Finset.card_filter_add_card_filter_not (s := E) (hit l)
    have count : (S.erase l).card + 1 = S.card := Finset.card_erase_add_one hl
    have count' : ((S.erase l).card : ℝ) + 1 = S.card := by exact_mod_cast count
    have partition' : ((E.filter (hit l)).card : ℝ) + R.card = E.card := by exact_mod_cast partition
    rw [← count']
    linarith
  · intro k hk e he hke
    by_cases eq : k = l
    · subst k
      exact False.elim ((Finset.mem_filter.mp (hT he)).2 hke)
    · exact degrees k (Finset.mem_erase.mpr ⟨eq, hk⟩) e he hke
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem hl

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R5_H2_R1_H1_R2.H1 := by
  classical
  intro V _ _ E δ hδ hE
  let P : Finset ((V × V × V) → V) := {Prod.fst, fun e => e.2.1, fun e => e.2.2}
  let S := P ×ˢ (Finset.univ : Finset V)
  let d := δ / 6 * Fintype.card V
  obtain ⟨T, hT, bound, degrees⟩ := prune
    (fun (l : ((V × V × V) → V) × V) e => l.1 e = l.2) d (by dsimp [d]; positivity) S E
  refine ⟨T, hT, ?_, ?_⟩
  · have hp : P.card ≤ 3 := by
      dsimp [P]
      apply (Finset.card_insert_le ..).trans
      have h : ({fun e : V × V × V => e.2.1, fun e => e.2.2} : Finset ((V × V × V) → V)).card ≤ 2 := Finset.card_le_two
      omega
    have hs : S.card ≤ 3 * Fintype.card V := by
      simpa [S] using Nat.mul_le_mul_right (Fintype.card V) hp
    have hs' : (S.card : ℝ) ≤ 3 * Fintype.card V := by exact_mod_cast hs
    have hd : 0 ≤ d := by dsimp [d]; positivity
    have cost := mul_le_mul_of_nonneg_left hs' hd
    dsimp only [d] at cost bound
    nlinarith
  · intro p hp e he
    apply le_trans (degrees (p, p e) (Finset.mem_product.mpr ⟨hp, Finset.mem_univ _⟩) e he rfl)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro f hf
    simp only [Finset.mem_filter] at hf ⊢
    exact hf
