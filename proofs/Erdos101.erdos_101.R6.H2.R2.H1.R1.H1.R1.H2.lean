import OMAReductions.R_Erdos101_erdos_101_R6_H2_R2_H1_R1_H1_R1

open Finset

private lemma large_cut {α : Type} [DecidableEq α] (U : Finset α) (E : Finset (α × α))
    (hU : E ⊆ U ×ˢ U) (hl : ∀ p ∈ E, p.1 ≠ p.2) :
    ∃ A : Finset α, E.card ≤ 4 * (E.filter (fun p => p.1 ∈ A ∧ p.2 ∉ A)).card := by
  classical
  obtain he | he := E.eq_empty_or_nonempty
  · simp [he]
  let r (p : α × α) (A : Finset α) := p.1 ∈ A ∧ p.2 ∉ A
  obtain ⟨A, _, hm⟩ := U.powerset.exists_max_image
    (fun A => (E.bipartiteBelow r A).card) U.powerset_nonempty
  have count (p : α × α) (hp : p ∈ E) :
      2 ^ (U.card - 2) ≤ (U.powerset.bipartiteAbove r p).card := by
    obtain ⟨ha, hb⟩ := mem_product.mp (hU hp)
    have hs : {p.1} ⊆ U.erase p.2 := singleton_subset_iff.mpr (mem_erase.mpr ⟨hl p hp, ha⟩)
    have hi : U.powerset.bipartiteAbove r p = Icc {p.1} (U.erase p.2) := by
      ext S
      simp only [mem_bipartiteAbove, mem_powerset, r, mem_Icc, singleton_subset_iff, subset_erase]
      tauto
    rw [hi, card_Icc_finset hs, card_erase_of_mem hb, card_singleton]
    exact le_of_eq (by congr 1 <;> omega)
  obtain ⟨p, hp⟩ := he
  obtain ⟨ha, hb⟩ := mem_product.mp (hU hp)
  have hn := one_lt_card.mpr ⟨_, ha, _, hb, hl p hp⟩
  have h := card_mul_le_card_mul r count hm
  rw [card_powerset] at h
  have hpow : 2 ^ U.card = 2 ^ (U.card - 2) * 4 := by
    conv_lhs => rw [show U.card = (U.card - 2) + 2 by omega, pow_add]
    rfl
  rw [hpow] at h
  refine ⟨A, ?_⟩
  change E.card ≤ 4 * (E.bipartiteBelow r A).card
  apply Nat.le_of_mul_le_mul_right (c := 2 ^ (U.card - 2)) _ (by positivity)
  simpa only [mul_assoc, mul_left_comm, mul_comm] using h

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R6_H2_R2_H1_R1_H1_R1.H2 := by
  intro α inst U E δ hδ hU hl hd
  classical
  obtain ⟨A, hA⟩ := large_cut U E hU hl
  let C := E.filter (fun p => p.1 ∈ A ∧ p.2 ∉ A)
  let edges (S : Finset α) := C.filter (fun p => p.1 ∈ S ∧ p.2 ∈ S)
  let t := δ * (U.card : ℝ)
  let score (S : Finset α) := ((edges S).card : ℝ) - t * S.card
  obtain ⟨S, hS, hmax⟩ := U.powerset.exists_max_image score U.powerset_nonempty
  have hfull : edges U = C := by
    apply filter_true_of_mem
    exact fun p hp => mem_product.mp (hU (mem_filter.mp hp).1)
  have hmass := hmax U (mem_powerset.mpr (Subset.rfl))
  dsimp only [score] at hmass
  rw [hfull] at hmass
  have hcut : (E.card : ℝ) ≤ 4 * C.card := by exact_mod_cast hA
  have ht : 0 ≤ t := by dsimp [t]; positivity
  refine ⟨edges S, (filter_subset ..).trans (filter_subset ..), ?_, ?_, ?_, ?_⟩
  · dsimp [t] at hmass
    nlinarith [mul_nonneg ht (Nat.cast_nonneg S.card : (0 : ℝ) ≤ S.card)]
  · apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
    obtain ⟨q, hq, he⟩ := mem_image.mp hb
    exact (mem_filter.mp (mem_filter.mp hq).1).2.2
      (he ▸ (mem_filter.mp (mem_filter.mp hp).1).2.1)
  all_goals
    intro a ha
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
  · have ha := (mem_filter.mp hp).2.1
    have hin := (mem_filter.mp (mem_filter.mp hp).1).2.1
    have he : edges (S.erase p.1) = (edges S).filter (fun q => ¬ q.1 = p.1) := by
      ext q
      simp only [edges, C, mem_filter, mem_erase]
      grind
    have hm := hmax (S.erase p.1) (mem_powerset.mpr ((erase_subset ..).trans (mem_powerset.mp hS)))
    dsimp only [score] at hm
    rw [he] at hm
    have hv : ((S.erase p.1).card : ℝ) + 1 = S.card := by exact_mod_cast card_erase_add_one ha
    have hc := (edges S).card_filter_add_card_filter_not (fun q => q.1 = p.1)
    push_cast at *
    exact le_of_not_gt (fun h => by
      have hsum := congrArg (Nat.cast : ℕ → ℝ) hc
      push_cast at hsum
      change t > _ at h
      nlinarith [congrArg (t * ·) hv])
  · have ha := (mem_filter.mp hp).2.2
    have hout := (mem_filter.mp (mem_filter.mp hp).1).2.2
    have he : edges (S.erase p.2) = (edges S).filter (fun q => ¬ q.2 = p.2) := by
      ext q
      simp only [edges, C, mem_filter, mem_erase]
      grind
    have hm := hmax (S.erase p.2) (mem_powerset.mpr ((erase_subset ..).trans (mem_powerset.mp hS)))
    dsimp only [score] at hm
    rw [he] at hm
    have hv : ((S.erase p.2).card : ℝ) + 1 = S.card := by exact_mod_cast card_erase_add_one ha
    have hc := (edges S).card_filter_add_card_filter_not (fun q => q.2 = p.2)
    have hsum := congrArg (Nat.cast : ℕ → ℝ) hc
    push_cast at hsum
    change t ≤ _
    nlinarith [congrArg (t * ·) hv]
