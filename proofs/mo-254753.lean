import OMAStatements.S_mo_254753

open OMA.S_mo_254753 Finset

private theorem avoid_card {n : ℕ} (H : Graph n) (j : ℕ) (F : Graph n)
    (ws : List (Graph n)) :
    avoid H j F ws = (((H \ F).powersetCard j).filter
      (fun G => ∀ W ∈ ws, ¬ Disjoint G W)).card := by
  classical
  induction ws generalizing F with
  | nil => simp [avoid]
  | cons W ws ih =>
    rw [avoid, ih, ih]
    let S := ((H \ F).powersetCard j).filter (fun G => ∀ V ∈ ws, ¬ Disjoint G V)
    have h1 : ((H \ (F ∪ W)).powersetCard j).filter
        (fun G => ∀ V ∈ ws, ¬ Disjoint G V) = S.filter (fun G => Disjoint G W) := by
      ext G
      simp only [S, mem_filter, mem_powersetCard, subset_sdiff, Finset.disjoint_union_right]
      tauto
    have h2 : ((H \ F).powersetCard j).filter
        (fun G => ∀ V ∈ W :: ws, ¬ Disjoint G V) = S.filter (fun G => ¬ Disjoint G W) := by
      ext G
      simp only [S, mem_filter, List.mem_cons, forall_eq_or_imp]
      tauto
    rw [h1, h2]
    change (S.card : ℤ) - _ = _
    have h := card_filter_add_card_filter_not (s := S) (fun G => Disjoint G W)
    omega

private theorem cut_mono {n : ℕ} {G H : Graph n} (h : G ⊆ H)
    (A : Finset (Fin n)) : cut G A ⊆ cut H A := by
  intro e he
  simp only [cut, mem_filter] at he ⊢
  exact ⟨h he.1, he.2⟩

private theorem atLeast_iff {n : ℕ} {G H : Graph n} (h : G ⊆ H) (k : ℕ) :
    atLeast G k ↔ ∀ W ∈ forbidden H k, ¬ Disjoint G W := by
  classical
  constructor
  · intro hk W hW hd
    simp only [forbidden, mem_biUnion, mem_image, mem_filter, mem_powerset] at hW
    obtain ⟨A, hA, B, ⟨hB, hb⟩, rfl⟩ := hW
    have hs : cut G A ⊆ B := by
      intro e he
      by_contra hn
      exact (Finset.disjoint_left.mp hd) (mem_filter.mp he).1
        (mem_sdiff.mpr ⟨cut_mono h A he, hn⟩)
    exact (not_lt_of_ge ((hk A hA).trans (card_le_card hs))) hb
  · intro hk A hA
    by_contra hn
    have hW : cut H A \ cut G A ∈ forbidden H k := by
      simp only [forbidden, mem_biUnion, mem_image, mem_filter, mem_powerset]
      exact ⟨A, hA, cut G A, ⟨cut_mono h A, Nat.lt_of_not_ge hn⟩, rfl⟩
    apply hk _ hW
    apply Finset.disjoint_left.mpr
    intro e he hmem
    obtain ⟨hc, hn⟩ := mem_sdiff.mp hmem
    exact hn (mem_filter.mpr ⟨he, (mem_filter.mp hc).2⟩)

private theorem count_eq {n : ℕ} (H : Graph n) (k j : ℕ) :
    countAt H k j = (((levelGraphs H k).filter fun G => G.card = j).card : ℤ) := by
  classical
  let S := (H.powersetCard j).filter (fun G => atLeast G k)
  let T := (H.powersetCard j).filter (fun G => atLeast G (k+1))
  have ht (l : ℕ) : ((H \ ∅).powersetCard j).filter
      (fun G => ∀ W ∈ (forbidden H l).toList, ¬ Disjoint G W) =
      (H.powersetCard j).filter (fun G => atLeast G l) := by
    ext G
    simp only [sdiff_empty, mem_filter, mem_powersetCard, mem_toList]
    exact and_congr_right fun hg => (atLeast_iff hg.1 l).symm
  unfold countAt
  rw [avoid_card, avoid_card, ht, ht]
  change (S.card : ℤ) - (T.card : ℤ) = _
  have hT : T ⊆ S := by
    intro G hG
    simp only [T, S, mem_filter] at hG ⊢
    exact ⟨hG.1, fun A hA => (Nat.le_succ k).trans (hG.2 A hA)⟩
  have he : S \ T = (levelGraphs H k).filter (fun G => G.card = j) := by
    ext G
    simp only [S, T, levelGraphs, mem_sdiff, mem_filter, mem_powersetCard, mem_powerset]
    tauto
  rw [← he, card_sdiff_of_subset hT]
  have hle := card_le_card hT
  omega

theorem OMA.solution : type_of% @OMA.S_mo_254753.main := by
  classical
  intro n hn H k
  refine ⟨count_eq H k, ?_⟩
  intro p hp hp' hpos
  have hm (G : Graph n) (hG : G ∈ levelGraphs H k) : G.card ∈ range (H.card+1) := by
    apply mem_range.mpr
    have hs : G ⊆ H := mem_powerset.mp (mem_filter.mp hG).1
    exact Nat.lt_succ_of_le (card_le_card hs)
  have hs (f : ℕ → ℝ) :
      ∑ G ∈ levelGraphs H k, f G.card =
      ∑ j ∈ range (H.card+1), (countAt H k j : ℝ) * f j := by
    rw [← sum_fiberwise_of_maps_to' hm f]
    apply sum_congr rfl
    intro j hj
    rw [sum_const, nsmul_eq_mul, count_eq]
    push_cast
    rfl
  have h1 := hs (fun j => p^j * (1-p)^(H.card-j))
  have h2 := hs (fun j => (j : ℝ) * (p^j * (1-p)^(H.card-j)))
  change (∑ G ∈ levelGraphs H k, (G.card : ℝ) * (p^G.card * (1-p)^(H.card-G.card))) /
      (∑ G ∈ levelGraphs H k, p^G.card * (1-p)^(H.card-G.card)) = _
  rw [h1, h2]
  congr 1 <;> apply sum_congr rfl <;> intro j hj <;> unfold massAt <;> ring
