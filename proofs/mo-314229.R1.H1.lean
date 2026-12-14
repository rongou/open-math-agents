import OMAReductions.R_mo_314229_R1

open OMA.S_mo_314229 Finset in
theorem OMA.solution : OMA.R_mo_314229_R1.H1 := by
  intro s A x y r hs bounds sep area
  let c k := Ico (x k) (x k + wd k (r k)) ×ˢ Ico (y k) (y k + ht k (r k))
  have disj : (A : Set ℕ).PairwiseDisjoint c := fun k hk l hl hne => disjoint_left.2 fun ⟨i, j⟩ h1 h2 => by
    simp [c] at h1 h2
    rcases sep k hk l hl hne with h | h | h | h <;> omega
  have covers : A.biUnion c = range s ×ˢ range s := by
    refine eq_of_subset_of_card_le (fun ⟨i, j⟩ h => ?_) ?_
    · obtain ⟨k, hk, h⟩ := mem_biUnion.1 h
      have := bounds k hk
      simp [c] at h ⊢
      omega
    · rw [card_biUnion disj, card_product, card_range, ← area]
      exact (sum_congr rfl fun k _ => by cases h : r k <;> simp [c, wd, ht, h, Nat.mul_comm]).ge
  refine ⟨s, hs, x, y, r, bounds, fun i hi j hj => ?_⟩
  obtain ⟨k, hk, h⟩ := mem_biUnion.1 (covers ▸ mem_product.2 ⟨mem_range.2 hi, mem_range.2 hj⟩ : (i, j) ∈ A.biUnion c)
  refine ⟨k, ⟨hk, by simpa [c, and_assoc] using h⟩, fun l ⟨hl, hm⟩ => by_contra fun hne => disjoint_left.1 (disj hl hk hne) (by simp [c]; omega) h⟩
