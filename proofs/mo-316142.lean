import OMAStatements.S_mo_316142

-- Credit: @XZZXUX (shorter disproof at n = 4)
-- For A = {0, 1, 2, 5} modulo 11 the bound is 11, but no permutation
-- has weighted sum zero. This also refutes the restriction to n ≥ 3.
-- To see the three-term case, give the omitted entry weight 0 and add
-- 1 to all four weights. Then S₄(A) = 8 + S₃(A), so 3 is missing from S₃(A).
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_316142.main) := by
  intro h
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let A : Finset (ZMod 11) := {0, 1, 2, 5}
  have le := h 4 (by decide) (ZMod 11)
    (Or.inr (by rw [ZMod.ringChar_zmod_n]; decide)) A (by decide)
  rw [ZMod.ringChar_zmod_n] at le
  change 11 ≤ _ at le
  nth_rw 1 [← Nat.card_zmod 11] at le
  rw [← Set.ncard_univ] at le
  obtain ⟨f, hf, ha, he⟩ := (Set.eq_of_subset_of_ncard_le
    (Set.subset_univ _) le).symm.subset (Set.mem_univ 0)
  have miss : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ∀ w ∈ A,
      x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
      x + (2 * y + (3 * z + 4 * w)) ≠ 0 := by decide +kernel
  apply miss _ (ha 0) _ (ha 1) _ (ha 2) _ (ha 3) <;> try exact hf.ne (by decide)
  norm_num [Fin.sum_univ_succ] at he
  exact he.symm
