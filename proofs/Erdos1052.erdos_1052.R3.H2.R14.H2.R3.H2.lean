import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R3.H2 := by
  intro a
  let S := (2 ^ a + 1).primeFactors
  let L := S.filter (fun p => ¬ p < 16)
  have hsmall : (S.filter (fun p => p < 16)).card ≤ 6 := by
    calc
      _ ≤ ((Finset.range 16).filter Nat.Prime).card := by
        apply Finset.card_le_card
        intro p hp
        obtain ⟨hpS, hp16⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp16, Nat.prime_of_mem_primeFactors hpS⟩
      _ = 6 := by decide
  have hcard := S.card_filter_add_card_filter_not (fun p => p < 16)
  have hpow : 2 ^ (4 * L.card) ≤ 2 ^ (a + 1) := by
    calc
      2 ^ (4 * L.card) = ∏ _p ∈ L, (16 : ℕ) := by simp [pow_mul]
      _ ≤ ∏ p ∈ L, p := by
        apply Finset.prod_le_prod
        · intros; omega
        · intro p hp
          exact Nat.le_of_not_gt (Finset.mem_filter.mp hp).2
      _ ≤ 2 ^ a + 1 := by
        apply Nat.le_of_dvd (by positivity)
        exact dvd_trans (Finset.prod_dvd_prod_of_subset L S id (Finset.filter_subset _ _))
          (Nat.prod_primeFactors_dvd _)
      _ ≤ 2 ^ (a + 1) := by
        rw [pow_succ]
        have := Nat.two_pow_pos a
        omega
  have hexp : 4 * L.card ≤ a + 1 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
  change 4 * S.card ≤ a + 25
  change (S.filter (fun p => p < 16)).card + L.card = S.card at hcard
  omega
