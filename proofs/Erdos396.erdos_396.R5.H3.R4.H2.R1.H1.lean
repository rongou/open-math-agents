import OMAReductions.R_Erdos396_erdos_396_R5_H3_R4_H2_R1

/-! Prime divisibility of the central binomial coefficient via Kummer’s carry count. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R5_H3_R4_H2_R1.H1 := by
  intro n p hp
  have carryCount (b : ℕ) (hb : Nat.log p (n + n) < b) :
      p ∣ n.centralBinom ↔
        ((Finset.Ico 1 b).filter fun i => p ^ i ≤ n % p ^ i + n % p ^ i).Nonempty := by
    rw [← Finset.card_pos, ← Nat.factorization_choose' hp hb]
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
    have h := hp.pow_dvd_iff_le_factorization (k := 1) (Nat.choose_ne_zero (Nat.le_add_right n n))
    simpa only [pow_one, Nat.succ_le_iff] using h
  constructor
  · intro hd
    obtain ⟨a, ha⟩ := (carryCount _ (Nat.lt_succ_self _)).mp hd
    exact ⟨a, by simpa only [two_mul] using (Finset.mem_filter.mp ha).2⟩
  · rintro ⟨a, ha⟩
    have hpos : 0 < a := by
      by_contra! h
      simp [Nat.eq_zero_of_le_zero h, Nat.mod_one] at ha
    apply (carryCount (max (Nat.log p (n + n)) a + 1) (by omega)).mpr
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
      by simpa only [two_mul] using ha⟩⟩
