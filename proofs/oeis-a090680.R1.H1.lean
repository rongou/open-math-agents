import OMAReductions.R_oeis_a090680_R1
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a090680_R1.H1 := by
  intro n hn h100
  have hmem : OMA.S_oeis_a090680.A033677 n ∈ {d : ℕ | d ∣ n ∧ n ≤ d * d} := Nat.sInf_mem ⟨n, dvd_refl n, Nat.le_mul_self n⟩
  have hle : OMA.S_oeis_a090680.A033677 n ≤ n := Nat.le_of_dvd (by omega) hmem.1
  refine (?_ : ∃ p ∈ [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101], p.Prime ∧ n < p ∧ ∀ e ∈ Finset.range (n + 1), e ∣ n → n ≤ e * e → p < n + e).elim λ p h => ⟨p, h.2.1, h.2.2.1, h.2.2.2 _ (Finset.mem_range.mpr (by omega)) hmem.1 hmem.2⟩
  interval_cases n <;> decide
