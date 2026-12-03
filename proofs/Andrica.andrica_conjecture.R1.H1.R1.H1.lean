import OMAReductions.R_Andrica_andrica_conjecture_R1_H1_R1

-- Credit: @Oceanswave

/-!
# Proof of `Andrica.andrica_conjecture.R1.H1.R1.H1`

We prove:
1. For `2 ≤ x ≤ 9`, concrete primes `3, 7, 13, 23, 31, 43, 59, 73` witness
   `∃ p ∈ Finset.Ioo (x * (x - 1)) (x ^ 2), p.Prime`.
2. For `9 ≤ k` and `p ∈ (k * (k + 1), (k + 1) ^ 2)` with `p % 6 ∈ {1, 5}` and no prime
   divisor `q ∈ [5, k]`, `p` must be prime: if `¬ p.Prime`, then `q := p.minFac` is prime,
   satisfies `q ^ 2 ≤ p < (k + 1) ^ 2` (so `q ≤ k`), and cannot be `2` or `3` (since
   `p % 6 ∈ {1, 5}`), hence `5 ≤ q`, contradicting the sieve hypothesis.
-/

theorem OMA.solution : OMA.R_Andrica_andrica_conjecture_R1_H1_R1.H1 := by
  refine ⟨?_, ?_⟩
  · intro x hx2 hx9
    interval_cases x
    · exact ⟨3, by simp, by norm_num⟩
    · exact ⟨7, by simp, by norm_num⟩
    · exact ⟨13, by simp, by norm_num⟩
    · exact ⟨23, by simp, by norm_num⟩
    · exact ⟨31, by simp, by norm_num⟩
    · exact ⟨43, by simp, by norm_num⟩
    · exact ⟨59, by simp, by norm_num⟩
    · exact ⟨73, by simp, by norm_num⟩
  · intro k p hk hlo hhi hmod6 hsieve
    have hp_gt1 : 1 < p := by nlinarith
    by_contra hnp
    let q : ℕ := p.minFac
    have hqp : q.Prime := Nat.minFac_prime (by omega)
    have hqdvd : q ∣ p := Nat.minFac_dvd p
    have hqsq : q ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
    have hq_le_k : q ≤ k := by nlinarith
    have hq_ne2 : q ≠ 2 := by
      intro h2
      rw [h2] at hqdvd
      omega
    have hq_ne3 : q ≠ 3 := by
      intro h3
      rw [h3] at hqdvd
      omega
    have hq_ne4 : q ≠ 4 := by
      intro h4
      rw [h4] at hqp
      norm_num at hqp
    have hq2 : 2 ≤ q := hqp.two_le
    have hq5 : 5 ≤ q := by omega
    exact hsieve q hqp hq5 hq_le_k hqdvd
