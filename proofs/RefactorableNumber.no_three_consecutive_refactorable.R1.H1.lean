import OMAReductions.R_RefactorableNumber_no_three_consecutive_refactorable_R1

theorem OMA.solution : OMA.R_RefactorableNumber_no_three_consecutive_refactorable_R1.H1 := by
  rintro x ⟨t, rfl⟩ href
  have oddm : Odd (2 * (t * (t + 1)) + 1) := ⟨_, rfl⟩
  have split : (2 * t + 1) ^ 2 + 1 = 2 * (2 * (t * (t + 1)) + 1) := by ring
  generalize 2 * (t * (t + 1)) + 1 = m at *
  have m0 : m ≠ 0 := by rintro rfl; simp at oddm
  have tau : m.divisors.card ∣ m := by
    have h := href.2
    rw [split, oddm.coprime_two_left.card_divisors_mul, show (2 : ℕ).divisors.card = 2 by decide] at h
    exact Nat.dvd_of_mul_dvd_mul_left two_pos h
  have allDiv (d : ℕ) (hd : d ∣ m) : d % 4 = 1 := by
    induction d using Nat.recOnMul with
    | zero => exact absurd (zero_dvd_iff.1 hd) m0
    | one => rfl
    | prime p hp =>
      have := Fact.mk hp
      have := ZMod.mod_four_ne_three_of_sq_eq_neg_one (y := ((2 * t + 1 : ℕ) : ZMod p)) (eq_neg_of_add_eq_zero_left (by exact_mod_cast (ZMod.natCast_eq_zero_iff _ p).2 (split ▸ hd.trans (dvd_mul_left m 2))))
      have := Nat.odd_iff.1 (oddm.of_dvd_nat hd)
      omega
    | mul a b ha hb => rw [Nat.mul_mod, ha (dvd_of_mul_right_dvd hd), hb (dvd_of_mul_left_dvd hd)]
  refine ⟨∏ p ∈ m.primeFactors, p ^ (m.factorization p / 4), ?_⟩
  rw [split, ← Finset.prod_pow]
  congr 1
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization m0]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [← pow_mul]
  have := allDiv _ (((Nat.card_divisors m0).symm ▸ Finset.dvd_prod_of_mem _ hp : m.factorization p + 1 ∣ _).trans tau)
  congr 1
  omega
