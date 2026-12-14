import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R3_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H2_R2_H2_R1

-- Bound the prime base when a single shifted prime power supplies its full multiplicity.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → A < padicValNat 2 n →
    ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, 5 ≤ q →
      Even (n.factorization q) → q ^ n.factorization q ∣ 1 + p ^ n.factorization p →
      q ≤ 2 * padicValNat 2 n

-- Bound even-multiplicity primes in pairwise common divisors of shifted prime powers.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → A < padicValNat 2 n →
    ∀ p ∈ n.primeFactors, ∀ r ∈ n.primeFactors, r ≠ p →
      ∀ q : ℕ, q.Prime → 5 ≤ q → Even (n.factorization q) →
        q ∣ Nat.gcd (1 + p ^ n.factorization p) (1 + r ^ n.factorization r) →
        q ≤ 2 * padicValNat 2 n

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H2_R2.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hab _ _ q hq h5 hqn _ he _
  let f := fun p : ℕ => 1 + p ^ n.factorization p
  have hprod : ∏ p ∈ n.primeFactors, f p = 2 * n :=
    OMA.R_Erdos1052_erdos_1052_R5.prod_eq_two_mul hn
  have hdiv : q ∣ ∏ p ∈ n.primeFactors, f p := hprod ▸ dvd_mul_of_dvd_right hqn 2
  obtain ⟨p, hp, hqp⟩ := (hq.prime.dvd_finsetProd_iff f).mp hdiv
  by_cases hrest : q ∣ ∏ r ∈ n.primeFactors.erase p, f r
  · obtain ⟨r, hr, hqr⟩ := (hq.prime.dvd_finsetProd_iff f).mp hrest
    obtain ⟨hrp, hrn⟩ := Finset.mem_erase.mp hr
    exact hB n hn (lt_of_le_of_lt (le_max_right _ _) hab) p hp r hrn hrp
      q hq h5 he (Nat.dvd_gcd hqp hqr)
  · apply hA n hn (lt_of_le_of_lt (le_max_left _ _) hab) p hp q
      (Nat.mem_primeFactors.mpr ⟨hq, hqn, hn.2.ne'⟩) h5 he
    have hfull : q ^ n.factorization q ∣ ∏ r ∈ n.primeFactors, f r := by
      rw [hprod]
      exact dvd_mul_of_dvd_right (Nat.ordProj_dvd n q) 2
    rw [← Finset.prod_erase_mul _ _ hp] at hfull
    exact ((hq.coprime_iff_not_dvd.mpr hrest).pow_left _).dvd_of_dvd_mul_left hfull

end OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H2_R2_H2_R1
