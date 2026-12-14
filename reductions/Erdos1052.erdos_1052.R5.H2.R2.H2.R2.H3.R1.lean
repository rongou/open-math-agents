import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R2_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R5_H2_R2_H2_R2_H3_R1

-- Common divisors of the two factors obtained by stripping odd multipliers
-- from the source exponents.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → A < padicValNat 2 n →
    ∀ q : ℕ, q.Prime → q ∣ n → Even (n.factorization q) →
    ∀ p ∈ n.primeFactors, ∀ r ∈ n.primeFactors, p ≠ r →
    ∀ i j u v : ℕ, Odd u → Odd v →
      n.factorization p = 2 ^ i * u → n.factorization r = 2 ^ j * v →
      q ∣ Nat.gcd (p ^ (2 ^ i) + 1) (r ^ (2 ^ j) + 1) →
      q ≤ 2 * padicValNat 2 n

-- One source contributes through the complementary odd-power quotient.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → A < padicValNat 2 n →
    ∀ q : ℕ, q.Prime → q ∣ n → Even (n.factorization q) →
    ∀ p ∈ n.primeFactors, ∀ r ∈ n.primeFactors, p ≠ r →
    ∀ i u : ℕ, Odd u → n.factorization p = 2 ^ i * u →
      q ∣ Nat.gcd ((p ^ n.factorization p + 1) / (p ^ (2 ^ i) + 1))
        (r ^ n.factorization r + 1) → q ≤ 2 * padicValNat 2 n

lemma split_source {q p e i u : ℕ} (hq : q.Prime) (hu : Odd u)
    (he : e = 2 ^ i * u) (hd : q ∣ p ^ e + 1) :
    q ∣ p ^ (2 ^ i) + 1 ∨ q ∣ (p ^ e + 1) / (p ^ (2 ^ i) + 1) := by
  have h : p ^ (2 ^ i) + 1 ∣ p ^ e + 1 := by
    simpa [he, pow_mul] using hu.nat_add_dvd_pow_add_pow (p ^ (2 ^ i)) 1
  exact hq.dvd_mul.mp ((Nat.mul_div_cancel' h).symm ▸ hd :
    q ∣ (p ^ (2 ^ i) + 1) * ((p ^ e + 1) / (p ^ (2 ^ i) + 1)))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R5_H2_R2_H2_R2.H3 := by
  rintro ⟨A, ha⟩ ⟨B, hb⟩
  refine ⟨max A B, ?_⟩
  rintro n hn ht q hq hqn he ⟨p, hp, r, hr, hpr, hpd, hrd⟩
  rw [Nat.add_comm 1] at hpd hrd
  have hpos (s : ℕ) (hs : s ∈ n.primeFactors) : n.factorization s ≠ 0 :=
    ((Nat.prime_of_mem_primeFactors hs).factorization_pos_of_dvd hn.2.ne'
      (Nat.dvd_of_mem_primeFactors hs)).ne'
  obtain ⟨i, u, hu, hi⟩ := Nat.exists_eq_two_pow_mul_odd (hpos p hp)
  obtain ⟨j, v, hv, hj⟩ := Nat.exists_eq_two_pow_mul_odd (hpos r hr)
  have hB := hb n hn (lt_of_le_of_lt (le_max_right _ _) ht) q hq hqn he
  rcases split_source hq hu hi hpd with h | h
  · rcases split_source hq hv hj hrd with k | k
    · exact ha n hn (lt_of_le_of_lt (le_max_left _ _) ht) q hq hqn he
        p hp r hr hpr i j u v hu hv hi hj (Nat.dvd_gcd h k)
    · exact hB r hr p hp hpr.symm j v hv hj (Nat.dvd_gcd k hpd)
  · exact hB p hp r hr hpr i u hu hi (Nat.dvd_gcd h hrd)

end OMA.R_Erdos1052_erdos_1052_R5_H2_R2_H2_R2_H3_R1
