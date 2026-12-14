import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H3_R1

namespace OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H3_R1_H2_R1

/-- A divisor of p^d - 1 coprime to both p - 1 and 2 survives in n when
d divides the length of the geometric sum for the prime p. -/
private theorem force_factor {n p d r : ℕ} (hn : Nat.Perfect n) (hp : Nat.Prime p)
    (hpn : p ∣ n) (hr : r ∣ p ^ d - 1) (hc : Nat.Coprime r (p - 1))
    (ho : Nat.Coprime r 2) (hd : d ∣ n.factorization p + 1) : r ∣ n := by
  have hmem := hp.mem_primeFactors hpn (ne_of_gt hn.2)
  have hs : r ∣ ∑ i ∈ Finset.range (n.factorization p + 1), p ^ i := by
    apply hc.dvd_of_dvd_mul_right
    rw [geom_sum_mul_of_one_le hp.one_le]
    obtain ⟨k, hk⟩ := hd
    rw [hk, pow_mul, ← geom_sum_mul_of_one_le (one_le_pow₀ (n := d) hp.one_le) k]
    exact dvd_mul_of_dvd_right hr _
  apply ho.dvd_of_dvd_mul_left
  rw [← (Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn,
    Nat.sum_divisors (ne_of_gt hn.2)]
  exact hs.trans (Finset.dvd_prod_of_mem
    (fun t => ∑ i ∈ Finset.range (n.factorization t + 1), t ^ i) hmem)

/-- The branch containing exponent two at 3. The factor 13 excludes 11,
hence neither geometric sum at 3 or 5 can have length divisible by five. -/
def H1 : Prop :=
  ∀ n q : ℕ, Nat.Perfect n → Odd n → 3 ∣ n → 5 ∣ n →
    q ∈ n.primeFactors → q % 4 = 1 → n.factorization q % 4 = 1 →
    (∀ p ∈ n.primeFactors, p ≠ q → Even (n.factorization p)) →
    Even (n.factorization 3) → 2 ≤ n.factorization 3 →
    (∀ p ∈ n.primeFactors, p ≠ 7 ∧
      ¬(if p % 7 = 1 then 7 ∣ n.factorization p + 1
        else orderOf (p : ZMod 7) ∣ n.factorization p + 1)) →
    3 ∣ n.factorization 3 + 1 → 13 ∣ n → ¬11 ∣ n →
    ¬5 ∣ n.factorization 3 + 1 → ¬5 ∣ n.factorization 5 + 1 →
    ¬(17 ∣ n ∧ 19 ∣ n) → False

/-- The complementary branch starts at exponent four at 3. -/
def H2 : Prop :=
  ∀ n q : ℕ, Nat.Perfect n → Odd n → 3 ∣ n → 5 ∣ n →
    q ∈ n.primeFactors → q % 4 = 1 → n.factorization q % 4 = 1 →
    (∀ p ∈ n.primeFactors, p ≠ q → Even (n.factorization p)) →
    Even (n.factorization 3) → 4 ≤ n.factorization 3 →
    (∀ p ∈ n.primeFactors, p ≠ 7 ∧
      ¬(if p % 7 = 1 then 7 ∣ n.factorization p + 1
        else orderOf (p : ZMod 7) ∣ n.factorization p + 1)) →
    ¬3 ∣ n.factorization 3 + 1 →
    (11 ∣ n → ¬13 ∣ n ∧ ¬17 ∣ n ∧ ¬19 ∣ n) →
    ¬(13 ∣ n ∧ 17 ∣ n ∧ 19 ∣ n) → False

theorem main : H1 → H2 →
    OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H3_R1.H2 := by
  intro h1 h2 n q hn hodd h3 h5 hq hq4 heq heven he3 hmin h7 h11 hex
  by_cases hd : 3 ∣ n.factorization 3 + 1
  · have h13 : 13 ∣ n :=
      force_factor (p := 3) (r := 13) (d := 3) hn (by decide) h3 (by decide) (by decide) (by decide) hd
    have hno : ¬11 ∣ n := fun h => (h11 h).1 h13
    refine h1 n q hn hodd h3 h5 hq hq4 heq heven he3 hmin h7 hd h13 hno ?_ ?_
      (fun h => hex ⟨h13, h⟩)
    · exact fun h => hno (force_factor (p := 3) (r := 11) (d := 5) hn (by decide) h3
        (by decide) (by decide) (by decide) h)
    · exact fun h => hno (force_factor (p := 5) (r := 11) (d := 5) hn (by decide) h5
        (by decide) (by decide) (by decide) h)
  · have h4 : 4 ≤ n.factorization 3 := by
      obtain ⟨k, hk⟩ := he3
      omega
    exact h2 n q hn hodd h3 h5 hq hq4 heq heven he3 h4 h7 hd h11 hex

end OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H3_R1_H2_R1
