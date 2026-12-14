import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1_H2_R2_H2_R1

-- A fixed number of prime powers gives a bounded family: their ordered
-- values solve the product equation with factors (1 + 1 / q) and product 2.
def H1 : Prop :=
  ∀ r : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    n.primeFactors.card ≤ r → n ≤ B

-- For numbers with sufficiently many distinct prime factors, simple primes
-- in class one modulo three avoid a single fixed progression modulo a two-power.
def H2 : Prop :=
  ∃ r s : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    r < n.primeFactors.card → ∀ p : ℕ, n.factorization p = 1 →
    p % 3 = 1 → ¬ 2 ^ s ∣ p - 1

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1_H2_R2.H2 := by
  rintro hfinite ⟨r, s, havoid⟩
  obtain ⟨B, hB⟩ := hfinite r
  refine ⟨max (2 * B) s, ?_⟩
  intro n hn p t hp hmod hnDiv hpDiv
  by_cases hcard : n.primeFactors.card ≤ r
  · have hsize := hB n hn hcard
    have hpos := hn.2
    have hpow := Nat.le_of_dvd (show 0 < 2 * n by omega) hnDiv
    have hgrowth : t < 2 ^ t := Nat.lt_two_pow_self
    omega
  · by_contra! hlarge
    have hst : s ≤ t := by omega
    exact havoid n hn (by omega) p hp hmod ((pow_dvd_pow 2 hst).trans hpDiv)

end OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1_H2_R2_H2_R1
