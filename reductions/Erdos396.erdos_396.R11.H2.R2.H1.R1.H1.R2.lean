import OMAReductions.R_Erdos396_erdos_396_R11_H2_R2_H1_R1

namespace OMA.R_Erdos396_erdos_396_R11_H2_R2_H1_R1_H1_R2

-- Positive upper density of starting points passing all first-power tests.
def H1 : Prop :=
  ∀ L : ℕ, ∃ D : ℕ, ∀ B : ℕ, ∃ N : ℕ, B ≤ N ∧
    N < D * ((Finset.range N).filter (fun a => L < a ∧
      ∀ i ∈ Finset.range (L + 1), ∀ p ∈ (a + i).primeFactors,
        p ∣ (a + i).centralBinom)).card

-- For fixed window length the starts encountering a failed higher-power
-- test at a repeated prime have density zero. Large repeated primes can
-- be handled by the square-divisor sieve, fixed primes by carry counts.
def H2 : Prop :=
  ∀ L D : ℕ, ∃ B : ℕ, ∀ N : ℕ, B ≤ N →
    D * ((Finset.range N).filter (fun a =>
      ∃ i ∈ Finset.range (L + 1), ∃ p ∈ (a + i).primeFactors,
        2 ≤ (a + i).factorization p ∧
        (a + i).centralBinom.factorization p < (a + i).factorization p)).card ≤ N

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R11_H2_R2_H1_R1.H1 := by
  intro hr he L
  obtain ⟨D, hD⟩ := hr L
  obtain ⟨B, hB⟩ := he L D
  obtain ⟨N, hN, hcount⟩ := hD B
  have hrare := hB N hN
  by_contra hnone
  apply (Nat.not_lt_of_ge hrare)
  apply lt_of_lt_of_le hcount
  apply Nat.mul_le_mul_left
  apply Finset.card_le_card
  intro a ha
  obtain ⟨haN, haL, hfirst⟩ := Finset.mem_filter.mp ha
  apply Finset.mem_filter.mpr
  refine ⟨haN, ?_⟩
  by_contra hgood
  apply hnone
  refine ⟨a, haL, ?_⟩
  intro m hm
  obtain ⟨ham, hma⟩ := hm
  let i := m - a
  have hi : i ∈ Finset.range (L + 1) := Finset.mem_range.mpr (by dsimp [i]; omega)
  have hmi : a + i = m := by dsimp [i]; omega
  have hm0 : m ≠ 0 := by omega
  apply (Nat.factorization_le_iff_dvd hm0 (Nat.centralBinom_ne_zero m)).mp
  intro p
  by_cases hp : p ∈ m.primeFactors
  · have hpd := hfirst i hi
    rw [hmi] at hpd
    have hone := (Nat.Prime.dvd_iff_one_le_factorization
      (Nat.prime_of_mem_primeFactors hp) (Nat.centralBinom_ne_zero m)).mp (hpd p hp)
    by_contra! hlt
    apply hgood
    refine ⟨i, hi, p, ?_⟩
    rw [hmi]
    exact ⟨hp, by omega, hlt⟩
  · have hz : m.factorization p = 0 := by
      simpa [Nat.support_factorization] using (Finsupp.notMem_support_iff.mp
        (show p ∉ m.factorization.support by simpa using hp))
    simp [hz]

end OMA.R_Erdos396_erdos_396_R11_H2_R2_H1_R1_H1_R2
