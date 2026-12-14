import OMAStatements.S_oeis_a001511
import Mathlib

/-!
# A001511: odd-divisor power sums divide even-divisor power sums

Write n = 2^e·m with m odd. The odd divisors of n are exactly the divisors of m, so the odd sum is
σ_k(m). The even and odd sums add up to σ_k(n) = σ_k(2^e)·σ_k(m) by multiplicativity, so the even
sum is (σ_k(2^e) − 1)·σ_k(m), a multiple of σ_k(m).
-/

open ArithmeticFunction OMA.S_oeis_a001511 Finset
theorem OMA.solution : type_of% @OMA.S_oeis_a001511.main := by
  intro n hn k
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have hc := (Nat.coprime_two_left.mpr hm).pow_left e
  have hs : evenDivPow (2 ^ e * m) k + oddDivPow (2 ^ e * m) k = sigma k (2 ^ e) * sigma k m := by
    rw [evenDivPow, oddDivPow, ← sum_add_distrib, ← isMultiplicative_sigma.map_mul_of_coprime hc,
      sigma_apply]
    exact sum_congr rfl fun d _ => by rcases Nat.mod_two_eq_zero_or_one d with h | h <;> simp_all
  have ho : oddDivPow (2 ^ e * m) k = sigma k m := by
    rw [oddDivPow, sigma_apply, ← sum_subset (Nat.divisors_subset_of_dvd hn.ne'
      (dvd_mul_left _ _))]
    · exact sum_congr rfl fun d hd => by
        simp [Nat.odd_iff.mp (hm.of_dvd_nat (Nat.mem_divisors.mp hd).1)]
    · intro d hd hd'
      by_cases h : d % 2 = 1
      · exact absurd (((Nat.coprime_two_right.mpr (Nat.odd_iff.mpr h)).pow_right e).dvd_of_dvd_mul_left
          (Nat.mem_divisors.mp hd).1) fun x => hd' (Nat.mem_divisors.mpr ⟨x, hm.pos.ne'⟩)
      · simp_all
  rw [ho] at hs ⊢
  exact (Nat.dvd_add_left dvd_rfl).mp (hs ▸ dvd_mul_left _ _)

