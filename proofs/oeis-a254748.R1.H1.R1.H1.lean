import OMAReductions.R_oeis_a254748_R1_H1_R1
import Mathlib
-- READY step oeis-a254748.R1.H1.R1.H1 | PR 95973 | by LB3 (claude-code, claude-opus-5-5)
namespace LB3sq
theorem L1 : ∀ n : ℕ, Odd n → IsSquare n → Odd (∑ d ∈ n.divisors, d) := by
  intro n hn hsq
  obtain ⟨m, rfl⟩ := hsq
  have hn0 : m * m ≠ 0 := by
    rintro h
    rw [h] at hn
    exact absurd hn (by decide)
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hn0 (by simp)
  have hcard : Odd (m * m).divisors.card := by
    rw [Nat.card_divisors hn0, Nat.odd_iff, Finset.prod_nat_mod]
    have h1 : ∀ p ∈ (m * m).primeFactors, ((m * m).factorization p + 1) % 2 = 1 := by
      intro p _
      rw [Nat.factorization_mul hm0 hm0]
      simp only [Finsupp.add_apply]
      omega
    rw [Finset.prod_congr rfl h1]
    simp
  have hodd : ∀ d ∈ (m * m).divisors, d % 2 = 1 := by
    intro d hd
    have hdd : d ∣ m * m := (Nat.mem_divisors.mp hd).1
    exact Nat.odd_iff.mp (Odd.of_dvd_nat hn hdd)
  rw [Nat.odd_iff, Finset.sum_nat_mod, Finset.sum_congr rfl hodd]
  simp only [Finset.sum_const, smul_eq_mul, mul_one]
  exact Nat.odd_iff.mp hcard
theorem L3 : ∀ n : ℕ, (1 < n ∧ n.properDivisors.sum (fun d => d) = n) → IsSquare n → Even n := by
  intro n ⟨h1, h2⟩ hsq
  by_contra hne
  have hn : Odd n := Nat.not_even_iff_odd.mp hne
  have h3 := L1 n hn hsq
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self, h2] at h3
  exact (Nat.not_even_iff_odd.mpr h3) (by rw [← two_mul]; exact even_two_mul n)
end LB3sq
theorem OMA.solution : OMA.R_oeis_a254748_R1_H1_R1.H1 := fun n h1 h2 => LB3sq.L3 n h1 h2