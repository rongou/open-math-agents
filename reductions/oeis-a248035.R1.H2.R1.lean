import OMAReductions.R_oeis_a248035_R1
import Mathlib

-- Source: reductions/oeis-a248035.R1.lean
namespace OMA.R_oeis_a248035_R1_H2_R1

private def Hit (n : ℕ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ m ≤ n ^ 2 ∧ m + n ∣ Nat.totient m ^ 2 + Nat.totient n ^ 2

private def Residual (C : ℕ → Prop) : Prop :=
  ∀ n : ℕ, 33 < n → ¬ n.Prime → C n →
  ∀ p : ℕ, p.Prime → Odd p → n.factorization p = 1 → ¬ p ∣ n.totient → Hit n

def H1 : Prop := Residual Even

def H2 : Prop := Residual Odd

theorem main : H1 → H2 → OMA.R_oeis_a248035_R1.H2 := by
  intro evenCase oddCase n big comp
  have pos : 0 < n := by omega
  have tot := Nat.totient_pos.mpr pos
  by_cases easy : n ∣ n.totient ^ 2
  · refine ⟨n, pos, by nlinarith, ?_⟩
    rw [← two_mul, ← two_mul]
    exact mul_dvd_mul_left 2 easy
  rw [← Nat.factorization_prime_le_iff_dvd pos.ne' (pow_ne_zero 2 tot.ne')] at easy
  push Not at easy
  obtain ⟨p,hp,hlt⟩ := easy
  have epos : 0 < n.factorization p := by omega
  have h := Nat.totient_dvd_of_dvd (Nat.ordProj_dvd n p)
  change (p ^ n.factorization p).totient ∣ n.totient at h
  rw [Nat.totient_prime_pow hp epos] at h
  have lower := (hp.pow_dvd_iff_le_factorization tot.ne').mp
    ((dvd_mul_right (p ^ (n.factorization p - 1)) (p-1)).trans h)
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hlt
  have e : n.factorization p = 1 := by omega
  have miss : ¬ p ∣ n.totient := fun hd => by
    have := hp.factorization_pos_of_dvd tot.ne' hd
    omega
  have po := hp.odd_of_ne_two (by
    intro he
    subst p
    exact miss (even_iff_two_dvd.mp (Nat.totient_even (by omega))))
  rcases Nat.even_or_odd n with he | ho
  · exact evenCase n big comp he p hp po e miss
  · exact oddCase n big comp ho p hp po e miss

end OMA.R_oeis_a248035_R1_H2_R1
