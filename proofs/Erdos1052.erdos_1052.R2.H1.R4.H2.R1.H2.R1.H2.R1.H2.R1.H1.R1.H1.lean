import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H1.R4.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1: q divides 1+p^a gives p^a = -1 mod q, so the order of p divides 2a; if it divided a then -1 = 1 mod q, impossible for odd q
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro q p a hq hq2 hpos
  show orderOf ((p % q : ℕ) : ZMod q) ∣ 2 * a ∧ ¬ orderOf ((p % q : ℕ) : ZMod q) ∣ a
  haveI : Fact q.Prime := ⟨hq⟩
  have hdvd : q ∣ 1 + p ^ a := by
    by_contra h
    rw [Nat.factorization_eq_zero_of_not_dvd h] at hpos
    exact lt_irrefl 0 hpos
  have h := (CharP.cast_eq_zero_iff (ZMod q) q (1 + p ^ a)).mpr hdvd
  push_cast at h
  have hcast : ((p % q : ℕ) : ZMod q) = (p : ZMod q) := ZMod.natCast_mod p q
  have h1 : ((p % q : ℕ) : ZMod q) ^ a = -1 := by
    rw [hcast]
    linear_combination h
  have h2 : ((p % q : ℕ) : ZMod q) ^ (2 * a) = 1 := by
    rw [mul_comm, pow_mul, h1]; norm_num
  refine ⟨orderOf_dvd_of_pow_eq_one h2, ?_⟩
  intro hd
  obtain ⟨c, hc⟩ := hd
  have h3 : ((p % q : ℕ) : ZMod q) ^ a = 1 := by
    rw [hc, pow_mul, pow_orderOf_eq_one, one_pow]
  rw [h1] at h3
  have h4 : ((2 : ℕ) : ZMod q) = 0 := by
    push_cast
    linear_combination (-1 : ZMod q) * h3
  have h5 : q ∣ 2 := (CharP.cast_eq_zero_iff (ZMod q) q 2).mp h4
  exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 h5)
