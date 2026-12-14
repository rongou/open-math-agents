import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

/-! A unitary perfect number with odd exponent at 2 is divisible by 3. -/

-- Step Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1
-- Credit: @asieke
-- H1 := ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →   (Odd (n.factorization 2) ∧ ¬ 3 ∣ n) →   4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →     ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ∣ n.factorization 2 →       p ∣ 2 ^ n.factorization 2 + 1 →       let d := Nat.gcd (2 * n.factorization 2) (p - 1)       p ^ 2 ∣ 2 ^ d - 1 → d ≤ D

open OMA.R_Erdos1052_erdos_1052_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn hcase
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  have htwo : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    exact hcase.1.pos.ne'
  rw [sum_udiv_eq_prod hpos.ne'] at hsum
  have hfactor : 1 + 2 ^ n.factorization 2 ∣ 2 * n := by
    rw [← hsum]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) htwo
  have hthree : 3 ∣ 1 + 2 ^ n.factorization 2 := by
    simpa [add_comm] using hcase.1.nat_add_dvd_pow_add_pow (x := 2) (y := 1)
  have hcoprime : Nat.Coprime 3 2 := by decide
  exact (hcase.2 (hcoprime.dvd_of_dvd_mul_left (hthree.trans hfactor))).elim

