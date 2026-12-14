import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R2_H3_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R3.H2.R2.H2.R3.H3.R2.H3.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R3.H2.R2.H2.R3.H3.R2.H3.R2
-- Credit: @ewre324
-- Reused by lts-wiki: OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R2_H3_R2.H2 states the same proposition as OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R2_H2_R1_H2_R1.H2,
-- solved in proofs/Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R2.H2.R1.H2.R1.H2.lean (LTS 265b211). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/265b21151df33a821001ff8d605778646a2805aa/proofs/Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R2.H2.R1.H2.R1.H2.lean (via LTS Wiki)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R2_H3_R2.H2 := by
  intro n hn ha hprod
  have hv : padicValNat 2 n = n.factorization 2 := (Nat.factorization_def n Nat.prime_two).symm
  rw [hv] at ha ⊢
  have hd2 : 2 ∣ n := by
    have := (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (by omega)).mpr ha
    exact this
  have hmem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd2, by omega⟩
  have hsplit := Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) hmem
  rw [← hsplit] at hprod
  set P := ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) with hP
  have hPne : ∀ p ∈ n.primeFactors.erase 2, 1 + p ^ n.factorization p ≠ 0 := by
    intro p _; omega
  constructor
  · have hdvd : 2 ^ n.factorization 2 ∣ n := Nat.ordProj_dvd n 2
    obtain ⟨m, hm⟩ := hdvd
    have hm' : n / 2 ^ n.factorization 2 = m := by
      exact Nat.div_eq_of_eq_mul_left (by positivity) (by rw [mul_comm]; exact hm)
    rw [hm']
    have hcop : Nat.Coprime (2 ^ n.factorization 2 + 1) (2 ^ (n.factorization 2 + 1)) := by
      apply Nat.Coprime.pow_right
      have : Odd (2 ^ n.factorization 2 + 1) := by
        have : Even (2 ^ n.factorization 2) := (Nat.even_pow.mpr ⟨even_two, by omega⟩)
        exact this.add_one
      exact Nat.coprime_two_right.mpr this
    have hdiv : (2 ^ n.factorization 2 + 1) ∣ 2 ^ (n.factorization 2 + 1) * m := by
      have h1 : (2 ^ n.factorization 2 + 1) ∣ (1 + 2 ^ n.factorization 2) * P := by
        rw [add_comm 1]; exact dvd_mul_right _ _
      have h2 : (1 + 2 ^ n.factorization 2) * P = 2 ^ (n.factorization 2 + 1) * m := by
        have h3 : 2 * n = 2 * (2 ^ n.factorization 2 * m) := by rw [← hm]
        rw [hprod, h3]; ring
      rwa [h2] at h1
    exact hcop.dvd_of_dvd_mul_left hdiv
  · have hfac : ((1 + 2 ^ n.factorization 2) * P).factorization 2 = (2 * n).factorization 2 := by rw [hprod]
    have hPne' : P ≠ 0 := Finset.prod_ne_zero_iff.mpr hPne
    have h1ne : 1 + 2 ^ n.factorization 2 ≠ 0 := by positivity
    have hn0 : n ≠ 0 := by omega
    rw [Nat.factorization_mul h1ne hPne', Finsupp.add_apply, Nat.factorization_mul two_ne_zero hn0, Finsupp.add_apply] at hfac
    have h0 : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      have : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
      omega
    have h22 : (2 : ℕ).factorization 2 = 1 := Nat.Prime.factorization_self Nat.prime_two
    rw [hP, Nat.factorization_prod hPne, Finsupp.finsetSum_apply] at hfac
    omega
