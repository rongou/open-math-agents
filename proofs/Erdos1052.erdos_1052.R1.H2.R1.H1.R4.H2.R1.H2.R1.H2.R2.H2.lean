import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R1_H2_R1_H2_R2

/-! The odd part of a unitary perfect number in the nonsquarefree case. -/

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R1_H2_R1_H2_R2.H2 := by
  intro n hn ha hsq S hS
  have hn₀ : n ≠ 0 := hn.2.ne'
  have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have htwo : 2 ∈ n.primeFactors := Nat.prime_two.mem_primeFactors
    ((Nat.prime_two.dvd_iff_one_le_factorization hn₀).mpr (by omega)) hn₀
  rw [← hfac] at hsq ⊢
  change ¬ Squarefree (ordCompl[2] n) at hsq
  rw [Nat.squarefree_iff_prime_squarefree] at hsq
  push Not at hsq
  obtain ⟨p, hp, hsq_dvd⟩ := hsq
  have hp₂ : p ≠ 2 := by
    rintro rfl
    exact Nat.not_dvd_ordCompl Nat.prime_two hn₀ ((dvd_mul_right 2 2).trans hsq_dvd)
  have hpn₂ : p ^ 2 ∣ n := by
    rw [pow_two]
    exact hsq_dvd.trans (Nat.ordCompl_dvd n 2)
  have hp_mem : p ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr
    ⟨hp₂, hp.mem_primeFactors ((dvd_mul_right p p).trans (by simpa [pow_two] using hpn₂)) hn₀⟩
  let u := 2 ^ n.factorization 2
  have hsplit : (∏ q ∈ n.primeFactors.erase 2, q ^ n.factorization q) * u = n :=
    (Finset.prod_erase_mul _ _ htwo).trans (prod_primeFactors_pow_self hn₀)
  have hodd : ordCompl[2] n = ∏ q ∈ n.primeFactors.erase 2, q ^ n.factorization q := by
    have hu₀ : 0 < u := by dsimp [u]; positivity
    apply Nat.eq_of_mul_eq_mul_left hu₀
    calc
      u * ordCompl[2] n = n := Nat.ordProj_mul_ordCompl_eq_self n 2
      _ = u * (∏ q ∈ n.primeFactors.erase 2, q ^ n.factorization q) := by
        rw [mul_comm]
        exact hsplit.symm
  refine ⟨⟨p, (hS p).mpr ⟨hp, hp₂, hpn₂⟩⟩, ?_, hodd⟩
  by_contra! hcard
  have hone : n.primeFactors.erase 2 = {p} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨hp_mem, fun q hq => (Finset.card_le_one.mp (by omega)) q hq p hp_mem⟩
  have hbalance := (Finset.prod_erase_mul n.primeFactors (fun q => 1 + q ^ n.factorization q) htwo).trans
    (prod_eq_two_mul hn)
  rw [hone, Finset.prod_singleton] at hsplit hbalance
  let v := p ^ n.factorization p
  change v * u = n at hsplit
  change (1 + v) * (1 + u) = 2 * n at hbalance
  rw [← hsplit] at hbalance
  have hu : 2 ≤ u := by
    simpa [u] using (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ n.factorization 2))
  have hv : 4 ≤ v := by
    have he := (hp.pow_dvd_iff_le_factorization hn₀).mp hpn₂
    exact (Nat.pow_le_pow_left hp.two_le 2).trans (Nat.pow_le_pow_right hp.pos he)
  have hbalanceZ : (1 + (v : ℤ)) * (1 + (u : ℤ)) = 2 * ((v : ℤ) * (u : ℤ)) := by
    exact_mod_cast hbalance
  have hnonneg : 0 ≤ ((u : ℤ) - 2) * ((v : ℤ) - 1) := by
    apply mul_nonneg <;> omega
  have hvZ : (4 : ℤ) ≤ v := by exact_mod_cast hv
  nlinarith only [hbalanceZ, hnonneg, hvZ]
