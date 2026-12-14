import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H3_R1_H2_R3

/-! Odd prime contributions to the residual cofactor of a unitary perfect number. -/

open OMA.R_Erdos1052_erdos_1052_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H3_R1_H2_R3.H2 := by
  intro n hn ha hseed p hp hF q hq hd
  let A := 2 ^ padicValNat 2 n
  let r := (n / A) / (A + 1)
  have hnA : A * (n / A) = n := Nat.mul_div_cancel' pow_padicValNat_dvd
  have hr : (A + 1) * r = n / A := Nat.mul_div_cancel' hseed
  have hfac := Nat.factorization_def n Nat.prime_two
  have hmem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hfac]
    omega
  obtain ⟨hnpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hnpos.ne', ← Finset.mul_prod_erase _ _ hmem] at hsum
  let P := ∏ t ∈ n.primeFactors.erase 2, (1 + t ^ n.factorization t)
  have hprod : (A + 1) * P = 2 * n := by
    simpa only [P, A, hfac, Nat.add_comm 1] using hsum
  have heq : P = (2 * A) * r := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos A)
    calc
      (A + 1) * P = 2 * n := hprod
      _ = 2 * (A * ((A + 1) * r)) := by rw [hr, hnA]
      _ = (A + 1) * ((2 * A) * r) := by ring
  have hdiv : p ∣ P := hd.trans (Finset.dvd_prod_of_mem _ hq)
  rw [heq] at hdiv
  have hnot : ¬ p ∣ 2 := by
    intro h
    have hpow : p ∣ 2 ^ (2 ^ (n.factorization 2).factorization 2) :=
      dvd_pow h (by positivity)
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right hpow).mpr hF)
  exact (hp.dvd_mul.mp hdiv).resolve_left (fun h =>
    (hp.dvd_mul.mp h).elim hnot (fun hA => hnot (hp.dvd_of_dvd_pow hA)))
