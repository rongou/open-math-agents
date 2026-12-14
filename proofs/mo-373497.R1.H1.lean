import OMAReductions.R_mo_373497_R1

namespace OMA.P_mo_373497_R1_H1

private theorem proof_main : OMA.R_mo_373497_R1.H1 := by
  intro a m ha hm hlt hdvd hnp hcard
  set n := a * m + 1 with hn_def
  have hn_pos : 0 < n := by omega
  have hn_ne : n ≠ 0 := by omega
  rw [Finset.card_eq_one] at hcard
  rcases hcard with ⟨p, hp_supp⟩
  have hp_mem : p ∈ n.factorization.support := by rw [hp_supp]; simp
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hp_mem)
  set e := n.factorization p with he_def
  have he_pos : 0 < e := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp_mem)
  have hn_eq : n = p ^ e := by
    have hprod := Nat.prod_factorization_pow_eq_self hn_ne
    rw [Finsupp.prod, hp_supp, Finset.prod_singleton] at hprod
    exact hprod.symm
  have he_ge2 : 2 ≤ e := by
    by_contra hlt2
    have he1 : e = 1 := by omega
    rw [he1, pow_one] at hn_eq
    exact hnp (hn_eq ▸ hp_prime)
  have hphi : Nat.totient n = p ^ (e - 1) * (p - 1) := by
    rw [hn_eq, Nat.totient_prime_pow hp_prime he_pos]
  rw [hphi] at hdvd
  have hcop : Nat.Coprime m p := by
    rw [Nat.coprime_comm, hp_prime.coprime_iff_not_dvd]
    intro hpm
    have hpn : p ∣ n := by rw [hn_eq]; exact dvd_pow_self p (by omega)
    have hp1 : p ∣ 1 := by
      have h1 : p ∣ a * m := dvd_mul_of_dvd_right hpm a
      have h2 : p ∣ a * m + 1 := hpn
      exact (Nat.dvd_add_right h1).mp h2
    exact hp_prime.not_dvd_one hp1
  have hcop_pow : Nat.Coprime m (p ^ (e - 1)) := hcop.pow_right (e - 1)
  have hm_dvd : m ∣ p - 1 := hcop_pow.dvd_of_dvd_mul_left hdvd
  have hp_sub_pos : 0 < p - 1 := by have := hp_prime.two_le; omega
  have hm_le : m ≤ p - 1 := Nat.le_of_dvd hp_sub_pos hm_dvd
  have hge_sq : (m + 1) ^ 2 ≤ p ^ e := by
    calc (m + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ p ^ e := Nat.pow_le_pow_right hp_prime.pos he_ge2
  have hmin_le : Nat.minFac m ≤ m := Nat.minFac_le (by omega)
  nlinarith

end OMA.P_mo_373497_R1_H1

theorem OMA.solution : OMA.R_mo_373497_R1.H1 :=
  OMA.P_mo_373497_R1_H1.proof_main
