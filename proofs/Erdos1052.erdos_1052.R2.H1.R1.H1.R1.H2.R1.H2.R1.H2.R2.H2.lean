import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2
import Mathlib

/-! Proof that unitary perfect numbers with v_2(n) ≡ 3 (mod 6) are divisible by 9. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2.H2 := by
  refine ⟨0, fun n hn _ ha5 _ _ ⟨hmod6, hn9⟩ => ?_⟩
  have ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne', hsum]
  have h2dvd : 2 ∣ n := (Nat.prime_two.dvd_iff_one_le_factorization hpos.ne').mpr (by omega)
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hpos.ne'⟩
  have hseed_2n : 1 + 2 ^ n.factorization 2 ∣ 2 * n :=
    hprod ▸ Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
  have hodd_seed : Odd (1 + 2 ^ n.factorization 2) := by
    have h2p : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
    rw [Nat.odd_iff]
    omega
  have hseed_n : 1 + 2 ^ n.factorization 2 ∣ n :=
    (Nat.coprime_two_right.mpr hodd_seed).dvd_of_dvd_mul_left hseed_2n
  have h9_seed : 9 ∣ 1 + 2 ^ n.factorization 2 := by
    have haeq : n.factorization 2 = 6 * (n.factorization 2 / 6) + 3 := by omega
    rw [haeq, pow_add, pow_mul, Nat.dvd_iff_mod_eq_zero]
    have hmod : (2 ^ 6) ^ (n.factorization 2 / 6) % 9 = 1 := by rw [Nat.pow_mod]; norm_num
    have h23 : (2 : ℕ) ^ 3 = 8 := by norm_num
    rw [h23]
    omega
  exact False.elim (hn9 (h9_seed.trans hseed_n))
