import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H1_R1

open OMA.R_Erdos1052_erdos_1052_R2
open OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H1_R1.H1 := by
  intro n hn q hq _ he
  classical
  by_cases hw : ∃ r ∈ n.primeFactors, r ≠ 2 ∧ q ∣ 1 + r ^ n.factorization r
  · exact Or.inr hw
  left
  obtain ⟨r, hr, _, hd⟩ := supply hn hq
  have hr2 : r = 2 := by
    by_contra h
    exact hw ⟨r, hr, h, hd⟩
  subst r
  let f := fun p : ℕ => 1 + p ^ n.factorization p
  have hp := Nat.prime_of_mem_primeFactors hq
  obtain ⟨hpos, hprod⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hprod
  have ha := hp.factorization_pos_of_dvd hpos.ne' (Nat.dvd_of_mem_primeFactors hq)
  have hs : q ^ 2 ∣ n := (hp.pow_dvd_iff_le_factorization hpos.ne').mpr (by omega)
  have hc : q.Coprime (∏ p ∈ n.primeFactors.erase 2, f p) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p h
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp h
    exact hp.coprime_iff_not_dvd.mpr fun hdvd => hw ⟨p, hm, hne, hdvd⟩
  apply (hc.pow_left 2).dvd_of_dvd_mul_right
  change q ^ 2 ∣ f 2 * ∏ p ∈ n.primeFactors.erase 2, f p
  rw [Finset.mul_prod_erase _ f hr]
  exact hprod.symm ▸ hs.mul_left 2
