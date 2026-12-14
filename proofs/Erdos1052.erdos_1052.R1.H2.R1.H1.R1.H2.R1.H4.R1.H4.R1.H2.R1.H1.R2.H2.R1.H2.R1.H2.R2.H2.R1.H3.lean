import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R2_H2_R1

-- Credit: @dzako
-- The numerical divisor was located in FactorDB and is verified below by Lean.
-- Reuses the prime-divisor lemma from the accepted upstream reduction.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H2_R1_H2_R1
  (dvd_pow_add_one_of_zmod)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R2_H2_R1.H3 := by
  refine ⟨0, ?_⟩
  intro n hn
  dsimp only
  intro hS he hge hforce h3 h5 h7 h13 hbudget
  exfalso
  have hd : 52556480513 ∣ 1 + (17 : ℕ)^2048 :=
    dvd_pow_add_one_of_zmod (by reduce_mod_char)
  obtain ⟨p, hp, hpd, hpmod⟩ := exists_prime_mod3 52556480513 (by norm_num)
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hpd
  have hp3 : p ≠ 3 := by rintro rfl; norm_num at hpmod
  have hp5 : p ≠ 5 := by rintro rfl; norm_num at hpd
  obtain ⟨hp17, hpn⟩ := hforce p hp hp2 (hpd.trans hd)
  have hm := (hbudget p hp hp2 hp17 hpn).1 hp3 hp5
  omega
