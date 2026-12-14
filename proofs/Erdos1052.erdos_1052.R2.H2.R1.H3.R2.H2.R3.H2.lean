import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H2_R3

open Finset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H2_R3.H2 := by
  intro c hc a S b u ha _ hS bal t ht hlarge
  have pt := (hS t ht).1
  have hd : t ∣ u * ∏ y ∈ S, (1 + y) := by
    rw [bal]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id ht) _
  rcases pt.dvd_mul.mp hd with hu | hs
  · left
    obtain ⟨q, hq, hdq⟩ := (pt.prime.dvd_finsetProd_iff _).mp hu
    have fac : b.factorization q = (if 2 = q then a else 0) + c.factorization q := by simp_all [b, Nat.prime_two.factorization_pow, Finsupp.single_apply]
    rw [fac] at hdq
    by_cases he : 2 = q
    · subst q
      have hz := Nat.factorization_eq_zero_of_not_dvd (show ¬ 2 ∣ c by obtain ⟨k,hk⟩ := hc; omega)
      simpa [hz, Nat.add_comm] using hdq
    · simp [he] at hdq
      have hle := Nat.le_of_dvd (by positivity : 0 < 1 + q ^ c.factorization q) hdq
      have hpow := Nat.le_of_dvd hc.pos (Nat.ordProj_dvd c q)
      change q ^ c.factorization q ≤ c at hpow
      omega
  · exact Or.inr ((pt.prime.dvd_finsetProd_iff _).mp hs)
