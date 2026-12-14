import OMAReductions.R_oeis_a392873_R1

open OMA.S_oeis_a392873 OMA.R_oeis_a392873_R1

theorem OMA.solution : OMA.R_oeis_a392873_R1.H1 := by
  intro p u hp hu hn
  have hnot : p ∉ u.primeFactors := fun h => hn (Nat.dvd_of_mem_primeFactors h)
  have hfu : u.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hn
  rw [arithDeriv, Nat.primeFactors_mul hp.ne_zero hu.ne', hp.primeFactors, Finset.singleton_union,
    Finset.sum_insert hnot, Nat.factorization_mul hp.ne_zero hu.ne']
  simp only [Finsupp.add_apply, hfu, hp.factorization_self, add_zero, Nat.mul_div_cancel_left _ hp.pos,
    mul_one]
  congr 1
  rw [arithDeriv, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  have hne : p ≠ q := by rintro rfl; exact hnot hq
  have hf : p.factorization q = 0 := by
    rw [hp.factorization, Finsupp.single_apply, if_neg hne]
  rw [hf, zero_add, Nat.mul_div_assoc _ (Nat.dvd_of_mem_primeFactors hq),
    Nat.mul_assoc]
