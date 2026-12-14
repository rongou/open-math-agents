import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R2_H2_R1.H1 := by
  intro q e p he _ hp hd
  let Q := (1 + q ^ e) / (1 + q)
  have hdiv : 1 + q ∣ 1 + q ^ e := by
    simpa using he.nat_add_dvd_pow_add_pow 1 q
  have hprod : (Q : ℤ) * (1 + (q : ℤ)) = 1 + (q : ℤ) ^ e := by
    exact_mod_cast Nat.div_mul_cancel hdiv
  have hg := geom_sum_mul_neg (-(q : ℤ)) e
  rw [he.neg_pow, sub_neg_eq_add, sub_neg_eq_add] at hg
  have hsum : (∑ i ∈ Finset.range e, (-(q : ℤ)) ^ i) = (Q : ℤ) := by
    exact mul_right_cancel₀ (by positivity : 1 + (q : ℤ) ≠ 0) (hg.trans hprod.symm)
  have hmod := congrArg (fun z : ℤ => (z : ZMod p)) hsum
  have hq := (ZMod.natCast_eq_zero_iff _ _).2 hp
  push_cast at hq hmod
  have hneg : -(q : ZMod p) = 1 := by linear_combination -hq
  have hzero : (Q : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
  apply (ZMod.natCast_eq_zero_iff _ _).1
  simpa [hneg, hzero] using hmod
