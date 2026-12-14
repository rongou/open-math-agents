import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R5_H1_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R5_H1_R1_H2_R1.H1 := by
  classical
  intro s c h U Q _ hc hu dis hq d f hd hf V w
  have dp : 0 < d := Nat.mul_pos hc (Finset.prod_pos hu)
  have gp : 0 < d.gcd f := Nat.gcd_pos_of_pos_left _ dp
  have cross : h * f = d * (∏ q ∈ Q, q) := by
    calc
      h * f = h * ((f / d.gcd f) * d.gcd f) := by
        rw [Nat.div_mul_cancel (Nat.gcd_dvd_right d f)]
      _ = ((d / d.gcd f) * d.gcd f) * (∏ q ∈ Q, q) := by rw [hd, hf]; ring
      _ = _ := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left d f)]
  refine ⟨?_, hd ▸ hf ▸ Nat.coprime_div_gcd_div_gcd gp⟩
  have parts : (∏ p ∈ V, ordCompl[2] (1+p)) = ∏ p ∈ U, ordCompl[2] (1+p) := by
    rw [show V = U ∪ Q from rfl, Finset.prod_union dis, Finset.prod_eq_one hq, mul_one]
  have split : 2^w * f = s * ∏ p ∈ V, (1+p) := by
    dsimp only [w, f]
    rw [← parts, pow_add, ← Finset.prod_pow_eq_pow_sum]
    rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib]
    simp only [Nat.ordProj_mul_ordCompl_eq_self]
  rw [← split, mul_left_comm h, cross, show V = U ∪ Q from rfl, Finset.prod_union dis]
  dsimp only [d]
  ring
