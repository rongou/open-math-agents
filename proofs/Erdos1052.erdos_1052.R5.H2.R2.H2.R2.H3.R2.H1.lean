import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R2_H2_R2_H3_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R5_H2_R2_H2_R2_H3_R2.H1 := by
  intro q p e hq h2 hdiv
  haveI := Fact.mk hq
  haveI : Fact (2 < q) := ⟨h2⟩
  have hne1 : (-1 : ZMod q) ≠ 1 := ZMod.neg_one_ne_one
  have hx : ((p : ZMod q)) ^ e = -1 := by
    have h0 : (((1 + p ^ e : ℕ)) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
    push_cast at h0
    linear_combination h0
  have he : e ≠ 0 := by
    intro h
    rw [h, pow_zero] at hx
    exact hne1 hx.symm
  have h2e : ((p : ZMod q)) ^ (2 * e) = 1 := by
    rw [pow_mul', hx, neg_one_sq]
  have hfin : IsOfFinOrder ((p : ZMod q)) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨2 * e, by omega, h2e⟩
  have ho : 0 < orderOf ((p : ZMod q)) := hfin.orderOf_pos
  have hdvd2 : orderOf ((p : ZMod q)) ∣ 2 * e := orderOf_dvd_of_pow_eq_one h2e
  have hndvd : ¬ orderOf ((p : ZMod q)) ∣ e := by
    intro h
    have h1 := orderOf_dvd_iff_pow_eq_one.mp h
    rw [hx] at h1
    exact hne1 h1
  rcases Nat.even_or_odd (orderOf ((p : ZMod q))) with heven | hodd
  · obtain ⟨d, hd⟩ := heven
    have hdpos : 0 < d := by omega
    obtain ⟨k, hk⟩ := hdvd2
    have hke : e = d * k := by
      have h3 : 2 * e = 2 * (d * k) := by rw [hk, hd]; ring
      exact Nat.eq_of_mul_eq_mul_left (by norm_num) h3
    have hkodd : Odd k := by
      rcases Nat.even_or_odd k with ⟨j, hj⟩ | hko
      · exfalso
        apply hndvd
        exact ⟨j, by rw [hke, hj, hd]; ring⟩
      · exact hko
    have hxd : ((p : ZMod q)) ^ d = -1 := by
      have hsq : ((p : ZMod q)) ^ d * ((p : ZMod q)) ^ d = 1 := by
        rw [← pow_add, ← hd, pow_orderOf_eq_one]
      rcases mul_self_eq_one_iff.mp hsq with h1 | h1
      · exfalso
        have hle := orderOf_le_of_pow_eq_one hdpos h1
        omega
      · exact h1
    refine ⟨d, hdpos, ⟨k, hke⟩, ?_, by omega, ?_⟩
    · rw [hke, Nat.mul_div_cancel_left k hdpos]
      exact hkodd
    · apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      rw [hxd]
      ring
  · exfalso
    exact hndvd ((Odd.coprime_two_right hodd).dvd_of_dvd_mul_left hdvd2)
