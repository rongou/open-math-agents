import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R3.H1 := by
  intro P r e hP hr hr2 hrP he hdvd
  have := Fact.mk hP
  have := hr.two_le
  have hPr : P ≠ r := by
    rintro rfl
    exact hP.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_pow_self _ (by omega : e ≠ 0))).mp (by rwa [add_comm] at hdvd)))
  set x : ZMod P := (r : ZMod P) with hx
  have hxe : x ^ e = -1 := by
    have h : ((1 + r ^ e : ℕ) : ZMod P) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at h
    linear_combination h
  have h2e : x ^ (2 * e) = 1 := by rw [pow_mul', hxe]; norm_num
  have hne1 : (-1 : ZMod P) ≠ 1 := fun h => by
    have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 P).mp (by push_cast; linear_combination -h))
    omega
  set o := orderOf x with ho
  have hodvd : o ∣ 2 * e := orderOf_dvd_of_pow_eq_one h2e
  have hnot : ¬ o ∣ e := fun h => hne1 (hxe ▸ orderOf_dvd_iff_pow_eq_one.mp h)
  have hoeven : Even o := by
    by_contra hodd
    exact hnot ((Nat.coprime_two_right.mpr (Nat.not_even_iff_odd.mp hodd)).dvd_of_dvd_mul_left hodvd)
  obtain ⟨d, hd⟩ : ∃ d, o = 2 * d := ⟨o / 2, (Nat.two_mul_div_two_of_even hoeven).symm⟩
  obtain ⟨m, hm⟩ : d ∣ e := Nat.dvd_of_mul_dvd_mul_left (by norm_num) (hd ▸ hodvd)
  obtain ⟨k, hk⟩ : Odd m := by
    by_contra hme
    obtain ⟨j, hj⟩ := Nat.not_odd_iff_even.mp hme
    exact hnot ⟨j, by rw [hm, hd, hj]; ring⟩
  refine ⟨d, k, ?_, hd, by rw [hm, hk]⟩
  by_contra hd2
  have := (isOfFinOrder_iff_pow_eq_one.mpr ⟨2 * e, by omega, h2e⟩).orderOf_pos
  have hd1 : d = 1 := by omega
  have h2 := pow_orderOf_eq_one x
  rw [← ho, hd, hd1] at h2
  have hfac : (x - 1) * (x + 1) = 0 := by linear_combination h2
  rcases mul_eq_zero.mp hfac with h | h
  · rw [ho, sub_eq_zero.mp h, orderOf_one] at hd
    omega
  · have h' : ((r + 1 : ℕ) : ZMod P) = 0 := by push_cast; rw [← hx]; exact h
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp h')
    have := hP.even_iff.mp (show P = r + 1 by omega ▸ (hr.odd_of_ne_two hr2).add_one)
    omega
