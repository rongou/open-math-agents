import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3_H2_R2

-- Step Erdos396.erdos_396.R2.H2.R3.H2.R3.H2.R2.H2.R2.H2: hypothesis H2 of reduction Erdos396.erdos_396.R2.H2.R3.H2.R3.H2.R2.H2.R2
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3_H2_R2.H2 := by
  intro p n hp hdvd
  haveI := Fact.mk hp
  rw [Nat.centralBinom_eq_two_mul_choose] at hdvd
  have hne : Nat.choose (2 * n) n ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hv : 1 ≤ padicValNat p (Nat.choose (2 * n) n) :=
    (padicValNat_dvd_iff_le hne).mp (by rwa [pow_one])
  have hk := sub_one_mul_padicValNat_choose_eq_sub_sum_digits' (p := p) (k := n) (n := n)
  rw [show n + n = 2 * n by ring] at hk
  have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
  have h2 : 1 * 1 ≤ (p - 1) * padicValNat p (Nat.choose (2 * n) n) := Nat.mul_le_mul hp1 hv
  omega
