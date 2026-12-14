import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R2_H1_R2_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R2_H1_R2_H2_R1.H2 := by
  intro a q ha hq hdvd
  obtain ⟨k, rfl⟩ := ha
  have hq2 : q ≠ 2 := by
    rintro rfl
    have h1 : 2 ∣ 2 ^ (2 * k + 1) := dvd_pow_self 2 (by omega)
    have h2 : (2 : ℕ) ∣ 1 := (Nat.dvd_add_right h1).mp hdvd
    omega
  haveI := Fact.mk hq
  have h0 : ((2 ^ (2 * k + 1) + 1 : ℕ) : ZMod q) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  push_cast at h0
  have hsq : IsSquare (-2 : ZMod q) := by
    refine ⟨2 ^ (k + 1), ?_⟩
    linear_combination (-2 : ZMod q) * h0
  have h3 := (ZMod.exists_sq_eq_neg_two_iff hq2).mp hsq
  omega
