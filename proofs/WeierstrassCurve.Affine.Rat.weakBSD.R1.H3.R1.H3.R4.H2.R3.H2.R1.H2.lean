import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R3_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R3_H2_R1.H2 := by
  intro A _ _ x h2 hdiv
  haveI := Fintype.ofFinite A
  have hn : Fintype.card A ≠ 0 := Fintype.card_ne_zero
  obtain ⟨a, b, hb, hab⟩ := Nat.exists_eq_two_pow_mul_odd hn
  obtain ⟨y, hy⟩ := hdiv a
  have h0 : b • x = 0 := by
    rw [← hy, ← mul_nsmul, ← hab]
    exact card_nsmul_eq_zero
  obtain ⟨c, hc⟩ := hb
  have : x = b • x := by
    rw [hc, add_nsmul, mul_nsmul, h2]
    simp
  rw [this, h0]
