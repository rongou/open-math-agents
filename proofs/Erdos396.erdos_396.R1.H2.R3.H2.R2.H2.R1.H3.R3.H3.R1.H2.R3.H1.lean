import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R3_H3_R1_H2_R3
import Mathlib

/-! Writing `m = p q` with `q ≠ 0`, `v_p(p q) = v_p(p) + v_p(q) = 1 + v_p(q)` and `m / p = q`. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R3_H3_R1_H2_R3.H1 := by
  intro m p hp hd hm
  have := Fact.mk hp
  obtain ⟨q, rfl⟩ := hd
  have hq : q ≠ 0 := by rintro rfl; simp at hm
  rw [Nat.mul_div_cancel_left q hp.pos, padicValNat.mul hp.ne_zero hq, padicValNat.self hp.one_lt]
  ring
