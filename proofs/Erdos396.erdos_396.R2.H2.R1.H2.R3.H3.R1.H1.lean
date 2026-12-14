import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R1.H1 :=
  fun n p i r h _ ⟨c, k⟩ => by
    rw [pow_succ', ← Nat.div_div_eq_div_mul, k, show n = i + p * c by omega, Nat.add_mul_div_left _ _ h.pos, Nat.mul_div_cancel_left _ h.pos, Nat.div_eq_of_lt h, zero_add]
