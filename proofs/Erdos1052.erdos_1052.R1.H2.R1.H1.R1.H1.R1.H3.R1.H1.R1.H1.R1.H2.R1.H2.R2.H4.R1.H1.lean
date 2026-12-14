import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R2_H4_R1
import Mathlib

/-!
# Product criterion for unitary perfect numbers

The unitary-divisor sum identities were formalized by @adammcarter in
`Erdos1052.erdos_1052.R1`.
-/

open OMA.R_Erdos1052_erdos_1052_R1 (sum_udiv_eq_prod sum_udiv_eq_sum_proper_add) in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R2_H4_R1.H1 := by
  intro n
  unfold Erdos1052.IsUnitaryPerfect
  by_cases hn : 0 < n
  · rw [← sum_udiv_eq_prod hn.ne', sum_udiv_eq_sum_proper_add hn.ne', two_mul]
    simp [hn]
  · simp [hn]
