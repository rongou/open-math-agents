import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H1_R2

-- Step Erdos1052.erdos_1052.R2.H1.R3.H2.R1.H1.R3.H1.R2.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R2.H1.R3.H2.R1.H1.R3.H1.R2
-- Credit: @dogaozden

namespace ODStep_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H1_R2_H3

open EuclideanGeometry 
open scoped BigOperators Classical

theorem leaf : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H1_R2.H3 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H1_R2.H3
  intro a ha
  have h2a : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
  have hn : ¬ 2 ∣ 1 + 2 ^ a := by
    intro h
    have : 2 ∣ 1 := (Nat.dvd_add_left h2a).mp h
    omega
  refine ⟨Nat.factorization_eq_zero_of_not_dvd hn, ?_⟩
  obtain ⟨k, hk⟩ := h2a
  exact ⟨k, by omega⟩

end ODStep_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H1_R2_H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H1_R2.H3 := ODStep_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H1_R2_H3.leaf
