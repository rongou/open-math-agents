import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2_H1_R3
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0b255468236cc12885629528c3dc5ada1aa75e68/proofs/Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H3.R2.H1.R3.H3.lean (via LTS Wiki)
-- adapted from proofs/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R2.H2.R3.H3.lean by @dogaozden

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R2.H2.R3.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R2.H2.R3
-- Credit: @dogaozden

namespace ODStep_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H2_R3_H3

open EuclideanGeometry 
open scoped BigOperators Classical

theorem leaf : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2_H1_R3.H3 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2_H1_R3.H3
  intro a p r ha hp hr hpr hdvd
  have hodd : ∀ x : ℕ, x.Prime → x ∣ 2 ^ a + 1 → 3 ≤ x := by
    intro x hx hxd
    have h2 := hx.two_le
    by_contra hlt
    have hx2 : x = 2 := by omega
    subst hx2
    have h2a : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    have : 2 ∣ 1 := (Nat.dvd_add_right h2a).mp hxd
    omega
  have hp3 := hodd p hp (dvd_trans (Dvd.intro r rfl) hdvd)
  have hr3 := hodd r hr (dvd_trans (Dvd.intro_left p rfl) hdvd)
  have hle : p * r ≤ 2 ^ a + 1 := Nat.le_of_dvd (by positivity) hdvd
  refine ⟨le_min hp3 hr3, ?_⟩
  rcases lt_or_gt_of_ne hpr with h | h
  · rw [min_eq_left h.le]
    calc p ^ 2 = p * p := by ring
      _ < p * r := by nlinarith
      _ ≤ _ := hle
  · rw [min_eq_right h.le]
    calc r ^ 2 = r * r := by ring
      _ < p * r := by nlinarith
      _ ≤ _ := hle

end ODStep_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H2_R3_H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2_H1_R3.H3 := ODStep_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H2_R3_H3.leaf
