import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
/- References:
None beyond Mathlib.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  classical
  intro c _ _
  refine ⟨0, 0, ?_⟩
  intro a S
  dsimp only
  intro _ _ _ _ hprimes _
  apply le_of_eq
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro q hq
  obtain ⟨_, _, s, o, hodd, _, _, _, _, hrun, _, j, hj, _, _, hjs⟩ :=
    Finset.mem_filter.mp hq
  have hp := (hprimes _ (hrun (j + 2) (by omega) (by omega))).1
  have hsq : 2 ^ (j + 2) * o + 1 = (2 * o + 1) * (2 * o + 1) := by
    rw [pow_add, ← hj]
    ring
  rw [hsq] at hp
  have hd : 2 * o + 1 ∣ (2 * o + 1) * (2 * o + 1) := dvd_mul_right .. 
  have ho := hodd.pos
  rcases (Nat.dvd_prime hp).mp hd with h | h
  · omega
  · nlinarith
