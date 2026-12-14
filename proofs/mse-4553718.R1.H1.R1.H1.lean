import OMAReductions.R_mse_4553718_R1_H1_R1

-- Step mse-4553718.R1.H1.R1.H1: the order of 2 modulo 2n - 1 is positive

open OMA.R_mse_4553718_R1_H1_R1

theorem OMA.solution : OMA.R_mse_4553718_R1_H1_R1.H1 := by
  intro n hn
  obtain ⟨m, hm⟩ : ∃ m, m = 2 * n - 1 := ⟨_, rfl⟩
  rw [← hm]
  have : NeZero m := ⟨by omega⟩
  have hodd : Nat.Coprime 2 m := by
    rw [Nat.coprime_two_left]
    exact ⟨n - 1, by omega⟩
  have h := orderOf_pos (ZMod.unitOfCoprime 2 hodd)
  rw [← orderOf_units, ZMod.coe_unitOfCoprime] at h
  exact_mod_cast h
