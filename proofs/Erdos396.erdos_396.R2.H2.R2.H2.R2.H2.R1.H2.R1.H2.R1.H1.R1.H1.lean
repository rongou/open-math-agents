import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1

-- Step Erdos396.erdos_396.R2.H2.R3.H2.R4.H2.R41.H3.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R3.H2.R4.H2.R41.H3.R1
-- Original proof credit: @weed1231
-- p ∣ n - i with i ≤ n gives i ≡ n [MOD p], and i % p = i since i < p.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.H1 :=
  fun _ _ _ a b h => Eq.trans ((Nat.modEq_iff_dvd' b).2 h).symm (Nat.mod_eq_of_lt a)
