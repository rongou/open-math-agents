import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R3

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R3.H1 := by
  intro k n p m hp hkn hkp h
  by_cases hex : ∃ i ∈ range (k+1), p ∣ n-i
  · rcases hex with ⟨i,hi,hd⟩
    rw [sum_eq_single_of_mem i hi fun j hj hij => padicValNat.eq_zero_of_not_dvd fun hd' => ?_]
    · exact h i (by simpa using hi)
    simp at hi hj
    have := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_sub hd hd') (by omega)
    have := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_sub hd' hd) (by omega)
    omega
  · simp_all [sum_eq_zero]
