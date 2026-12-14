import OMAReductions.R_wp_dade_s_conjecture_R1_H1_R1

-- Step wp-dade-s-conjecture.R1.H1.R1.H1: hypothesis H1 of reduction wp-dade-s-conjecture.R1.H1.R1
-- H1 := the nilpotent case of the reduced Dade statement.
-- Proof: the case is vacuous. In a finite nilpotent group every Sylow p-subgroup is normal; it is a p-group,
-- so a trivial p-core forces it to be trivial, which contradicts p dividing the order of G.

theorem OMA.solution : OMA.R_wp_dade_s_conjecture_R1_H1_R1.H1 := by
  intro G _ _ hnil p hp hv hcore P _ _ χ _ d _
  exfalso
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨S⟩ : Nonempty (Sylow p G) := inferInstance
  have hdvd : p ∣ Nat.card G := by
    by_contra h
    rw [padicValNat.eq_zero_of_not_dvd h] at hv
    omega
  have hN : (S : Subgroup G).Normal := inferInstance
  exact S.ne_bot_of_dvd_card hdvd (hcore S hN S.isPGroup')
