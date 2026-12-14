import OMAReductions.R_Erdos889_erdos_889_variants_general_R1

open Finset in
theorem OMA.solution : OMA.R_Erdos889_erdos_889_variants_general_R1.H2 := by
  intro l n k
  unfold Erdos889.v
  refine (card_le_card_sdiff_add_card ..).trans ((add_le_add ((card_le_card (t := Ioc k (l + k)) fun p hp => ?_).trans (by simp)) le_rfl).trans_eq (add_comm _ _))
  simp [add_assoc] at hp
  obtain ⟨⟨⟨hp, h, h0⟩, h1⟩, h3⟩ := hp
  obtain ⟨i, hi, h2⟩ := h3 hp h h0
  have := Nat.le_of_dvd (by omega) (Nat.dvd_sub h h2)
  have := hp.pos
  simp only [mem_Ioc]
  by_contra
  exact h1 (k - p) (by omega) (by simpa [show n + (l + k) - p = n + (l + (k - p)) by omega] using Nat.dvd_sub h (dvd_refl p))
