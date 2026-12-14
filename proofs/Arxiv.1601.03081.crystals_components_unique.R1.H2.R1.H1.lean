import OMAReductions.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1

-- Shorter proof of step Arxiv.1601.03081.crystals_components_unique.R1.H2.R1.H1
-- Credit: @oskarasi

theorem OMA.solution : OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1.H1 := by
  intro a b c d ha hc h hn
  obtain ⟨x, y, hxy, hx, hy⟩ := Nat.exists_coprime a c
  have g1 : 1 < Nat.gcd a c := by
    have := Nat.gcd_pos_of_pos_left c ha; unfold Nat.Coprime at hn; omega
  generalize Nat.gcd a c = g at *
  subst hx hy
  have e : x * b = y * d := Nat.eq_of_mul_eq_mul_left (by omega : 0 < g) (by linarith)
  obtain ⟨z, rfl⟩ := hxy.symm.dvd_of_dvd_mul_left ⟨d, e⟩
  exact ⟨g, x, y, z, g1, by ring, by ring, rfl, Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mul_pos_right hc) (by linarith), hxy⟩
