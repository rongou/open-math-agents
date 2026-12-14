import OMAReductions.R_Erdos288_erdos_288_variants_i2_card_eq_1_R1

-- Credit: @FransDevelopment
-- First proof by @ivillar. Earlier shortenings by @VestigeClub and @sntntHb.

theorem OMA.solution : OMA.R_Erdos288_erdos_288_variants_i2_card_eq_1_R1.H1 := by
  intro r d
  refine ⟨fun ⟨z, hz⟩ => ?_, fun ⟨h, k, hk⟩ => ⟨k, ?_⟩⟩
  -- Translating −1/d by an integer leaves the reduced denominator unchanged.
  · have h : r.den = (d : ℕ) := by
      rw [eq_sub_iff_add_eq.mpr hz, Rat.intCast_sub_den]
      exact Rat.inv_natCast_den_of_pos d.pos
    refine ⟨h, z, ?_⟩
    rw [← r.num_div_den, h] at hz
    field_simp at hz
    rw [h]
    exact_mod_cast (show (r.num : ℚ) + 1 = d * z by linarith)
  · have : (r.num : ℚ) + 1 = d * k := by exact_mod_cast h ▸ hk
    rw [← r.num_div_den, h]; field_simp; linarith
