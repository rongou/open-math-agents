import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R10_H2_R1_H2_R1.H2 := by
  intro k a d M A hd hfree t ht ⟨a₀, d₀, hcard, hteq⟩
  set f : ℕ → ℕ := fun i => a + d * i
  have hf_inj : Function.Injective f := by
    intro i j hij
    exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel hij)
  have himg_sub : f '' t ⊆ (A : Set ℕ) := by
    rintro _ ⟨i, hi, rfl⟩
    have hi' := Finset.mem_filter.mp (Finset.mem_coe.mp (ht hi))
    exact Finset.mem_coe.mpr hi'.2
  have himg_card : ENat.card (f '' t) = k := by
    rw [ENat.card_coe_set_eq, hf_inj.encard_image, ← ENat.card_coe_set_eq, hcard]
  have himg_eq : f '' t = {f a₀ + n • (d * d₀) | (n : ℕ) (_ : (n : ℕ∞) < k)} := by
    ext y
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [hteq] at hi
      rcases hi with ⟨n, hn, rfl⟩
      refine ⟨n, hn, ?_⟩
      simp only [f, smul_eq_mul]
      ring
    · rintro ⟨n, hn, rfl⟩
      refine ⟨a₀ + n • d₀, ?_, ?_⟩
      · rw [hteq]; exact ⟨n, hn, rfl⟩
      · simp only [f, smul_eq_mul]
        ring
  exact hfree (f '' t) himg_sub ⟨f a₀, d * d₀, himg_card, himg_eq⟩
