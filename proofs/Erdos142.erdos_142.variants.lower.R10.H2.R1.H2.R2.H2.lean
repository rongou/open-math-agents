import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10_H2_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R10_H2_R1_H2_R2.H2 := by
  intro k a d M A hd hA s hs hap
  let f := fun i : ℕ => a + d * i
  have hinj : Function.Injective f := by
    intro i j hij
    exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel hij)
  apply hA (f '' s)
  · rintro _ ⟨i, hi, rfl⟩
    exact (Finset.mem_filter.mp (hs hi)).2
  obtain ⟨b, e, hcard, hterms⟩ := hap
  refine ⟨f b, d * e, ?_, ?_⟩
  · change (f '' s).encard = _
    exact (hinj.encard_image s).trans hcard
  · rw [hterms]
    ext x
    constructor
    · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩
      exact ⟨n, hn, by simp [f, smul_eq_mul] <;> ring⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨b + n • e, ⟨n, hn, rfl⟩, by simp [f, smul_eq_mul] <;> ring⟩
