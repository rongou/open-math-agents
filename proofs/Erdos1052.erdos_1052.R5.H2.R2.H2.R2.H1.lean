import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R2_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R5_H2_R2_H2_R2.H1 := by
  intro s f q hq hsq
  have hd : q ∣ s.prod f := dvd_trans (by simp [pow_two]) hsq
  obtain ⟨p, hp, hfp⟩ := (hq.prime.dvd_finsetProd_iff f).mp hd
  by_cases hrest : q ∣ (s.erase p).prod f
  · obtain ⟨r, hr, hfr⟩ := (hq.prime.dvd_finsetProd_iff f).mp hrest
    obtain ⟨hne, hrs⟩ := Finset.mem_erase.mp hr
    exact Or.inr ⟨p, hp, r, hrs, hne.symm, hfp, hfr⟩
  · rw [← Finset.mul_prod_erase s f hp] at hsq
    exact Or.inl ⟨p, hp, hq.prime.pow_dvd_of_dvd_mul_right 2 hrest hsq⟩
