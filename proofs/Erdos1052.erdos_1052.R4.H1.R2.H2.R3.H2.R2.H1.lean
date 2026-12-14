import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3_H2_R2.H1 := by
  classical
  intro S f p hp hsquare
  have hprod : p ∣ ∏ q ∈ S, f q :=
    dvd_trans (by rw [pow_two]; exact dvd_mul_right p p) hsquare
  obtain ⟨q, hq, hdq⟩ := (hp.prime.dvd_finsetProd_iff f).mp hprod
  by_cases hrest : p ∣ ∏ r ∈ S.erase q, f r
  · obtain ⟨r, hr, hdr⟩ := (hp.prime.dvd_finsetProd_iff f).mp hrest
    obtain ⟨hrq, hrS⟩ := Finset.mem_erase.mp hr
    exact Or.inr ⟨q, hq, r, hrS, hrq.symm, hdq, hdr⟩
  · refine Or.inl ⟨q, hq, ?_⟩
    rw [← Finset.mul_prod_erase S f hq] at hsquare
    exact ((hp.coprime_iff_not_dvd.mpr hrest).pow_left 2).dvd_of_dvd_mul_right hsquare
