import OMAStatements.S_mo_390325
open Polynomial OMA.S_mo_390325

theorem OMA.solution : type_of% @OMA.S_mo_390325.main := by
  refine ⟨by norm_num, ?_, ?_⟩
  · rintro ⟨a, b, c⟩ h
    simp only [jetLen, atP] at *
    split_ifs <;> simp_all
  · rintro ⟨⟨a, b, c⟩, ⟨a', b', c'⟩, h, hp⟩
    simp only [atP] at hp
    rw [X_pow_dvd_iff] at h
    have e : onJet ⟨a, b, c⟩ * onJet ⟨a', b', c'⟩ = C (a*a') + C (a*b'+b*a')*X
        + C (a*c'+b*b'+c*a')*X^2 + C (b*c'+c*b')*X^3 + C (c*c')*X^4 := by
      simp only [onJet, C_mul, C_add]; ring
    rw [e] at h
    have h0 := h 0 (by norm_num)
    have h1 := h 1 (by norm_num)
    have h2 := h 2 (by norm_num)
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h0 h1 h2
    norm_num at h0 h1 h2
    rcases h0 with ha | ha
    · subst ha
      have hb : b ≠ 0 := by intro hb; apply hp; simp [hb]
      have : a' = 0 := by simpa [hb] using h1
      subst this
      have : b' = 0 := by simpa [hb] using h2
      subst this
      simp at hp
    · subst ha
      have hb : b' ≠ 0 := by intro hb; apply hp; simp [hb]
      have : a = 0 := by simpa [hb] using h1
      subst this
      have : b = 0 := by simpa [hb] using h2
      subst this
      simp at hp
