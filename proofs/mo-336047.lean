import OMAStatements.S_mo_336047

theorem OMA.solution : type_of% @OMA.S_mo_336047.main := by
  constructor
  · intro A B _ _ N_s N_s1 N_s2 M_s M_s1 M_s2 R E₁ E₂ C C_R C₁ C₂
      hC hCR hC1 hC2 hN1 hN2 hM1 hM2 hRmul hRE1 hRE2 hRbound hE1bound hE2bound hprod f g
    have hfg : f * g = R (E₁ f * E₂ g) := by
      rw [hRmul, hRE1, hRE2]
    calc M_s (f * g)
        = M_s (R (E₁ f * E₂ g)) := by rw [hfg]
      _ ≤ C_R * N_s (E₁ f * E₂ g) := hRbound (E₁ f * E₂ g)
      _ ≤ C_R * (C * N_s1 (E₁ f) * N_s2 (E₂ g)) :=
          mul_le_mul_of_nonneg_left (hprod (E₁ f) (E₂ g)) hCR
      _ ≤ C_R * (C * (C₁ * M_s1 f) * (C₂ * M_s2 g)) := by
          apply mul_le_mul_of_nonneg_left _ hCR
          have h1 : C * N_s1 (E₁ f) ≤ C * (C₁ * M_s1 f) :=
            mul_le_mul_of_nonneg_left (hE1bound f) hC
          have h2 : 0 ≤ C * N_s1 (E₁ f) := mul_nonneg hC (hN1 (E₁ f))
          have h3 : 0 ≤ C₂ * M_s2 g := mul_nonneg hC2 (hM2 g)
          exact mul_le_mul h1 (hE2bound g) (hN2 (E₂ g)) (mul_nonneg hC (mul_nonneg hC1 (hM1 f)))
      _ = (C_R * C * C₁ * C₂) * M_s1 f * M_s2 g := by ring
  · intro X Ω 𝒜₀ 𝒜₁ 𝒜₂ N_s N_s1 N_s2 C hC hNs hN1 hN2 hclosed hprod f g hf_ext hg_ext
    let S₀ : Set ℝ := {r : ℝ | ∃ H ∈ 𝒜₀, (∀ x : Ω, H x.1 = (f * g) x) ∧ r = N_s H}
    let S₁ : Set ℝ := {r : ℝ | ∃ F ∈ 𝒜₁, (∀ x : Ω, F x.1 = f x) ∧ r = N_s1 F}
    let S₂ : Set ℝ := {r : ℝ | ∃ G ∈ 𝒜₂, (∀ x : Ω, G x.1 = g x) ∧ r = N_s2 G}
    change sInf S₀ ≤ C * sInf S₁ * sInf S₂
    have hS0_bdd : BddBelow S₀ := ⟨0, by rintro r ⟨H, _, _, rfl⟩; exact hNs H⟩
    have hS1_bdd : BddBelow S₁ := ⟨0, by rintro r ⟨F, _, _, rfl⟩; exact hN1 F⟩
    have hS2_bdd : BddBelow S₂ := ⟨0, by rintro r ⟨G, _, _, rfl⟩; exact hN2 G⟩
    have hS1_ne : S₁.Nonempty := by
      rcases hf_ext with ⟨F, hF, hFeq⟩
      exact ⟨N_s1 F, F, hF, hFeq, rfl⟩
    have hS2_ne : S₂.Nonempty := by
      rcases hg_ext with ⟨G, hG, hGeq⟩
      exact ⟨N_s2 G, G, hG, hGeq, rfl⟩
    have hb_nonneg : 0 ≤ sInf S₁ := le_csInf hS1_ne (by rintro r ⟨F, _, _, rfl⟩; exact hN1 F)
    have hc_nonneg : 0 ≤ sInf S₂ := le_csInf hS2_ne (by rintro r ⟨G, _, _, rfl⟩; exact hN2 G)
    have hpair : ∀ r₁ ∈ S₁, ∀ r₂ ∈ S₂, sInf S₀ ≤ C * r₁ * r₂ := by
      rintro r₁ ⟨F, hF, hFeq, rfl⟩ r₂ ⟨G, hG, hGeq, rfl⟩
      have hmem0 : N_s (F * G) ∈ S₀ := by
        refine ⟨F * G, hclosed F hF G hG, fun x => ?_, rfl⟩
        change F x.1 * G x.1 = f x * g x
        rw [hFeq x, hGeq x]
      exact le_trans (csInf_le hS0_bdd hmem0) (hprod F hF G hG)
    by_contra hlt
    push_neg at hlt
    rcases eq_or_lt_of_le hC with rfl | hCpos
    · rcases hS1_ne with ⟨r₁, hr₁⟩
      rcases hS2_ne with ⟨r₂, hr₂⟩
      have := hpair r₁ hr₁ r₂ hr₂
      linarith
    · let a := sInf S₀
      let b := sInf S₁
      let c := sInf S₂
      let ε := a - C * b * c
      have hε : 0 < ε := sub_pos.mpr hlt
      let δ := min 1 (ε / (2 * C * (b + c + 2)))
      have hdenom : 0 < 2 * C * (b + c + 2) := by positivity
      have hδpos : 0 < δ := lt_min one_pos (div_pos hε hdenom)
      have hδ1 : δ ≤ 1 := min_le_left _ _
      have hδ2 : δ ≤ ε / (2 * C * (b + c + 2)) := min_le_right _ _
      rcases exists_lt_of_csInf_lt hS1_ne (lt_add_of_pos_right b hδpos) with ⟨r₁, hr₁, hr₁lt⟩
      rcases exists_lt_of_csInf_lt hS2_ne (lt_add_of_pos_right c hδpos) with ⟨r₂, hr₂, hr₂lt⟩
      have hr₁_nonneg : 0 ≤ r₁ := by rcases hr₁ with ⟨F, _, _, rfl⟩; exact hN1 F
      have hr₂_nonneg : 0 ≤ r₂ := by rcases hr₂ with ⟨G, _, _, rfl⟩; exact hN2 G
      have hbound := hpair r₁ hr₁ r₂ hr₂
      have hprod_lt : C * r₁ * r₂ < C * (b + δ) * (c + δ) := by
        have h1 : C * r₁ < C * (b + δ) := mul_lt_mul_of_pos_left hr₁lt hCpos
        have h2 : 0 ≤ C * r₁ := mul_nonneg hCpos.le hr₁_nonneg
        have h3 : 0 < c + δ := by linarith
        nlinarith
      have hexpand : C * (b + δ) * (c + δ) = C * b * c + C * δ * (b + c + δ) := by ring
      have herr : C * δ * (b + c + δ) < ε := by
        have h1 : C * δ * (b + c + δ) ≤ C * δ * (b + c + 2) := by
          have : 0 ≤ C * δ := by positivity
          nlinarith
        have h2 : C * δ * (b + c + 2) ≤ ε / 2 := by
          have hmul := mul_le_mul_of_nonneg_left hδ2 (show (0 : ℝ) ≤ C * (b + c + 2) by positivity)
          have hcancel : C * (b + c + 2) * (ε / (2 * C * (b + c + 2))) = ε / 2 := by
            have hC0 : C ≠ 0 := hCpos.ne'
            have hbc0 : b + c + 2 ≠ 0 := by linarith
            field_simp
          linarith
        linarith
      linarith
