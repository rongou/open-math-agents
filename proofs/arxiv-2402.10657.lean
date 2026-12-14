import OMAStatements.S_arxiv_2402_10657

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_arxiv_2402_10657.main := by
  intro ρ hρ hInt hMass
  simp only [OMA.S_arxiv_2402_10657.enclosedMass, OMA.S_arxiv_2402_10657.totalMass,
    OMA.S_arxiv_2402_10657.criticalDensity] at *
  set J := ∫ t in Ioi (0:ℝ), t ^ 2 * ρ t with hJ
  have hπ := Real.pi_pos
  have hJpos : 0 < J := by
    by_contra h; push_neg at h; nlinarith
  -- basic facts
  have hI_nonneg : ∀ r, 0 < r → 0 ≤ ∫ t in (0:ℝ)..r, t ^ 2 * ρ t := by
    intro r hr
    apply intervalIntegral.integral_nonneg hr.le
    intro t ht; exact mul_nonneg (sq_nonneg _) (hρ t ht.1)
  have hI_le_J : ∀ r, 0 < r → (∫ t in (0:ℝ)..r, t ^ 2 * ρ t) ≤ J := by
    intro r hr
    rw [intervalIntegral.integral_of_le hr.le]
    apply setIntegral_mono_set hInt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (sq_nonneg _) (hρ t (le_of_lt ht))
    · exact Filter.Eventually.of_forall (fun t ht => ht.1)
  have hI_le_σ : ∀ σ : ℝ, (∀ t : ℝ, 0 ≤ t → ρ t ≤ σ) → ∀ r, 0 < r →
      (∫ t in (0:ℝ)..r, t ^ 2 * ρ t) ≤ σ * r ^ 3 / 3 := by
    intro σ hσ r hr
    have hint : IntervalIntegrable (fun t => t ^ 2 * ρ t) volume 0 r := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le]
      exact hInt.mono_set Ioc_subset_Ioi_self
    have h2 : (∫ t in (0:ℝ)..r, t ^ 2 * ρ t) ≤ ∫ t in (0:ℝ)..r, σ * t ^ 2 := by
      apply intervalIntegral.integral_mono_on hr.le hint
      · exact (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
      · intro t ht
        have := hσ t ht.1
        nlinarith [sq_nonneg t]
    have h3 : (∫ t in (0:ℝ)..r, σ * t ^ 2) = σ * r ^ 3 / 3 := by
      rw [intervalIntegral.integral_const_mul, integral_pow]; ring
    linarith
  have key : ∀ σ : ℝ, (∀ t : ℝ, 0 ≤ t → ρ t ≤ σ) → ∀ r, 0 < r →
      2 * (4 * Real.pi * ∫ t in (0:ℝ)..r, t ^ 2 * ρ t) / r ≤
        (σ / (3 / (32 * Real.pi * (4 * Real.pi * J) ^ 2))) ^ ((1:ℝ)/3) := by
    intro σ hσ r hr
    set I := ∫ t in (0:ℝ)..r, t ^ 2 * ρ t
    have h0 := hI_nonneg r hr
    have h1 := hI_le_J r hr
    have h2 := hI_le_σ σ hσ r hr
    set x := 2 * (4 * Real.pi * I) / r with hx
    have hx0 : 0 ≤ x := by positivity
    have hq : σ / (3 / (32 * Real.pi * (4 * Real.pi * J) ^ 2)) = 512 * Real.pi ^ 3 * J ^ 2 * σ / 3 := by
      field_simp; ring
    have hI3 : I ^ 3 ≤ J ^ 2 * (σ * r ^ 3 / 3) := by
      have : I ^ 2 ≤ J ^ 2 := pow_le_pow_left₀ h0 h1 2
      have : I ^ 2 * I ≤ J ^ 2 * (σ * r ^ 3 / 3) :=
        mul_le_mul this h2 h0 (sq_nonneg _)
      nlinarith
    have hx3 : x ^ 3 ≤ 512 * Real.pi ^ 3 * J ^ 2 * σ / 3 := by
      rw [hx, div_pow, div_le_iff₀ (by positivity)]
      have : (0:ℝ) < Real.pi ^ 3 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hI3 (le_of_lt (by positivity : (0:ℝ) < 512 * Real.pi ^ 3))]
    rw [hq]
    calc x = (x ^ (3:ℕ)) ^ ((1:ℝ)/3) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hx3 (by norm_num)
  refine ⟨fun σ hσ _ r hr => key σ hσ r hr, fun σ hσ hlt r hr => ⟨key σ hσ r hr, ?_⟩, ?_⟩
  · have hσ0 : 0 ≤ σ := le_trans (hρ 0 le_rfl) (hσ 0 le_rfl)
    have hc : (0:ℝ) < 3 / (32 * Real.pi * (4 * Real.pi * J) ^ 2) := by positivity
    apply Real.rpow_lt_one (div_nonneg hσ0 hc.le) ((div_lt_one hc).mpr hlt) (by norm_num)
  · intro hσ r hr heq
    have h0 := hI_nonneg r hr
    have h1 := hI_le_J r hr
    have h2 := hI_le_σ _ hσ r hr
    set I := ∫ t in (0:ℝ)..r, t ^ 2 * ρ t
    have hr' : r = 8 * Real.pi * I := by
      field_simp at heq; linarith
    have h2' : 512 * Real.pi ^ 3 * J ^ 2 * I ≤ r ^ 3 := by
      rw [le_div_iff₀ (by norm_num), div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h2
      nlinarith [h2]
    rw [hr'] at h2'
    have hIpos : 0 < I := by
      by_contra h; push_neg at h; have : I = 0 := le_antisymm h h0
      rw [this] at hr'; linarith
    have : J ^ 2 ≤ I ^ 2 := by
      have hp : 0 < 512 * Real.pi ^ 3 * I := by positivity
      nlinarith
    have : J ≤ I := by nlinarith
    rw [hr']; nlinarith
