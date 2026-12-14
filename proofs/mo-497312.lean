import OMAStatements.S_mo_497312

section

open Filter Topology

private lemma norm_exp_neg_two_pi_I_real (r : ℝ) :
    ‖Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ))‖ = 1 := by
  have h : -2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) = ↑(-2 * Real.pi * r) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma norm_term_eq (g : ℤ → ℂ) (n : ℤ) (x : ℝ) :
    ‖g n * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))‖ = ‖g n‖ := by
  have h : -2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (x : ℂ) =
      -2 * (Real.pi : ℂ) * Complex.I * (((n : ℝ) * x : ℝ) : ℂ) := by
    push_cast
    ring
  rw [norm_mul, h, norm_exp_neg_two_pi_I_real, mul_one]

private def equivFinProdInt (N : ℕ) (hN : 0 < N) : Fin N × ℤ ≃ ℤ where
  toFun p := (p.1 : ℤ) + p.2 * (N : ℤ)
  invFun n :=
    (⟨(n % (N : ℤ)).toNat, by
      have hpos : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr hN
      have h1 : 0 ≤ n % (N : ℤ) := Int.emod_nonneg n (ne_of_gt hpos)
      have h2 : n % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos n hpos
      omega⟩,
      n / (N : ℤ))
  left_inv p := by
    rcases p with ⟨⟨u, hu⟩, k⟩
    ext
    · simp only
      have hpos : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr hN
      have hmod : ((u : ℤ) + k * (N : ℤ)) % (N : ℤ) = (u : ℤ) := by
        rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (Int.natCast_nonneg u) (by exact_mod_cast hu)]
      rw [hmod]
      exact Int.toNat_natCast u
    · simp only
      have hpos : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr hN
      rw [Int.add_mul_ediv_right _ _ (ne_of_gt hpos),
          Int.ediv_eq_zero_of_lt (Int.natCast_nonneg u) (by exact_mod_cast hu), zero_add]
  right_inv n := by
    simp only
    have hpos : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr hN
    have h1 : 0 ≤ n % (N : ℤ) := Int.emod_nonneg n (ne_of_gt hpos)
    rw [Int.toNat_of_nonneg h1, mul_comm, Int.emod_add_mul_ediv]

private lemma dft_eq_fourier (g : ℤ → ℂ) (hg : Summable (fun n : ℤ => ‖g n‖))
    (N : ℕ) (hN : 0 < N) (α : Fin N) :
    (∑ u : Fin N,
      (∑' k : ℤ, g ((u : ℤ) + k * (N : ℤ))) *
        Complex.exp (-2 * Real.pi * Complex.I * ((α : ℂ) * (u : ℂ) / (N : ℂ)))) =
    ∑' n : ℤ, g n * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * ((α : ℂ) / (N : ℂ))) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
  have hsum : Summable (fun n : ℤ =>
      g n * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * ((α : ℂ) / (N : ℂ)))) := by
    apply Summable.of_norm
    refine hg.congr (fun n => ?_)
    have h := norm_term_eq g n ((α : ℝ) / (N : ℝ))
    simpa only [Complex.ofReal_div, Complex.ofReal_natCast] using h.symm
  let e := equivFinProdInt N hN
  rw [← e.tsum_eq]
  have hterm : ∀ p : Fin N × ℤ,
      g (e p) * Complex.exp (-2 * Real.pi * Complex.I * ((e p : ℤ) : ℂ) * ((α : ℂ) / (N : ℂ))) =
      g ((p.1 : ℤ) + p.2 * (N : ℤ)) *
        Complex.exp (-2 * Real.pi * Complex.I * ((α : ℂ) * (p.1 : ℂ) / (N : ℂ))) := by
    intro ⟨u, k⟩
    simp only [e, equivFinProdInt, Equiv.coe_fn_mk]
    congr 1
    have hexp :
        -2 * (Real.pi : ℂ) * Complex.I * ((((u : ℤ) + k * (N : ℤ)) : ℤ) : ℂ) * ((α : ℂ) / (N : ℂ)) =
        -2 * (Real.pi : ℂ) * Complex.I * ((α : ℂ) * (u : ℂ) / (N : ℂ)) +
          (((-k * (α : ℤ)) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      field_simp [hN0]
      ring
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp_rw [hterm]
  have hsum_prod : Summable (fun p : Fin N × ℤ =>
      g ((p.1 : ℤ) + p.2 * (N : ℤ)) *
        Complex.exp (-2 * Real.pi * Complex.I * ((α : ℂ) * (p.1 : ℂ) / (N : ℂ)))) := by
    have h1 := (e.summable_iff).mpr hsum
    refine h1.congr (fun p => ?_)
    exact hterm p
  rw [hsum_prod.tsum_prod' (fun b => hsum_prod.prod_factor b), tsum_fintype]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  simp only [tsum_mul_right]

private lemma continuous_fourier (g : ℤ → ℂ) (hg : Summable (fun n : ℤ => ‖g n‖)) :
    Continuous (fun x : ℝ =>
      ∑' n : ℤ, g n * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))) := by
  refine continuous_tsum (fun n => by fun_prop) hg (fun n x => ?_)
  rw [norm_term_eq]

private lemma riemann_sum_tendsto (F : ℝ → ℂ) (hF : Continuous F) :
    Tendsto (fun N : ℕ => ((N : ℂ)⁻¹) * ∑ α : Fin N, F ((α : ℝ) / (N : ℝ)))
      atTop (𝓝 (∫ x in (0 : ℝ)..(1 : ℝ), F x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have huc : UniformContinuousOn F (Set.Icc 0 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hF.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ_prop⟩ := huc (ε / 2) (half_pos hε)
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
  refine ⟨max M 1, fun N hN => ?_⟩
  have hN_pos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right M 1) hN)
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hN_inv_lt : (N : ℝ)⁻¹ < δ := by
    have hM_le : (M : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_trans (le_max_left M 1) hN)
    have h1 : 1 / δ < (N : ℝ) := lt_of_lt_of_le hM hM_le
    rw [one_div] at h1
    exact inv_lt_of_inv_lt₀ hδ h1
  have hsplit : (∫ x in (0 : ℝ)..(1 : ℝ), F x) =
      ∑ k ∈ Finset.range N, ∫ x in ((k : ℝ) / (N : ℝ))..(((k + 1 : ℕ) : ℝ) / (N : ℝ)), F x := by
    have h := intervalIntegral.sum_integral_adjacent_intervals
      (f := F) (μ := MeasureTheory.volume) (a := fun k : ℕ => (k : ℝ) / (N : ℝ)) (n := N)
      (fun k _ => hF.intervalIntegrable _ _)
    simp only [Nat.cast_zero, zero_div, div_self (ne_of_gt hN_real)] at h
    exact h.symm
  have hsum_fin : ((N : ℂ)⁻¹) * ∑ α : Fin N, F ((α : ℝ) / (N : ℝ)) =
      ∑ k ∈ Finset.range N, ∫ x in ((k : ℝ) / (N : ℝ))..(((k + 1 : ℕ) : ℝ) / (N : ℝ)),
        F ((k : ℝ) / (N : ℝ)) := by
    rw [Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k => ((N : ℂ)⁻¹) * F ((k : ℝ) / (N : ℝ)))]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [intervalIntegral.integral_const]
    have hsub : (((k + 1 : ℕ) : ℝ) / (N : ℝ) - (k : ℝ) / (N : ℝ)) = (N : ℝ)⁻¹ := by
      push_cast
      field_simp [ne_of_gt hN_real]
      ring
    rw [hsub, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [dist_eq_norm, hsum_fin, hsplit, ← Finset.sum_sub_distrib]
  have hnorm_le : ‖∑ k ∈ Finset.range N,
      ((∫ x in ((k : ℝ) / (N : ℝ))..(((k + 1 : ℕ) : ℝ) / (N : ℝ)), F ((k : ℝ) / (N : ℝ))) -
       (∫ x in ((k : ℝ) / (N : ℝ))..(((k + 1 : ℕ) : ℝ) / (N : ℝ)), F x))‖ ≤ ε / 2 := by
    calc
      ‖∑ k ∈ Finset.range N,
          ((∫ x in ((k : ℝ) / (N : ℝ))..(((k + 1 : ℕ) : ℝ) / (N : ℝ)), F ((k : ℝ) / (N : ℝ))) -
           (∫ x in ((k : ℝ) / (N : ℝ))..(((k + 1 : ℕ) : ℝ) / (N : ℝ)), F x))‖
        ≤ ∑ k ∈ Finset.range N,
          ‖(∫ x in ((k : ℝ) / (N : ℝ))..(((k + 1 : ℕ) : ℝ) / (N : ℝ)), F ((k : ℝ) / (N : ℝ))) -
           (∫ x in ((k : ℝ) / (N : ℝ))..(((k + 1 : ℕ) : ℝ) / (N : ℝ)), F x)‖ :=
            norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range N, (ε / 2) * (N : ℝ)⁻¹ := by
            refine Finset.sum_le_sum (fun k hk => ?_)
            have hk_lt : k < N := Finset.mem_range.mp hk
            rw [← intervalIntegral.integral_sub
              (intervalIntegrable_const) (hF.intervalIntegrable _ _)]
            have hab : (k : ℝ) / (N : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (N : ℝ) := by
              apply div_le_div_of_nonneg_right _ (le_of_lt hN_real)
              exact_mod_cast Nat.le_succ k
            have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 2)
              (a := (k : ℝ) / (N : ℝ)) (b := ((k + 1 : ℕ) : ℝ) / (N : ℝ))
              (f := fun x => F ((k : ℝ) / (N : ℝ)) - F x) (fun x hx => ?_)
            · have hlen : |((k + 1 : ℕ) : ℝ) / (N : ℝ) - (k : ℝ) / (N : ℝ)| = (N : ℝ)⁻¹ := by
                rw [abs_of_nonneg (sub_nonneg.mpr hab)]
                push_cast
                field_simp [ne_of_gt hN_real]
                ring
              rw [hlen] at hbound
              exact hbound
            · rw [Set.uIoc_of_le hab] at hx
              have hx1 : (k : ℝ) / (N : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
                constructor
                · exact div_nonneg (Nat.cast_nonneg k) (le_of_lt hN_real)
                · exact (div_le_one hN_real).mpr (Nat.cast_le.mpr (le_of_lt hk_lt))
              have hx2 : x ∈ Set.Icc (0 : ℝ) 1 := by
                constructor
                · exact le_trans hx1.1 (le_of_lt hx.1)
                · refine le_trans hx.2 ((div_le_one hN_real).mpr ?_)
                  exact_mod_cast Nat.succ_le_of_lt hk_lt
              have hdist : dist ((k : ℝ) / (N : ℝ)) x < δ := by
                rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hx.1)]
                have hdiff : x - (k : ℝ) / (N : ℝ) ≤ (N : ℝ)⁻¹ := by
                  have hsub : ((k + 1 : ℕ) : ℝ) / (N : ℝ) - (k : ℝ) / (N : ℝ) = (N : ℝ)⁻¹ := by
                    push_cast
                    field_simp [ne_of_gt hN_real]
                    ring
                  linarith [hx.2]
                exact lt_of_le_of_lt hdiff hN_inv_lt
              exact le_of_lt (by simpa [dist_eq_norm] using hδ_prop _ hx1 _ hx2 hdist)
      _ = ε / 2 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            field_simp [ne_of_gt hN_real]
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_497312.main := by
  intro g hg
  refine ⟨fun N hN α => dft_eq_fourier g hg N hN α, fun φ hφ => ?_⟩
  have hF : Continuous (fun x : ℝ =>
      (∑' n : ℤ, g n * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))) * φ x) :=
    (continuous_fourier g hg).mul hφ
  have ht := riemann_sum_tendsto _ hF
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  congr 1
  refine Finset.sum_congr rfl (fun α _ => ?_)
  have h := dft_eq_fourier g hg N hN α
  simp only [Complex.ofReal_div, Complex.ofReal_natCast]
  rw [h]

end
