import OMAStatements.S_mo_327212

open OMA.S_mo_327212

private lemma second_deriv_nonpos_of_isMaxOn_Icc {L : ℝ} (hL : 0 < L)
    {u u' u'' : ℝ → ℝ}
    (hu : ∀ x ∈ Set.Icc (0 : ℝ) L, HasDerivAt u (u' x) x)
    (hu' : ∀ x ∈ Set.Icc (0 : ℝ) L, HasDerivAt u' (u'' x) x)
    (h0 : u' 0 = 0) (hL' : u' L = 0)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) L)
    (hmax : IsMaxOn u (Set.Icc (0 : ℝ) L) x₀) :
    u'' x₀ ≤ 0 := by
  by_contra hpos
  have hpos' : 0 < u'' x₀ := lt_of_not_ge hpos
  have hux₀ : u' x₀ = 0 := by
    by_cases h1 : x₀ = 0
    · rw [h1, h0]
    · by_cases h2 : x₀ = L
      · rw [h2, hL']
      · have hx₀_mem : x₀ ∈ Set.Ioo (0 : ℝ) L :=
          ⟨lt_of_le_of_ne hx₀.1 (Ne.symm h1), lt_of_le_of_ne hx₀.2 h2⟩
        have hloc : IsLocalMax u x₀ :=
          hmax.isLocalMax (Icc_mem_nhds hx₀_mem.1 hx₀_mem.2)
        exact hloc.hasDerivAt_eq_zero (hu x₀ hx₀)
  by_cases h2 : x₀ < L
  · have hderiv_pos := (hu' x₀ hx₀).tendsto_slope_zero_right
    rw [hux₀] at hderiv_pos
    have hmem : Set.Ioi (0 : ℝ) ∈ nhds (u'' x₀) := Ioi_mem_nhds hpos'
    have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), (0 : ℝ) < t⁻¹ • (u' (x₀ + t) - 0) :=
      hderiv_pos hmem
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ_pos, hδ⟩ := hev
    set ε := min (δ / 2) (L - x₀)
    have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (sub_pos.mpr h2)
    have hε_le : x₀ + ε ≤ L := by linarith [min_le_right (δ / 2) (L - x₀)]
    have hstrict : u x₀ < u (x₀ + ε) := by
      have hcont : ContinuousOn u (Set.Icc x₀ (x₀ + ε)) := by
        intro y hy
        exact (hu y ⟨le_trans hx₀.1 hy.1, le_trans hy.2 hε_le⟩).continuousAt.continuousWithinAt
      have hdiff : ∀ y ∈ Set.Ioo x₀ (x₀ + ε), HasDerivAt u (u' y) y := by
        intro y hy
        exact hu y ⟨le_trans hx₀.1 (le_of_lt hy.1), le_trans (le_of_lt hy.2) hε_le⟩
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope u u' (by linarith : x₀ < x₀ + ε) hcont hdiff
      have hc_sub : 0 < c - x₀ := sub_pos.mpr hc.1
      have hc_dist : dist (c - x₀) 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hc_sub]
        have h1 : c - x₀ < ε := by linarith [hc.2]
        have h2' : ε ≤ δ / 2 := min_le_left _ _
        linarith
      have hu'c : 0 < (c - x₀)⁻¹ • (u' (x₀ + (c - x₀)) - 0) := hδ hc_dist hc_sub
      rw [add_sub_cancel, sub_zero, smul_eq_mul] at hu'c
      have hu'c_pos : 0 < u' c := by
        have hinv : 0 < (c - x₀)⁻¹ := inv_pos.mpr hc_sub
        nlinarith
      have hsub_pos : 0 < (x₀ + ε) - x₀ := by linarith
      have : 0 < (u (x₀ + ε) - u x₀) / ((x₀ + ε) - x₀) := by rw [← hslope]; exact hu'c_pos
      have : 0 < u (x₀ + ε) - u x₀ := (div_pos_iff_of_pos_right hsub_pos).mp this
      linarith
    have hle : u (x₀ + ε) ≤ u x₀ := hmax ⟨by linarith [hx₀.1], hε_le⟩
    linarith
  · have hx₀_eq : x₀ = L := le_antisymm hx₀.2 (not_lt.mp h2)
    rw [hx₀_eq] at hx₀ hux₀ hmax hpos'
    have hderiv_pos := (hu' L hx₀).tendsto_slope_zero_left
    rw [hux₀] at hderiv_pos
    have hmem : Set.Ioi (0 : ℝ) ∈ nhds (u'' L) := Ioi_mem_nhds hpos'
    have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Iio 0), (0 : ℝ) < t⁻¹ • (u' (L + t) - 0) :=
      hderiv_pos hmem
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ_pos, hδ⟩ := hev
    set ε := min (δ / 2) L
    have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) hL
    have hε_ge : 0 ≤ L - ε := by linarith [min_le_right (δ / 2) L]
    have hstrict : u L < u (L - ε) := by
      have hcont : ContinuousOn u (Set.Icc (L - ε) L) := by
        intro y hy
        exact (hu y ⟨le_trans hε_ge hy.1, hy.2⟩).continuousAt.continuousWithinAt
      have hdiff : ∀ y ∈ Set.Ioo (L - ε) L, HasDerivAt u (u' y) y := by
        intro y hy
        exact hu y ⟨le_trans hε_ge (le_of_lt hy.1), le_of_lt hy.2⟩
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope u u' (by linarith : L - ε < L) hcont hdiff
      have hc_sub : c - L < 0 := sub_neg.mpr hc.2
      have hc_dist : dist (c - L) 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_neg hc_sub]
        have h1 : L - c < ε := by linarith [hc.1]
        have h2' : ε ≤ δ / 2 := min_le_left _ _
        linarith
      have hu'c : 0 < (c - L)⁻¹ • (u' (L + (c - L)) - 0) := hδ hc_dist hc_sub
      rw [add_sub_cancel, sub_zero, smul_eq_mul] at hu'c
      have hu'c_neg : u' c < 0 := by
        have hinv : (c - L)⁻¹ < 0 := inv_lt_zero.mpr hc_sub
        nlinarith
      have hsub_pos : 0 < L - (L - ε) := by linarith
      have : (u L - u (L - ε)) / (L - (L - ε)) < 0 := by rw [← hslope]; exact hu'c_neg
      have : u L - u (L - ε) < 0 := (div_neg_iff.mp this).resolve_left (fun h => by linarith [h.2]) |>.1
      linarith
    have hle : u (L - ε) ≤ u L := hmax ⟨hε_ge, by linarith⟩
    linarith

private lemma upper_bound_of_neumann {L k M : ℝ} (hL : 0 < L) (hk : 0 < k)
    {u u' u'' f : ℝ → ℝ}
    (hu : ∀ x ∈ Set.Icc (0 : ℝ) L, HasDerivAt u (u' x) x)
    (hu' : ∀ x ∈ Set.Icc (0 : ℝ) L, HasDerivAt u' (u'' x) x)
    (h0 : u' 0 = 0) (hL' : u' L = 0)
    (hpde : ∀ x ∈ Set.Icc (0 : ℝ) L, -u'' x + k * u x = f x)
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) L, f x ≤ M) :
    ∀ x ∈ Set.Icc (0 : ℝ) L, u x ≤ M / k := by
  have hcont : ContinuousOn u (Set.Icc (0 : ℝ) L) := fun x hx =>
    (hu x hx).continuousAt.continuousWithinAt
  have hne : (Set.Icc (0 : ℝ) L).Nonempty := ⟨0, le_refl 0, le_of_lt hL⟩
  obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont
  have hu''_le : u'' x₀ ≤ 0 := second_deriv_nonpos_of_isMaxOn_Icc hL hu hu' h0 hL' hx₀ hmax
  have hpde₀ := hpde x₀ hx₀
  have hf₀ := hf x₀ hx₀
  have hkx₀ : k * u x₀ ≤ M := by linarith
  intro x hx
  have hux : u x ≤ u x₀ := hmax hx
  have hkx : k * u x ≤ M := by nlinarith
  exact (le_div_iff₀ hk).mpr (by linarith)

theorem OMA.solution : type_of% @OMA.S_mo_327212.main := by
  intro L k M hL hk hM u u' u'' f hu hu' h0 hL' hpde hf
  have hu_bound : ∀ x ∈ Set.Icc (0 : ℝ) L, |u x| ≤ M / k := by
    have hupper := upper_bound_of_neumann (M := M) hL hk hu hu' h0 hL' hpde
      (fun x hx => (abs_le.mp (hf x hx)).2)
    have hlower := upper_bound_of_neumann (M := M) hL hk
      (u := fun x => -u x) (u' := fun x => -u' x) (u'' := fun x => -u'' x) (f := fun x => -f x)
      (fun x hx => (hu x hx).neg)
      (fun x hx => (hu' x hx).neg)
      (by simp [h0]) (by simp [hL'])
      (fun x hx => by linarith [hpde x hx])
      (fun x hx => by linarith [(abs_le.mp (hf x hx)).1])
    intro x hx
    exact abs_le.mpr ⟨by linarith [hlower x hx], hupper x hx⟩
  refine ⟨hu_bound, ?_⟩
  intro x hx
  by_cases hx0 : x = 0
  · subst hx0
    rw [h0, abs_zero]
    positivity
  · have hx_pos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
    have hcont' : ContinuousOn u' (Set.Icc 0 x) := fun y hy =>
      (hu' y ⟨hy.1, le_trans hy.2 hx.2⟩).continuousAt.continuousWithinAt
    have hdiff' : ∀ y ∈ Set.Ioo 0 x, HasDerivAt u' (u'' y) y := fun y hy =>
      hu' y ⟨le_of_lt hy.1, le_trans (le_of_lt hy.2) hx.2⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope u' u'' hx_pos hcont' hdiff'
    have hc_mem : c ∈ Set.Icc (0 : ℝ) L := ⟨le_of_lt hc.1, le_trans (le_of_lt hc.2) hx.2⟩
    have hu''c : |u'' c| ≤ 2 * M := by
      have hp := hpde c hc_mem
      have hfc := hf c hc_mem
      have huc := hu_bound c hc_mem
      have hkuc : |k * u c| ≤ M := by
        rw [abs_mul, abs_of_pos hk]
        linarith [(le_div_iff₀ hk).mp huc]
      have heq : u'' c = k * u c - f c := by linarith
      rw [heq]
      calc |k * u c - f c| ≤ |k * u c| + |f c| := abs_sub _ _
        _ ≤ M + M := add_le_add hkuc hfc
        _ = 2 * M := by ring
    have hux' : u' x = u'' c * x := by
      rw [h0, sub_zero, sub_zero] at hslope
      exact ((eq_div_iff (ne_of_gt hx_pos)).mp hslope).symm
    rw [hux', abs_mul, abs_of_pos hx_pos]
    calc |u'' c| * x ≤ (2 * M) * L := by nlinarith [abs_nonneg (u'' c), hx.2]
      _ = 2 * M * L := by ring
