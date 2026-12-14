import OMAReductions.R_wp_falconer_s_conjecture_R3

-- Proof of step H1 of reduction wp-falconer-s-conjecture.R3
-- Credit: @bigdegenenergy

open MeasureTheory
open scoped ENNReal NNReal

namespace OMA.P_wp_falconer_s_conjecture_R3_H1

private lemma exists_mem_forall_Ioo_volume_ne_zero {A : Set ℝ} (hA : volume A ≠ 0) :
    ∃ t₀ ∈ A, ∀ δ : ℝ, 0 < δ → volume (A ∩ Set.Ioo t₀ (t₀ + δ)) ≠ 0 := by
  by_contra! h
  have hrat : ∀ t ∈ A, ∃ q : ℚ, t < (q : ℝ) ∧ volume (A ∩ Set.Ioo t q) = 0 := by
    intro t ht
    obtain ⟨δ, hδ, hvol⟩ := h t ht
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right t hδ)
    refine ⟨q, hq1, measure_mono_null (Set.inter_subset_inter_right A ?_) hvol⟩
    exact Set.Ioo_subset_Ioo_right hq2.le
  let T : ℚ → ℕ → Set ℝ := fun q N =>
    {t ∈ A | -(N : ℝ) ≤ t ∧ t < (q : ℝ) ∧ volume (A ∩ Set.Ioo t q) = 0}
  have hcov : A ⊆ ⋃ q : ℚ, ⋃ N : ℕ, T q N := by
    intro t ht
    obtain ⟨q, hq, hvol⟩ := hrat t ht
    obtain ⟨N, hN⟩ := exists_nat_ge (-t)
    refine Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨N, ht, ?_, hq, hvol⟩⟩
    linarith
  have hT0 : ∀ (q : ℚ) (N : ℕ), volume (T q N) = 0 := by
    intro q N
    rcases (T q N).eq_empty_or_nonempty with hemp | hne
    · simp [hemp]
    · set a : ℝ := sInf (T q N)
      have hbdd : BddBelow (T q N) := ⟨-(N : ℝ), fun y hy => hy.2.1⟩
      have hex : ∀ n : ℕ, ∃ t ∈ T q N, t < a + 1 / ((n : ℝ) + 1) := by
        intro n
        exact (csInf_lt_iff hbdd hne).mp (lt_add_of_pos_right a (by positivity))
      choose t ht_mem ht_lt using hex
      have hsub : T q N ⊆ {a} ∪ ⋃ n : ℕ, A ∩ Set.Ioo (t n) q := by
        intro x hx
        have hax : a ≤ x := csInf_le hbdd hx
        rcases eq_or_lt_of_le hax with rfl | hlt
        · exact Or.inl rfl
        · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
          refine Or.inr (Set.mem_iUnion.mpr ⟨n, hx.1, ?_, hx.2.2.1⟩)
          have htn := ht_lt n
          linarith
      refine measure_mono_null hsub (measure_union_null (measure_singleton a) ?_)
      exact measure_iUnion_null fun n => (ht_mem n).2.2.2
  exact hA (measure_mono_null hcov (measure_iUnion_null fun q => measure_iUnion_null (hT0 q)))

end OMA.P_wp_falconer_s_conjecture_R3_H1

theorem OMA.solution : OMA.R_wp_falconer_s_conjecture_R3.H1 := by
  classical
  intro d _hd S _hS γ hγ hreg hvol
  set A : Set ℝ := {t : ℝ | γ t ∈ S}
  obtain ⟨t₀, ht₀, hA_pos⟩ :=
    OMA.P_wp_falconer_s_conjecture_R3_H1.exists_mem_forall_Ioo_volume_ne_zero hvol
  set v : EuclideanSpace ℝ (Fin d) := deriv γ t₀
  have hv_ne : v ≠ 0 := hreg t₀
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  obtain ⟨δ, hδ, hδ_uc⟩ :=
    Metric.continuousAt_iff.mp hγ.continuous_deriv_one.continuousAt (‖v‖ / 4) (by positivity)
  set δ₁ : ℝ := δ / 2
  have hδ₁ : 0 < δ₁ := half_pos hδ
  set I : Set ℝ := Set.Icc t₀ (t₀ + δ₁)
  set J : Set ℝ := Set.Ioo t₀ (t₀ + δ₁)
  have hJI : J ⊆ I := Set.Ioo_subset_Icc_self
  let g : ℝ → EuclideanSpace ℝ (Fin d) := fun u => γ u - u • v
  have hg_deriv : ∀ u : ℝ, deriv g u = deriv γ u - v := by
    intro u
    have hd1 : HasDerivAt γ (deriv γ u) u := (hγ.differentiable_one u).hasDerivAt
    have hd2 : HasDerivAt (fun x : ℝ => x • v) ((1 : ℝ) • v) u := (hasDerivAt_id u).smul_const v
    have hdg : HasDerivAt g (deriv γ u - v) u := by
      simpa only [one_smul] using hd1.fun_sub hd2
    exact hdg.deriv
  let C : ℝ≥0 := ⟨‖v‖ / 4, by positivity⟩
  have hlip_g : LipschitzOnWith C g I := by
    refine Convex.lipschitzOnWith_of_nnnorm_deriv_le
      (fun u _ => ((hγ.differentiable_one u).sub (differentiableAt_id.smul_const v)))
      (fun u hu => ?_) (convex_Icc _ _)
    rw [← NNReal.coe_le_coe, coe_nnnorm, hg_deriv u]
    have hdist : dist u t₀ < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]
      have hle : u - t₀ ≤ δ₁ := by linarith [hu.2]
      dsimp [δ₁] at hle
      linarith
    exact (hδ_uc hdist).le
  have hg_bound : ∀ a ∈ I, ∀ b ∈ I, a ≤ b →
      ‖(γ b - γ a) - (b - a) • v‖ ≤ (‖v‖ / 4) * (b - a) := by
    intro a ha b hb hab
    have hsub : g b - g a = (γ b - γ a) - (b - a) • v := by
      dsimp [g]
      rw [sub_smul]
      abel
    rw [← hsub, ← dist_eq_norm]
    have hle := hlip_g.dist_le_mul b hb a ha
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hab)] at hle
    exact hle
  let f : ℝ → ℝ := fun t => dist (γ t) (γ t₀)
  have hf_lower : ∀ s ∈ J, ∀ t ∈ J, s ≤ t →
      (7 / 20 : ℝ) * ‖v‖ * (t - s) ≤ f t - f s := by
    intro s hs t ht hst
    rcases eq_or_lt_of_le hst with rfl | hst_lt
    · simp
    have ht₀I : t₀ ∈ I := ⟨le_rfl, by linarith⟩
    have hsI : s ∈ I := hJI hs
    have htI : t ∈ I := hJI ht
    set x : EuclideanSpace ℝ (Fin d) := γ s - γ t₀
    set y : EuclideanSpace ℝ (Fin d) := γ t - γ s
    set r₁ : EuclideanSpace ℝ (Fin d) := x - (s - t₀) • v
    set r₂ : EuclideanSpace ℝ (Fin d) := y - (t - s) • v
    have hxy : x + y = γ t - γ t₀ := by simp [x, y]
    have hfs : f s = ‖x‖ := dist_eq_norm _ _
    have hft : f t = ‖x + y‖ := by rw [hxy]; exact dist_eq_norm _ _
    have hr₁ : ‖r₁‖ ≤ (‖v‖ / 4) * (s - t₀) := hg_bound t₀ ht₀I s hsI hs.1.le
    have hr₂ : ‖r₂‖ ≤ (‖v‖ / 4) * (t - s) := hg_bound s hsI t htI hst
    have hr₁₂ : ‖r₁ + r₂‖ ≤ (‖v‖ / 4) * (t - t₀) := by
      have hr_eq : r₁ + r₂ = (γ t - γ t₀) - (t - t₀) • v := by
        simp only [r₁, r₂, x, y]
        rw [show (t - t₀) • v = (s - t₀) • v + (t - s) • v by rw [← add_smul]; ring_nf]
        abel
      rw [hr_eq]
      exact hg_bound t₀ ht₀I t htI ht.1.le
    have hx_le : ‖x‖ ≤ (5 / 4 : ℝ) * (s - t₀) * ‖v‖ := by
      have hx_eq : x = (s - t₀) • v + r₁ := by simp [r₁]
      calc ‖x‖ = ‖(s - t₀) • v + r₁‖ := by rw [hx_eq]
        _ ≤ ‖(s - t₀) • v‖ + ‖r₁‖ := norm_add_le _ _
        _ = (s - t₀) * ‖v‖ + ‖r₁‖ := by
            rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs.1.le)]
        _ ≤ (s - t₀) * ‖v‖ + (‖v‖ / 4) * (s - t₀) := by linarith
        _ = (5 / 4 : ℝ) * (s - t₀) * ‖v‖ := by ring
    have hxy_le : ‖x + y‖ ≤ (5 / 4 : ℝ) * (t - t₀) * ‖v‖ := by
      have hxy_eq : x + y = (t - t₀) • v + (r₁ + r₂) := by
        simp only [r₁, r₂]
        rw [show (t - t₀) • v = (s - t₀) • v + (t - s) • v by rw [← add_smul]; ring_nf]
        abel
      calc ‖x + y‖ = ‖(t - t₀) • v + (r₁ + r₂)‖ := by rw [hxy_eq]
        _ ≤ ‖(t - t₀) • v‖ + ‖r₁ + r₂‖ := norm_add_le _ _
        _ = (t - t₀) * ‖v‖ + ‖r₁ + r₂‖ := by
            rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.1.le)]
        _ ≤ (t - t₀) * ‖v‖ + (‖v‖ / 4) * (t - t₀) := by linarith
        _ = (5 / 4 : ℝ) * (t - t₀) * ‖v‖ := by ring
    have hxy_pos : 0 < ‖x + y‖ + ‖x‖ := by
      have hxy_ge : (3 / 4 : ℝ) * (t - t₀) * ‖v‖ ≤ ‖x + y‖ := by
        have hxy_eq : (t - t₀) • v = (x + y) - (r₁ + r₂) := by
          simp only [r₁, r₂]
          rw [show (t - t₀) • v = (s - t₀) • v + (t - s) • v by rw [← add_smul]; ring_nf]
          abel
        have htri := norm_sub_le (x + y) (r₁ + r₂)
        rw [← hxy_eq, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.1.le)] at htri
        linarith
      have ht_pos : 0 < t - t₀ := sub_pos.mpr ht.1
      have h34 : 0 < (3 / 4 : ℝ) * (t - t₀) * ‖v‖ := by positivity
      linarith [norm_nonneg x]
    have hy_ge : (3 / 4 : ℝ) * (t - s) * ‖v‖ ≤ ‖y‖ := by
      have hy_eq : (t - s) • v = y - r₂ := by simp [r₂]
      have htri := norm_sub_le y r₂
      rw [← hy_eq, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hst_lt.le)] at htri
      linarith
    have hy_sq : (9 / 16 : ℝ) * (t - s) ^ 2 * ‖v‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      have hpow := pow_le_pow_left₀
        (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hst_lt.le)) hv_pos.le) hy_ge 2
      linarith [show ((3 / 4 : ℝ) * (t - s) * ‖v‖) ^ 2 = (9 / 16 : ℝ) * (t - s) ^ 2 * ‖v‖ ^ 2 by ring]
    have hinner : (7 / 16 : ℝ) * (s - t₀) * (t - s) * ‖v‖ ^ 2 ≤ inner ℝ x y := by
      have hx_eq : x = (s - t₀) • v + r₁ := by simp [r₁]
      have hy_eq : y = (t - s) • v + r₂ := by simp [r₂]
      have hexp : inner ℝ x y = (s - t₀) * (t - s) * ‖v‖ ^ 2 +
          (s - t₀) * inner ℝ v r₂ + (t - s) * inner ℝ r₁ v + inner ℝ r₁ r₂ := by
        rw [hx_eq, hy_eq, inner_add_left, inner_add_right, inner_add_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
          real_inner_smul_right, real_inner_self_eq_norm_sq]
        ring
      have hs0 : 0 ≤ s - t₀ := sub_nonneg.mpr hs.1.le
      have hts0 : 0 ≤ t - s := sub_nonneg.mpr hst_lt.le
      have h1 : -(1 / 4 : ℝ) * (s - t₀) * (t - s) * ‖v‖ ^ 2 ≤ (s - t₀) * inner ℝ v r₂ := by
        have hcs := neg_le_of_abs_le (abs_real_inner_le_norm v r₂)
        have hmul : ‖v‖ * ‖r₂‖ ≤ ‖v‖ * ((‖v‖ / 4) * (t - s)) :=
          mul_le_mul_of_nonneg_left hr₂ (norm_nonneg v)
        have h1' := mul_le_mul_of_nonneg_left (show -(‖v‖ * ((‖v‖ / 4) * (t - s))) ≤ inner ℝ v r₂ by
          linarith) hs0
        linarith [show (s - t₀) * -(‖v‖ * ((‖v‖ / 4) * (t - s))) =
          -(1 / 4 : ℝ) * (s - t₀) * (t - s) * ‖v‖ ^ 2 by ring]
      have h2 : -(1 / 4 : ℝ) * (s - t₀) * (t - s) * ‖v‖ ^ 2 ≤ (t - s) * inner ℝ r₁ v := by
        have hcs := neg_le_of_abs_le (abs_real_inner_le_norm r₁ v)
        have hmul : ‖r₁‖ * ‖v‖ ≤ ((‖v‖ / 4) * (s - t₀)) * ‖v‖ :=
          mul_le_mul_of_nonneg_right hr₁ (norm_nonneg v)
        have h2' := mul_le_mul_of_nonneg_left (show -(((‖v‖ / 4) * (s - t₀)) * ‖v‖) ≤ inner ℝ r₁ v by
          linarith) hts0
        linarith [show (t - s) * -(((‖v‖ / 4) * (s - t₀)) * ‖v‖) =
          -(1 / 4 : ℝ) * (s - t₀) * (t - s) * ‖v‖ ^ 2 by ring]
      have h3 : -(1 / 16 : ℝ) * (s - t₀) * (t - s) * ‖v‖ ^ 2 ≤ inner ℝ r₁ r₂ := by
        have hcs := neg_le_of_abs_le (abs_real_inner_le_norm r₁ r₂)
        have hmul : ‖r₁‖ * ‖r₂‖ ≤ ((‖v‖ / 4) * (s - t₀)) * ((‖v‖ / 4) * (t - s)) :=
          mul_le_mul hr₁ hr₂ (norm_nonneg r₂) (mul_nonneg (by positivity) hs0)
        linarith [show ((‖v‖ / 4) * (s - t₀)) * ((‖v‖ / 4) * (t - s)) =
          (1 / 16 : ℝ) * (s - t₀) * (t - s) * ‖v‖ ^ 2 by ring]
      linarith
    have hsq_diff : (7 / 20 : ℝ) * ‖v‖ * (t - s) * (‖x + y‖ + ‖x‖) ≤ ‖x + y‖ ^ 2 - ‖x‖ ^ 2 := by
      have hsum_le : ‖x + y‖ + ‖x‖ ≤ (5 / 4 : ℝ) * (2 * (s - t₀) + (t - s)) * ‖v‖ := by
        have : t - t₀ = (s - t₀) + (t - s) := by ring
        linarith
      have hts0 : 0 ≤ t - s := sub_nonneg.mpr hst_lt.le
      have hmul_le : (7 / 20 : ℝ) * ‖v‖ * (t - s) * (‖x + y‖ + ‖x‖) ≤
          (7 / 20 : ℝ) * ‖v‖ * (t - s) * ((5 / 4 : ℝ) * (2 * (s - t₀) + (t - s)) * ‖v‖) :=
        mul_le_mul_of_nonneg_left hsum_le (mul_nonneg (by positivity) hts0)
      have hrhs_eq : (7 / 20 : ℝ) * ‖v‖ * (t - s) * ((5 / 4 : ℝ) * (2 * (s - t₀) + (t - s)) * ‖v‖) =
          (7 / 8 : ℝ) * (s - t₀) * (t - s) * ‖v‖ ^ 2 + (7 / 16 : ℝ) * (t - s) ^ 2 * ‖v‖ ^ 2 := by
        ring
      have h79 : (7 / 16 : ℝ) * (t - s) ^ 2 * ‖v‖ ^ 2 ≤ (9 / 16 : ℝ) * (t - s) ^ 2 * ‖v‖ ^ 2 := by
        have hts_sq : 0 ≤ (t - s) ^ 2 * ‖v‖ ^ 2 := by positivity
        linarith
      rw [norm_add_sq_real]
      linarith
    have hfac : ‖x + y‖ ^ 2 - ‖x‖ ^ 2 = (‖x + y‖ - ‖x‖) * (‖x + y‖ + ‖x‖) := by ring
    rw [hfac] at hsq_diff
    rw [hft, hfs]
    exact le_of_mul_le_mul_right hsq_diff hxy_pos
  have hf_dist : ∀ s ∈ J, ∀ t ∈ J, dist s t ≤ (20 / (7 * ‖v‖)) * dist (f s) (f t) := by
    intro s hs t ht
    rw [Real.dist_eq, Real.dist_eq]
    rcases le_total s t with hst | hts
    · have hlow := hf_lower s hs t ht hst
      have hnn : f s - f t ≤ 0 := by linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 7 / 20 * ‖v‖) (sub_nonneg.mpr hst)]
      rw [abs_of_nonpos (sub_nonpos.mpr hst), abs_of_nonpos hnn]
      rw [← mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < (7 / 20 : ℝ) * ‖v‖)]
      have heq : (7 / 20 : ℝ) * ‖v‖ * (20 / (7 * ‖v‖) * -(f s - f t)) = f t - f s := by
        field_simp [hv_pos.ne']
        ring
      linarith
    · have hlow := hf_lower t ht s hs hts
      have hnn : 0 ≤ f s - f t :=
        le_trans (mul_nonneg (by positivity) (sub_nonneg.mpr hts)) hlow
      rw [abs_of_nonneg (sub_nonneg.mpr hts), abs_of_nonneg hnn]
      rw [← mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < (7 / 20 : ℝ) * ‖v‖)]
      have heq : (7 / 20 : ℝ) * ‖v‖ * (20 / (7 * ‖v‖) * (f s - f t)) = f s - f t := by
        field_simp [hv_pos.ne']
      linarith
  set A₁ : Set ℝ := A ∩ J
  have hf_inj : Set.InjOn f A₁ := by
    intro s hs t ht heq
    have hle := hf_dist s hs.2 t ht.2
    rw [heq, dist_self, mul_zero] at hle
    exact dist_le_zero.mp hle
  let K : ℝ≥0 := ⟨20 / (7 * ‖v‖), by positivity⟩
  let invf : ℝ → ℝ := Function.invFunOn f A₁
  have hlip_inv : LipschitzOnWith K invf (f '' A₁) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    rintro y₁ ⟨t₁, ht₁, rfl⟩ y₂ ⟨t₂, ht₂, rfl⟩
    have hmem₁ : invf (f t₁) ∈ A₁ := Function.invFunOn_apply_mem ht₁
    have hmem₂ : invf (f t₂) ∈ A₁ := Function.invFunOn_apply_mem ht₂
    have heq₁ : f (invf (f t₁)) = f t₁ := Function.invFunOn_apply_eq ht₁
    have heq₂ : f (invf (f t₂)) = f t₂ := Function.invFunOn_apply_eq ht₂
    have hle := hf_dist (invf (f t₁)) hmem₁.2 (invf (f t₂)) hmem₂.2
    rw [heq₁, heq₂] at hle
    exact hle
  have himg_inv : invf '' (f '' A₁) = A₁ := hf_inj.invFunOn_image Set.Subset.rfl
  have hmeas_le := hlip_inv.hausdorffMeasure_image_le (d := 1) zero_le_one
  rw [himg_inv, ENNReal.rpow_one, MeasureTheory.hausdorffMeasure_real] at hmeas_le
  have hsub_dist : f '' A₁ ⊆ OMA.S_wp_falconer_s_conjecture.distanceSet S := by
    rintro r ⟨t, ht, rfl⟩
    exact ⟨γ t, ht.1, γ t₀, ht₀, rfl⟩
  have hvol_A₁ : volume A₁ ≠ 0 := hA_pos δ₁ hδ₁
  intro hdist0
  have himg0 : volume (f '' A₁) = 0 := measure_mono_null hsub_dist hdist0
  rw [himg0, mul_zero, nonpos_iff_eq_zero] at hmeas_le
  exact hvol_A₁ hmeas_le
