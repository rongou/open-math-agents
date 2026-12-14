import OMAStatements.S_mo_458408

open OMA.S_mo_458408 MeasureTheory Filter Topology

private lemma sum_sq_nonneg {n : ℕ} (y : Fin n → ℝ) : 0 ≤ ∑ j : Fin n, (y j) ^ 2 :=
  Finset.sum_nonneg (fun j _ => sq_nonneg (y j))

private lemma open_cover_nonzero {n : ℕ} (ξ : ℝ × (Fin n → ℝ)) (hξ : ξ ≠ 0) :
    ξ.1 ≠ 0 ∨ 0 < lorentzQ ξ := by
  by_cases hx : ξ.1 = 0
  · right
    have hy : ξ.2 ≠ 0 := by
      intro hy0
      apply hξ
      exact Prod.ext hx hy0
    have hex : ∃ j : Fin n, ξ.2 j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hy (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex
    have hpos : 0 < (ξ.2 j₀) ^ 2 := sq_pos_of_ne_zero hj₀
    have hle : (ξ.2 j₀) ^ 2 ≤ ∑ j : Fin n, (ξ.2 j) ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (ξ.2 j)) (Finset.mem_univ j₀)
    unfold lorentzQ
    rw [hx]
    linarith
  · exact Or.inl hx

private lemma zForm_re {n : ℕ} (θ : ℝ) (ξ : ℝ × (Fin n → ℝ)) :
    (zForm θ ξ).re = Real.cos (2 * θ) * ξ.1 ^ 2 + ∑ j : Fin n, (ξ.2 j) ^ 2 := by
  unfold zForm
  have h1 : (2 : ℂ) * Complex.I * (θ : ℂ) = ((2 * θ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, zero_mul]

private lemma zForm_im {n : ℕ} (θ : ℝ) (ξ : ℝ × (Fin n → ℝ)) :
    (zForm θ ξ).im = Real.sin (2 * θ) * ξ.1 ^ 2 := by
  unfold zForm
  have h1 : (2 : ℂ) * Complex.I * (θ : ℂ) = ((2 * θ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, add_zero, mul_one, zero_add]

private lemma sin_two_theta_neg {θ : ℝ} (hlo : -Real.pi / 2 < θ) (hhi : θ < 0) :
    Real.sin (2 * θ) < 0 := by
  have hpos : 0 < Real.sin (-(2 * θ)) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [Real.sin_neg] at hpos
  linarith

private lemma zForm_mem_slitPlane {n : ℕ} {θ : ℝ} (hlo : -Real.pi / 2 < θ) (hhi : θ < 0)
    {ξ : ℝ × (Fin n → ℝ)} (hξ : ξ ≠ 0) :
    zForm θ ξ ∈ Complex.slitPlane := by
  rcases open_cover_nonzero ξ hξ with hx | hq
  · rw [Complex.mem_slitPlane_iff]
    right
    rw [zForm_im]
    exact ne_of_lt (mul_neg_of_neg_of_pos (sin_two_theta_neg hlo hhi) (sq_pos_of_ne_zero hx))
  · rw [Complex.mem_slitPlane_iff]
    left
    rw [zForm_re]
    have hcos : -1 ≤ Real.cos (2 * θ) := Real.neg_one_le_cos (2 * θ)
    have hle : -(ξ.1 ^ 2) ≤ Real.cos (2 * θ) * ξ.1 ^ 2 := by nlinarith [sq_nonneg ξ.1]
    unfold lorentzQ at hq
    linarith

private lemma zForm_tendsto_lorentzQ {n : ℕ} (ξ : ℝ × (Fin n → ℝ)) :
    Tendsto (fun θ : ℝ => zForm θ ξ) (nhds (-Real.pi / 2)) (nhds (lorentzQ ξ : ℂ)) := by
  have hcont : Continuous (fun θ : ℝ => zForm θ ξ) := by
    unfold zForm
    fun_prop
  have hval : zForm (-Real.pi / 2) ξ = (lorentzQ ξ : ℂ) := by
    unfold zForm lorentzQ
    have h1 : (2 : ℂ) * Complex.I * ((-Real.pi / 2 : ℝ) : ℂ) = -((Real.pi : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [h1, Complex.exp_neg, Complex.exp_pi_mul_I]
    push_cast
    ring
  rw [← hval]
  exact hcont.continuousAt.tendsto

private lemma log_eq_log_neg_sub_pi_I {w : ℂ} (hw : w.im < 0) :
    Complex.log w = Complex.log (-w) - Complex.I * Real.pi := by
  have hne : w ≠ 0 := by
    intro h0
    rw [h0] at hw
    simp at hw
  have hneg_arg : (-w).arg = w.arg + Real.pi := Complex.arg_neg_eq_arg_add_pi_of_im_neg hw
  apply Complex.ext
  · simp [Complex.log_re]
  · simp [Complex.log_im, hneg_arg]

private lemma cpow_eq_exp_mul_neg_cpow {w : ℂ} (hw : w.im < 0) (α : ℂ) :
    w ^ (-α) = Complex.exp (Complex.I * Real.pi * α) * (-w) ^ (-α) := by
  have hne : w ≠ 0 := by
    intro h0
    rw [h0] at hw
    simp at hw
  have hneg_ne : -w ≠ 0 := neg_ne_zero.mpr hne
  rw [Complex.cpow_def_of_ne_zero hne, Complex.cpow_def_of_ne_zero hneg_ne,
    log_eq_log_neg_sub_pi_I hw, ← Complex.exp_add]
  congr 1
  ring

private lemma zForm_cpow_tendsto_of_lorentzQ_ne_zero {n : ℕ} (α : ℂ) (ξ : ℝ × (Fin n → ℝ))
    (hq : lorentzQ ξ ≠ 0) :
    Tendsto (fun θ : ℝ => (zForm θ ξ) ^ (-α))
      (nhdsWithin (-Real.pi / 2) (Set.Ioi (-Real.pi / 2)))
      (nhds (boundaryPow α (lorentzQ ξ))) := by
  have hlim : Tendsto (fun θ : ℝ => zForm θ ξ)
      (nhdsWithin (-Real.pi / 2) (Set.Ioi (-Real.pi / 2))) (nhds (lorentzQ ξ : ℂ)) :=
    (zForm_tendsto_lorentzQ ξ).mono_left nhdsWithin_le_nhds
  rcases lt_or_gt_of_ne hq with hneg | hpos
  · have hbp : boundaryPow α (lorentzQ ξ) =
        Complex.exp (Complex.I * Real.pi * α) * ((-lorentzQ ξ : ℝ) : ℂ) ^ (-α) := by
      unfold boundaryPow
      rw [if_neg (not_lt_of_gt hneg), if_pos hneg]
    rw [hbp]
    have hxne : ξ.1 ≠ 0 := by
      intro hx0
      unfold lorentzQ at hneg
      rw [hx0] at hneg
      linarith [sum_sq_nonneg ξ.2]
    have hev : ∀ᶠ θ in nhdsWithin (-Real.pi / 2) (Set.Ioi (-Real.pi / 2)),
        (zForm θ ξ) ^ (-α) = Complex.exp (Complex.I * Real.pi * α) * (-(zForm θ ξ)) ^ (-α) := by
      have hIoo : Set.Ioo (-Real.pi / 2) 0 ∈ nhdsWithin (-Real.pi / 2) (Set.Ioi (-Real.pi / 2)) :=
        Ioo_mem_nhdsGT (by linarith [Real.pi_pos])
      filter_upwards [hIoo] with θ hθ
      have him : (zForm θ ξ).im < 0 := by
        rw [zForm_im]
        exact mul_neg_of_neg_of_pos (sin_two_theta_neg hθ.1 hθ.2) (sq_pos_of_ne_zero hxne)
      exact cpow_eq_exp_mul_neg_cpow him α
    have hneg_lim : Tendsto (fun θ : ℝ => -(zForm θ ξ))
        (nhdsWithin (-Real.pi / 2) (Set.Ioi (-Real.pi / 2))) (nhds ((-lorentzQ ξ : ℝ) : ℂ)) := by
      simpa using hlim.neg
    have hslit : ((-lorentzQ ξ : ℝ) : ℂ) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      left
      simp [hneg]
    have hpow : Tendsto (fun θ : ℝ => (-(zForm θ ξ)) ^ (-α))
        (nhdsWithin (-Real.pi / 2) (Set.Ioi (-Real.pi / 2)))
        (nhds (((-lorentzQ ξ : ℝ) : ℂ) ^ (-α))) :=
      (((hasDerivAt_id _).cpow_const hslit).continuousAt).tendsto.comp hneg_lim
    exact (hpow.const_mul _).congr' (hev.mono fun _ h => h.symm)
  · have hbp : boundaryPow α (lorentzQ ξ) = (lorentzQ ξ : ℂ) ^ (-α) := by
      unfold boundaryPow
      rw [if_pos hpos]
    rw [hbp]
    have hslit : (lorentzQ ξ : ℂ) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      left
      simp [hpos]
    exact (((hasDerivAt_id _).cpow_const hslit).continuousAt).tendsto.comp hlim

private lemma norm_cpow_le_of_re_pos {w : ℂ} {α : ℂ} (hre : α.re < 0) :
    ‖w ^ (-α)‖ ≤ ‖w‖ ^ (-α.re) * Real.exp (|α.im| * Real.pi) := by
  by_cases hw : w = 0
  · subst hw
    have hne : -α ≠ 0 := by
      intro h0
      have : (-α).re = 0 := by rw [h0]; simp
      simp at this
      linarith
    rw [Complex.zero_cpow hne]
    simp
    positivity
  · rw [Complex.norm_cpow_of_ne_zero hw]
    simp only [Complex.neg_re, Complex.neg_im]
    rw [div_eq_mul_inv, ← Real.exp_neg, mul_neg, neg_neg, mul_comm w.arg α.im]
    have harg : α.im * w.arg ≤ |α.im| * Real.pi := by
      calc α.im * w.arg ≤ |α.im * w.arg| := le_abs_self _
        _ = |α.im| * |w.arg| := abs_mul _ _
        _ ≤ |α.im| * Real.pi :=
          mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi w) (abs_nonneg _)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (Real.rpow_nonneg (norm_nonneg w) _)

private lemma norm_zForm_le {n : ℕ} (θ : ℝ) (ξ : ℝ × (Fin n → ℝ)) :
    ‖zForm θ ξ‖ ≤ ξ.1 ^ 2 + ∑ j : Fin n, (ξ.2 j) ^ 2 := by
  unfold zForm
  have h1 : (2 : ℂ) * Complex.I * (θ : ℂ) = ((2 * θ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  calc ‖Complex.exp (2 * Complex.I * (θ : ℂ)) * ((ξ.1 ^ 2 : ℝ) : ℂ) +
          ((∑ j : Fin n, (ξ.2 j) ^ 2 : ℝ) : ℂ)‖
      ≤ ‖Complex.exp (2 * Complex.I * (θ : ℂ)) * ((ξ.1 ^ 2 : ℝ) : ℂ)‖ +
          ‖((∑ j : Fin n, (ξ.2 j) ^ 2 : ℝ) : ℂ)‖ := norm_add_le _ _
    _ = ξ.1 ^ 2 + ∑ j : Fin n, (ξ.2 j) ^ 2 := by
      rw [norm_mul, h1, Complex.norm_exp_ofReal_mul_I, one_mul,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
        Real.norm_of_nonneg (sum_sq_nonneg _)]

private lemma zForm_cpow_tendsto_of_re_neg {n : ℕ} {α : ℂ} (hre : α.re < 0)
    (ξ : ℝ × (Fin n → ℝ)) :
    Tendsto (fun θ : ℝ => (zForm θ ξ) ^ (-α))
      (nhdsWithin (-Real.pi / 2) (Set.Ioi (-Real.pi / 2)))
      (nhds (boundaryPow α (lorentzQ ξ))) := by
  by_cases hq : lorentzQ ξ = 0
  · have hbp : boundaryPow α (lorentzQ ξ) = 0 := by
      unfold boundaryPow
      rw [hq]
      simp
    rw [hbp, tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun θ : ℝ => ‖zForm θ ξ‖)
        (nhdsWithin (-Real.pi / 2) (Set.Ioi (-Real.pi / 2))) (nhds 0) := by
      have hz : Tendsto (fun θ : ℝ => zForm θ ξ)
          (nhdsWithin (-Real.pi / 2) (Set.Ioi (-Real.pi / 2))) (nhds (lorentzQ ξ : ℂ)) :=
        (zForm_tendsto_lorentzQ ξ).mono_left nhdsWithin_le_nhds
      rw [hq] at hz
      simpa using hz.norm
    have hrpow : Tendsto (fun θ : ℝ => ‖zForm θ ξ‖ ^ (-α.re) * Real.exp (|α.im| * Real.pi))
        (nhdsWithin (-Real.pi / 2) (Set.Ioi (-Real.pi / 2))) (nhds 0) := by
      have h0 : Tendsto (fun r : ℝ => r ^ (-α.re)) (nhds 0) (nhds 0) := by
        simpa [Real.zero_rpow (by linarith : -α.re ≠ 0)] using
          ((Real.continuous_rpow_const (by linarith : 0 ≤ -α.re)).continuousAt (x := 0)).tendsto
      simpa using (h0.comp hlim).mul_const (Real.exp (|α.im| * Real.pi))
    exact squeeze_zero (fun _ => norm_nonneg _) (fun _ => norm_cpow_le_of_re_pos hre) hrpow
  · exact zForm_cpow_tendsto_of_lorentzQ_ne_zero α ξ hq

private lemma tendsto_integral_of_re_neg {n : ℕ} {α : ℂ} (hre : α.re < 0)
    {φ : ℝ × (Fin n → ℝ) → ℂ} (hcont : Continuous φ) (hsupp : HasCompactSupport φ) :
    Tendsto (fun θ : ℝ => ∫ ξ, (zForm θ ξ) ^ (-α) * φ ξ)
      (nhdsWithin (-Real.pi / 2) (Set.Ioi (-Real.pi / 2)))
      (nhds (∫ ξ, boundaryPow α (lorentzQ ξ) * φ ξ)) := by
  let K : Set (ℝ × (Fin n → ℝ)) := tsupport φ
  have hK : IsCompact K := hsupp
  let rad : ℝ × (Fin n → ℝ) → ℝ := fun ξ => ξ.1 ^ 2 + ∑ j : Fin n, (ξ.2 j) ^ 2
  have hrad_cont : Continuous rad := by
    unfold rad
    fun_prop
  obtain ⟨R, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ ξ ∈ K, rad ξ ≤ R := by
    by_cases hne : K.Nonempty
    · obtain ⟨ξ₀, _, hmax⟩ := hK.exists_isMaxOn hne hrad_cont.continuousOn
      exact ⟨max 0 (rad ξ₀), le_max_left _ _, fun ξ hξ => le_trans (hmax hξ) (le_max_right _ _)⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨0, le_rfl, fun ξ hξ => by rw [hne] at hξ; cases hξ⟩
  let C : ℝ := R ^ (-α.re) * Real.exp (|α.im| * Real.pi)
  have hIoo : Set.Ioo (-Real.pi / 2) 0 ∈ nhdsWithin (-Real.pi / 2) (Set.Ioi (-Real.pi / 2)) :=
    Ioo_mem_nhdsGT (by linarith [Real.pi_pos])
  refine tendsto_integral_filter_of_dominated_convergence (fun ξ => C * ‖φ ξ‖) ?_ ?_ ?_ ?_
  · filter_upwards [hIoo] with θ hθ
    have hcont_θ : Continuous (fun ξ : ℝ × (Fin n → ℝ) => (zForm θ ξ) ^ (-α) * φ ξ) := by
      have hz_cont : Continuous (fun ξ : ℝ × (Fin n → ℝ) => zForm θ ξ) := by
        unfold zForm
        fun_prop
      have hcpow_cont : Continuous (fun ξ : ℝ × (Fin n → ℝ) => (zForm θ ξ) ^ (-α)) := by
        rw [continuous_iff_continuousAt]
        intro ξ
        by_cases hξ : ξ = 0
        · subst hξ
          rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
          have hz0 : zForm θ (0 : ℝ × (Fin n → ℝ)) = 0 := by simp [zForm]
          have hne : -α ≠ 0 := by
            intro h0
            have : (-α).re = 0 := by rw [h0]; simp
            simp at this
            linarith
          rw [hz0, Complex.zero_cpow hne]
          simp only [sub_zero]
          have hnorm0 : Tendsto (fun x : ℝ × (Fin n → ℝ) => ‖zForm θ x‖) (nhds 0) (nhds 0) := by
            simpa [hz0] using (hz_cont.continuousAt (x := (0 : ℝ × (Fin n → ℝ)))).norm.tendsto
          have hrpow : Tendsto (fun x : ℝ × (Fin n → ℝ) =>
              ‖zForm θ x‖ ^ (-α.re) * Real.exp (|α.im| * Real.pi)) (nhds 0) (nhds 0) := by
            have h0 : Tendsto (fun r : ℝ => r ^ (-α.re)) (nhds 0) (nhds 0) := by
              simpa [Real.zero_rpow (by linarith : -α.re ≠ 0)] using
                ((Real.continuous_rpow_const (by linarith : 0 ≤ -α.re)).continuousAt (x := 0)).tendsto
            simpa using (h0.comp hnorm0).mul_const (Real.exp (|α.im| * Real.pi))
          exact squeeze_zero (fun _ => norm_nonneg _) (fun _ => norm_cpow_le_of_re_pos hre) hrpow
        · exact (((hasDerivAt_id (zForm θ ξ)).cpow_const (zForm_mem_slitPlane hθ.1 hθ.2 hξ)).continuousAt).comp
            (f := fun p => zForm θ p) hz_cont.continuousAt
      exact hcpow_cont.mul hcont
    exact hcont_θ.aestronglyMeasurable
  · filter_upwards [hIoo] with θ _
    filter_upwards with ξ
    by_cases hξ : ξ ∈ K
    · rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      calc ‖(zForm θ ξ) ^ (-α)‖
          ≤ ‖zForm θ ξ‖ ^ (-α.re) * Real.exp (|α.im| * Real.pi) := norm_cpow_le_of_re_pos hre
        _ ≤ R ^ (-α.re) * Real.exp (|α.im| * Real.pi) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
          exact Real.rpow_le_rpow (norm_nonneg _) (le_trans (norm_zForm_le θ ξ) (hR.2 ξ hξ))
            (by linarith)
    · have h0 : φ ξ = 0 := image_eq_zero_of_notMem_tsupport hξ
      simp [h0]
  · exact (hcont.norm.integrable_of_hasCompactSupport hsupp.norm).const_mul C
  · filter_upwards with ξ
    exact (zForm_cpow_tendsto_of_re_neg hre ξ).mul_const (φ ξ)

private lemma tendsto_integral_of_posQ {n : ℕ} (α : ℂ)
    {φ : ℝ × (Fin n → ℝ) → ℂ} (hφ : IsTestOnPosQ φ) :
    Tendsto (fun θ : ℝ => ∫ ξ, (zForm θ ξ) ^ (-α) * φ ξ)
      (nhdsWithin (-Real.pi / 2) (Set.Ioi (-Real.pi / 2)))
      (nhds (∫ ξ, boundaryPow α (lorentzQ ξ) * φ ξ)) := by
  obtain ⟨hcont, hsupp, hposQ⟩ := hφ
  let K : Set (ℝ × (Fin n → ℝ)) := tsupport φ
  by_cases hne : K.Nonempty
  · have hq_cont : Continuous (lorentzQ (n := n)) := by
      unfold lorentzQ
      fun_prop
    obtain ⟨ξ_min, hξ_min_mem, hmin⟩ := hsupp.exists_isMinOn hne hq_cont.continuousOn
    let δ : ℝ := lorentzQ ξ_min
    have hδ : 0 < δ := hposQ ξ_min hξ_min_mem
    let rad : ℝ × (Fin n → ℝ) → ℝ := fun ξ => ξ.1 ^ 2 + ∑ j : Fin n, (ξ.2 j) ^ 2
    have hrad_cont : Continuous rad := by
      unfold rad
      fun_prop
    obtain ⟨ξ_max, hξ_max_mem, hmax⟩ := hsupp.exists_isMaxOn hne hrad_cont.continuousOn
    let R : ℝ := max δ (rad ξ_max)
    have hδR : δ ≤ R := le_max_left _ _
    have hRpos : 0 < R := lt_of_lt_of_le hδ hδR
    let C : ℝ := max (δ ^ (-α.re)) (R ^ (-α.re)) * Real.exp (|α.im| * Real.pi)
    have hz_bounds : ∀ (θ : ℝ) (ξ : ℝ × (Fin n → ℝ)), ξ ∈ K →
        δ ≤ (zForm θ ξ).re ∧ ‖zForm θ ξ‖ ≤ R := by
      intro θ ξ hξ
      have hre_ge : δ ≤ (zForm θ ξ).re := by
        rw [zForm_re]
        have hcos : -1 ≤ Real.cos (2 * θ) := Real.neg_one_le_cos (2 * θ)
        have hle : -(ξ.1 ^ 2) ≤ Real.cos (2 * θ) * ξ.1 ^ 2 := by nlinarith [sq_nonneg ξ.1]
        have hqle : δ ≤ lorentzQ ξ := hmin hξ
        unfold lorentzQ at hqle
        linarith
      have hnorm_le : ‖zForm θ ξ‖ ≤ R :=
        le_trans (norm_zForm_le θ ξ) (le_trans (hmax hξ) (le_max_right _ _))
      exact ⟨hre_ge, hnorm_le⟩
    have hnorm_bound : ∀ (θ : ℝ) (ξ : ℝ × (Fin n → ℝ)), ξ ∈ K →
        ‖(zForm θ ξ) ^ (-α)‖ ≤ C := by
      intro θ ξ hξ
      obtain ⟨hre_ge, hnorm_le⟩ := hz_bounds θ ξ hξ
      have hnorm_ge : δ ≤ ‖zForm θ ξ‖ := le_trans hre_ge (Complex.re_le_norm _)
      have hw_ne : zForm θ ξ ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hnorm_ge
        linarith
      rw [Complex.norm_cpow_of_ne_zero hw_ne]
      simp only [Complex.neg_re, Complex.neg_im]
      rw [div_eq_mul_inv, ← Real.exp_neg, mul_neg, neg_neg, mul_comm (zForm θ ξ).arg α.im]
      have harg : α.im * (zForm θ ξ).arg ≤ |α.im| * Real.pi := by
        calc α.im * (zForm θ ξ).arg ≤ |α.im * (zForm θ ξ).arg| := le_abs_self _
          _ = |α.im| * |(zForm θ ξ).arg| := abs_mul _ _
          _ ≤ |α.im| * Real.pi :=
            mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi _) (abs_nonneg _)
      have hrpow_le : ‖zForm θ ξ‖ ^ (-α.re) ≤ max (δ ^ (-α.re)) (R ^ (-α.re)) := by
        by_cases hsign : 0 ≤ -α.re
        · exact le_trans (Real.rpow_le_rpow (norm_nonneg _) hnorm_le hsign) (le_max_right _ _)
        · push Not at hsign
          exact le_trans (Real.rpow_le_rpow_of_nonpos hδ hnorm_ge (le_of_lt hsign))
            (le_max_left _ _)
      exact mul_le_mul hrpow_le (Real.exp_le_exp.mpr harg) (Real.exp_nonneg _)
        (le_trans (Real.rpow_nonneg (le_of_lt hδ) _) (le_max_left _ _))
    have hIoo : Set.Ioo (-Real.pi / 2) 0 ∈ nhdsWithin (-Real.pi / 2) (Set.Ioi (-Real.pi / 2)) :=
      Ioo_mem_nhdsGT (by linarith [Real.pi_pos])
    refine tendsto_integral_filter_of_dominated_convergence (fun ξ => C * ‖φ ξ‖) ?_ ?_ ?_ ?_
    · filter_upwards [hIoo] with θ _
      have hcont_θ : Continuous (fun ξ : ℝ × (Fin n → ℝ) => (zForm θ ξ) ^ (-α) * φ ξ) := by
        rw [continuous_iff_continuousAt]
        intro ξ
        by_cases hξ : ξ ∈ K
        · have hz_cont : ContinuousAt (fun x : ℝ × (Fin n → ℝ) => zForm θ x) ξ := by
            unfold zForm
            fun_prop
          have hslit : zForm θ ξ ∈ Complex.slitPlane := by
            rw [Complex.mem_slitPlane_iff]
            left
            linarith [(hz_bounds θ ξ hξ).1]
          exact ((((hasDerivAt_id (zForm θ ξ)).cpow_const hslit).continuousAt).comp
            (f := fun p => zForm θ p) hz_cont).mul hcont.continuousAt
        · have hopen : IsOpen Kᶜ := (isClosed_tsupport φ).isOpen_compl
          have hzero : (fun x => (zForm θ x) ^ (-α) * φ x) =ᶠ[nhds ξ] 0 := by
            filter_upwards [hopen.mem_nhds hξ] with x hx
            simp [image_eq_zero_of_notMem_tsupport hx]
          exact continuousAt_const.congr hzero.symm
      exact hcont_θ.aestronglyMeasurable
    · filter_upwards [hIoo] with θ _
      filter_upwards with ξ
      by_cases hξ : ξ ∈ K
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hnorm_bound θ ξ hξ) (norm_nonneg _)
      · have h0 : φ ξ = 0 := image_eq_zero_of_notMem_tsupport hξ
        simp [h0]
    · exact (hcont.norm.integrable_of_hasCompactSupport hsupp.norm).const_mul C
    · filter_upwards with ξ
      by_cases hξ : ξ ∈ K
      · exact (zForm_cpow_tendsto_of_lorentzQ_ne_zero α ξ (ne_of_gt (hposQ ξ hξ))).mul_const (φ ξ)
      · have h0 : φ ξ = 0 := image_eq_zero_of_notMem_tsupport hξ
        simp [h0]
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hzero : ∀ ξ, φ ξ = 0 := by
      intro ξ
      apply image_eq_zero_of_notMem_tsupport
      change ξ ∉ K
      rw [hne]
      exact Set.notMem_empty ξ
    simp [hzero]

private lemma tsupport_regOp_subset {n : ℕ} (φ : ℝ × (Fin n → ℝ) → ℂ) :
    tsupport (regOp φ) ⊆ tsupport φ := by
  intro ξ hξ
  by_contra hnot
  have hopen : IsOpen (tsupport φ)ᶜ := (isClosed_tsupport φ).isOpen_compl
  have hzero : ∀ᶠ p in nhds ξ, regOp φ p = 0 := by
    filter_upwards [hopen.mem_nhds hnot] with p hp
    have hslice : (fun x : ℝ => φ (x, p.2) / (2 * (x : ℂ))) =ᶠ[nhds p.1] 0 := by
      have hcont_p : Continuous (fun x : ℝ => (x, p.2)) := by fun_prop
      have hmem : (fun x : ℝ => (x, p.2)) ⁻¹' (tsupport φ)ᶜ ∈ nhds p.1 :=
        hcont_p.continuousAt.preimage_mem_nhds (hopen.mem_nhds hp)
      filter_upwards [hmem] with x hx
      simp [image_eq_zero_of_notMem_tsupport hx]
    unfold regOp
    rw [hslice.deriv_eq]
    simp
  have hnot' : ξ ∉ tsupport (regOp φ) := notMem_tsupport_iff_eventuallyEq.mpr hzero
  exact hnot' hξ

private lemma isTestOnNonzeroX_regOp {n k : ℕ} {φ : ℝ × (Fin n → ℝ) → ℂ}
    (hφ : IsTestOnNonzeroX (k + 1) φ) :
    IsTestOnNonzeroX k (regOp φ) := by
  obtain ⟨hdiff, hsupp, hnz⟩ := hφ
  let g : ℝ × (Fin n → ℝ) → ℂ := fun ξ => φ ξ / (2 * (ξ.1 : ℂ))
  have hg_diff : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) g := by
    rw [contDiff_iff_contDiffAt]
    intro ξ
    by_cases hξ : ξ ∈ tsupport φ
    · have hx : ξ.1 ≠ 0 := hnz ξ hξ
      have hden : (2 : ℂ) * (ξ.1 : ℂ) ≠ 0 := by
        simp [hx]
      have hf1 : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) φ ξ := hdiff.contDiffAt
      have hf2 : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞)
          (fun p : ℝ × (Fin n → ℝ) => (2 : ℂ) * (p.1 : ℂ)) ξ :=
        contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp ξ contDiffAt_fst)
      exact hf1.mul (hf2.inv hden)
    · have hopen : IsOpen (tsupport φ)ᶜ := (isClosed_tsupport φ).isOpen_compl
      have hzero : g =ᶠ[nhds ξ] 0 := by
        filter_upwards [hopen.mem_nhds hξ] with p hp
        simp [g, image_eq_zero_of_notMem_tsupport hp]
      exact contDiffAt_const.congr_of_eventuallyEq hzero
  have hreg_eq : regOp φ = fun ξ => -((fderiv ℝ g ξ) ((1 : ℝ), (0 : Fin n → ℝ))) := by
    funext ξ
    have hdg : DifferentiableAt ℝ g ξ :=
      hg_diff.differentiable (by norm_num) ξ
    have hline : HasDerivAt (fun x : ℝ => (x, ξ.2)) ((1 : ℝ), (0 : Fin n → ℝ)) ξ.1 :=
      (hasDerivAt_id ξ.1).prodMk (hasDerivAt_const ξ.1 ξ.2)
    have hcomp : HasDerivAt (fun x : ℝ => g (x, ξ.2))
        ((fderiv ℝ g ξ) ((1 : ℝ), (0 : Fin n → ℝ))) ξ.1 := by
      change HasDerivAt (g ∘ fun x : ℝ => (x, ξ.2)) ((fderiv ℝ g ξ) ((1 : ℝ), (0 : Fin n → ℝ))) ξ.1
      exact hdg.hasFDerivAt.comp_hasDerivAt ξ.1 hline
    unfold regOp
    rw [hcomp.deriv]
  have hreg_diff : ContDiff ℝ (k : ℕ) (regOp φ) := by
    rw [hreg_eq]
    have hfd : ContDiff ℝ (k : ℕ) (fderiv ℝ g) :=
      hg_diff.fderiv_right (by norm_cast)
    exact (hfd.clm_apply contDiff_const).neg
  have hreg_supp : HasCompactSupport (regOp φ) :=
    hsupp.of_isClosed_subset (isClosed_tsupport (regOp φ)) (tsupport_regOp_subset φ)
  have hreg_nz : ∀ ξ ∈ tsupport (regOp φ), ξ.1 ≠ 0 :=
    fun ξ hξ => hnz ξ (tsupport_regOp_subset φ hξ)
  exact ⟨hreg_diff, hreg_supp, hreg_nz⟩

private lemma isTestOnNonzeroX_iterate {n k : ℕ} {φ : ℝ × (Fin n → ℝ) → ℂ}
    (j : ℕ) (hφ : IsTestOnNonzeroX (k + j) φ) :
    IsTestOnNonzeroX k (regOp^[j] φ) := by
  induction j generalizing k φ with
  | zero => exact hφ
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    have h1 : IsTestOnNonzeroX (k + j) (regOp φ) :=
      isTestOnNonzeroX_regOp (by simpa [Nat.add_assoc] using hφ)
    exact ih h1

private lemma hasDerivAt_zForm_x {n : ℕ} (θ : ℝ) (x : ℝ) (y : Fin n → ℝ) :
    HasDerivAt (fun t : ℝ => zForm θ (t, y))
      (Complex.exp (2 * Complex.I * (θ : ℂ)) * (2 * (x : ℂ))) x := by
  unfold zForm
  have hsq : HasDerivAt (fun t : ℝ => ((t ^ 2 : ℝ) : ℂ)) (2 * (x : ℂ)) x := by
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using h1.ofReal_comp
  simpa using (hsq.const_mul (Complex.exp (2 * Complex.I * (θ : ℂ)))).add_const
    ((∑ j : Fin n, (y j) ^ 2 : ℝ) : ℂ)

private lemma intervalIntegral_ibp_on_nonzero {n : ℕ} {θ a b : ℝ}
    (hlo : -Real.pi / 2 < θ) (hhi : θ < 0) (hab : a ≤ b)
    (h0not : (0 : ℝ) ∉ Set.Icc a b)
    {y : Fin n → ℝ} {φ : ℝ × (Fin n → ℝ) → ℂ} (hφ : IsTestOnNonzeroX 1 φ)
    (ha0 : φ (a, y) = 0) (hb0 : φ (b, y) = 0)
    {F f : ℂ → ℂ} (hFf : ∀ w ∈ Complex.slitPlane, HasDerivAt F (f w) w)
    (hf_cont : ContinuousOn f Complex.slitPlane) :
    ∫ x in a..b, f (zForm θ (x, y)) * φ (x, y) =
      Complex.exp (-(2 * Complex.I * (θ : ℂ))) *
        ∫ x in a..b, F (zForm θ (x, y)) * regOp φ (x, y) := by
  let u : ℝ → ℂ := fun x => F (zForm θ (x, y))
  let u' : ℝ → ℂ := fun x =>
    f (zForm θ (x, y)) * (Complex.exp (2 * Complex.I * (θ : ℂ)) * (2 * (x : ℂ)))
  let v : ℝ → ℂ := fun x => φ (x, y) / (2 * (x : ℂ))
  let v' : ℝ → ℂ := fun x => -regOp φ (x, y)
  have hnz_Icc : ∀ x ∈ Set.Icc a b, x ≠ 0 := by
    intro x hx hx0
    rw [hx0] at hx
    exact h0not hx
  have hslit_Icc : ∀ x ∈ Set.Icc a b, zForm θ (x, y) ∈ Complex.slitPlane := by
    intro x hx
    have hpair : (x, y) ≠ 0 := by
      intro h0
      exact hnz_Icc x hx (congrArg Prod.fst h0)
    exact zForm_mem_slitPlane hlo hhi hpair
  have hu : ∀ x ∈ Set.uIcc a b, HasDerivAt u (u' x) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    exact (hFf _ (hslit_Icc x hx)).comp x (hasDerivAt_zForm_x θ x y)
  have hv : ∀ x ∈ Set.uIcc a b, HasDerivAt v (v' x) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hxne : x ≠ 0 := hnz_Icc x hx
    have hdiff_φ : DifferentiableAt ℝ (fun t : ℝ => φ (t, y)) x :=
      (hφ.1.differentiable (by norm_num) (x, y)).comp x
        ((differentiableAt_id).prodMk (differentiableAt_const y))
    have hdiff_den : DifferentiableAt ℝ (fun t : ℝ => (2 : ℂ) * (t : ℂ)) x := by
      fun_prop
    have hden_ne : (2 : ℂ) * (x : ℂ) ≠ 0 := by simp [hxne]
    have hdiff_v : DifferentiableAt ℝ v x := hdiff_φ.div hdiff_den hden_ne
    have hdv : deriv v x = v' x := by
      simp [v', regOp, v]
    rw [← hdv]
    exact hdiff_v.hasDerivAt
  have hz_cont : Continuous (fun x : ℝ => zForm θ (x, y)) := by
    unfold zForm
    fun_prop
  have hu'_int : IntervalIntegrable u' volume a b := by
    have hcont : ContinuousOn u' (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      have h1 : ContinuousOn (fun x => f (zForm θ (x, y))) (Set.Icc a b) :=
        hf_cont.comp hz_cont.continuousOn (fun x hx => hslit_Icc x hx)
      have h2 : ContinuousOn (fun x : ℝ => Complex.exp (2 * Complex.I * (θ : ℂ)) * (2 * (x : ℂ)))
          (Set.Icc a b) := by fun_prop
      exact h1.mul h2
    exact hcont.intervalIntegrable
  have hv'_int : IntervalIntegrable v' volume a b := by
    have hreg : IsTestOnNonzeroX 0 (regOp φ) := isTestOnNonzeroX_regOp hφ
    have hcont : Continuous v' :=
      (hreg.1.continuous.comp (continuous_id.prodMk continuous_const)).neg
    exact hcont.intervalIntegrable a b
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'_int hv'_int
  have hva : v a = 0 := by simp [v, ha0]
  have hvb : v b = 0 := by simp [v, hb0]
  rw [hva, hvb, mul_zero, mul_zero, sub_zero, zero_sub] at hibp
  have hlhs : ∫ x in a..b, u x * v' x = -∫ x in a..b, F (zForm θ (x, y)) * regOp φ (x, y) := by
    simp only [u, v', mul_neg, intervalIntegral.integral_neg]
  have hrhs : ∫ x in a..b, u' x * v x =
      Complex.exp (2 * Complex.I * (θ : ℂ)) * ∫ x in a..b, f (zForm θ (x, y)) * φ (x, y) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hnz_Icc x hx)
    simp only [u', v]
    field_simp [hx_ne]
  rw [hlhs, hrhs] at hibp
  have hcancel : ∫ x in a..b, F (zForm θ (x, y)) * regOp φ (x, y) =
      Complex.exp (2 * Complex.I * (θ : ℂ)) * ∫ x in a..b, f (zForm θ (x, y)) * φ (x, y) := by
    exact neg_inj.mp hibp
  rw [hcancel, ← mul_assoc, ← Complex.exp_add]
  simp

private lemma integral_eq_two_intervalIntegrals_of_integrable {g : ℝ → ℂ} {δ R : ℝ}
    (hδ : 0 < δ) (hδR : δ < R) (hint : Integrable g volume)
    (hsupp : ∀ x : ℝ, g x ≠ 0 → δ < |x| ∧ |x| < R) :
    ∫ x : ℝ, g x = (∫ x in (-R)..(-δ), g x) + (∫ x in δ..R, g x) := by
  have hsub : Function.support g ⊆ Set.Ioc (-R) (-δ) ∪ Set.Ioc δ R := by
    intro x hx
    obtain ⟨h1, h2⟩ := hsupp x hx
    rcases le_or_gt 0 x with hnn | hneg
    · right
      rw [abs_of_nonneg hnn] at h1 h2
      exact ⟨h1, le_of_lt h2⟩
    · left
      rw [abs_of_neg hneg] at h1 h2
      exact ⟨by linarith, by linarith⟩
  have hdisj : Disjoint (Set.Ioc (-R) (-δ)) (Set.Ioc δ R) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    linarith [hx1.2, hx2.1]
  have heq : ∫ x : ℝ, g x = ∫ x in Set.Ioc (-R) (-δ) ∪ Set.Ioc δ R, g x := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro x hx
    by_contra hne
    exact hx (hsub hne)
  rw [heq, setIntegral_union hdisj measurableSet_Ioc hint.integrableOn hint.integrableOn,
    ← intervalIntegral.integral_of_le (by linarith : -R ≤ -δ),
    ← intervalIntegral.integral_of_le (by linarith : δ ≤ R)]

private lemma one_step_ibp_prod {n : ℕ} {θ : ℝ} (hlo : -Real.pi / 2 < θ) (hhi : θ < 0)
    {φ : ℝ × (Fin n → ℝ) → ℂ} (hφ : IsTestOnNonzeroX 1 φ)
    {F f : ℂ → ℂ} (hFf : ∀ w ∈ Complex.slitPlane, HasDerivAt F (f w) w)
    (hF_cont : ContinuousOn F Complex.slitPlane)
    (hf_cont : ContinuousOn f Complex.slitPlane) :
    ∫ ξ, f (zForm θ ξ) * φ ξ =
      Complex.exp (-(2 * Complex.I * (θ : ℂ))) * ∫ ξ, F (zForm θ ξ) * regOp φ ξ := by
  let K : Set (ℝ × (Fin n → ℝ)) := tsupport φ
  have hreg : IsTestOnNonzeroX 0 (regOp φ) := isTestOnNonzeroX_regOp hφ
  have hcont_mul : ∀ (G : ℂ → ℂ) (ψ : ℝ × (Fin n → ℝ) → ℂ),
      ContinuousOn G Complex.slitPlane → Continuous ψ → tsupport ψ ⊆ K →
      Continuous (fun ξ => G (zForm θ ξ) * ψ ξ) := by
    intro G ψ hGc hψc hψsub
    rw [continuous_iff_continuousAt]
    intro ξ
    by_cases hξ : ξ ∈ K
    · have hpair : ξ ≠ 0 := by
        intro h0
        exact hφ.2.2 ξ hξ (congrArg Prod.fst h0)
      have hz_cont : ContinuousAt (fun p : ℝ × (Fin n → ℝ) => zForm θ p) ξ := by
        unfold zForm
        fun_prop
      have hG_at : ContinuousAt G (zForm θ ξ) :=
        hGc.continuousAt (Complex.isOpen_slitPlane.mem_nhds (zForm_mem_slitPlane hlo hhi hpair))
      exact (hG_at.comp hz_cont).mul hψc.continuousAt
    · have hopen : IsOpen Kᶜ := (isClosed_tsupport φ).isOpen_compl
      have hzero : (fun p => G (zForm θ p) * ψ p) =ᶠ[nhds ξ] 0 := by
        filter_upwards [hopen.mem_nhds hξ] with p hp
        have hp' : p ∉ tsupport ψ := fun h => hp (hψsub h)
        simp [image_eq_zero_of_notMem_tsupport hp']
      exact continuousAt_const.congr hzero.symm
  have hsupp_mul : ∀ (G : ℂ → ℂ) (ψ : ℝ × (Fin n → ℝ) → ℂ), HasCompactSupport ψ →
      HasCompactSupport (fun ξ => G (zForm θ ξ) * ψ ξ) := by
    intro G ψ hψs
    exact hψs.mul_left
  have hint_lhs : Integrable (fun ξ => f (zForm θ ξ) * φ ξ) volume :=
    (hcont_mul f φ hf_cont hφ.1.continuous Set.Subset.rfl).integrable_of_hasCompactSupport
      (hsupp_mul f φ hφ.2.1)
  have hint_rhs : Integrable (fun ξ => F (zForm θ ξ) * regOp φ ξ) volume :=
    (hcont_mul F (regOp φ) hF_cont hreg.1.continuous (tsupport_regOp_subset φ)).integrable_of_hasCompactSupport
      (hsupp_mul F (regOp φ) hreg.2.1)
  rw [Measure.volume_eq_prod, MeasureTheory.integral_prod_symm _ hint_lhs,
    MeasureTheory.integral_prod_symm _ hint_rhs, ← MeasureTheory.integral_const_mul]
  by_cases hne : K.Nonempty
  · have habs_cont : Continuous (fun ξ : ℝ × (Fin n → ℝ) => |ξ.1|) := by fun_prop
    obtain ⟨ξ_min, hξ_min, hmin⟩ := hφ.2.1.exists_isMinOn hne habs_cont.continuousOn
    obtain ⟨ξ_max, _, hmax⟩ := hφ.2.1.exists_isMaxOn hne habs_cont.continuousOn
    let δ : ℝ := |ξ_min.1| / 2
    let R : ℝ := |ξ_max.1| + 1
    have hδ_pos : 0 < δ := by
      have : 0 < |ξ_min.1| := abs_pos.mpr (hφ.2.2 ξ_min hξ_min)
      dsimp [δ]; linarith
    have hδR : δ < R := by
      have hle : |ξ_min.1| ≤ |ξ_max.1| := hmax hξ_min
      dsimp [δ, R]; linarith [abs_nonneg ξ_min.1]
    have hsupp_bounds : ∀ ξ ∈ K, δ < |ξ.1| ∧ |ξ.1| < R := by
      intro ξ hξ
      have h1 : |ξ_min.1| ≤ |ξ.1| := hmin hξ
      have h2 : |ξ.1| ≤ |ξ_max.1| := hmax hξ
      have hpos : 0 < |ξ_min.1| := abs_pos.mpr (hφ.2.2 ξ_min hξ_min)
      exact ⟨by dsimp [δ]; linarith, by dsimp [R]; linarith⟩
    apply MeasureTheory.integral_congr_ae
    filter_upwards with y
    have hcont_l : Continuous (fun x => f (zForm θ (x, y)) * φ (x, y)) :=
      (hcont_mul f φ hf_cont hφ.1.continuous Set.Subset.rfl).comp
        (continuous_id.prodMk continuous_const)
    have hcont_r : Continuous (fun x => F (zForm θ (x, y)) * regOp φ (x, y)) :=
      (hcont_mul F (regOp φ) hF_cont hreg.1.continuous (tsupport_regOp_subset φ)).comp
        (continuous_id.prodMk continuous_const)
    have hsupp_l : ∀ x : ℝ, f (zForm θ (x, y)) * φ (x, y) ≠ 0 → δ < |x| ∧ |x| < R := by
      intro x hx
      have hφx : φ (x, y) ≠ 0 := right_ne_zero_of_mul hx
      exact hsupp_bounds (x, y) (subset_tsupport φ hφx)
    have hsupp_r : ∀ x : ℝ, F (zForm θ (x, y)) * regOp φ (x, y) ≠ 0 → δ < |x| ∧ |x| < R := by
      intro x hx
      have hrx : regOp φ (x, y) ≠ 0 := right_ne_zero_of_mul hx
      exact hsupp_bounds (x, y) (tsupport_regOp_subset φ (subset_tsupport (regOp φ) hrx))
    have hint_l : Integrable (fun x => f (zForm θ (x, y)) * φ (x, y)) volume := by
      refine hcont_l.integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) ?_
      intro x hx
      have hlt := (hsupp_l x hx).2
      rw [abs_lt] at hlt
      exact ⟨le_of_lt hlt.1, le_of_lt hlt.2⟩
    have hint_r : Integrable (fun x => F (zForm θ (x, y)) * regOp φ (x, y)) volume := by
      refine hcont_r.integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) ?_
      intro x hx
      have hlt := (hsupp_r x hx).2
      rw [abs_lt] at hlt
      exact ⟨le_of_lt hlt.1, le_of_lt hlt.2⟩
    have hφ_zero_at : ∀ x : ℝ, (|x| ≤ δ ∨ R ≤ |x|) → φ (x, y) = 0 := by
      intro x hx
      by_contra hne'
      have hb := hsupp_bounds (x, y) (subset_tsupport φ hne')
      rcases hx with h1 | h2 <;> linarith
    have h1 := intervalIntegral_ibp_on_nonzero hlo hhi (by linarith : -R ≤ -δ)
      (by intro h0; linarith [h0.2]) hφ
      (hφ_zero_at (-R) (Or.inr (by rw [abs_neg, abs_of_pos (by linarith)])))
      (hφ_zero_at (-δ) (Or.inl (by rw [abs_neg, abs_of_pos hδ_pos])))
      hFf hf_cont
    have h2 := intervalIntegral_ibp_on_nonzero hlo hhi (by linarith : δ ≤ R)
      (by intro h0; linarith [h0.1]) hφ
      (hφ_zero_at δ (Or.inl (by rw [abs_of_pos hδ_pos])))
      (hφ_zero_at R (Or.inr (by rw [abs_of_pos (by linarith)])))
      hFf hf_cont
    rw [integral_eq_two_intervalIntegrals_of_integrable hδ_pos hδR hint_l hsupp_l,
      integral_eq_two_intervalIntegrals_of_integrable hδ_pos hδR hint_r hsupp_r,
      h1, h2, mul_add]
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hφ0 : ∀ ξ, φ ξ = 0 := fun ξ =>
      image_eq_zero_of_notMem_tsupport (by change ξ ∉ K; rw [hne]; exact Set.notMem_empty ξ)
    have hr0 : ∀ ξ, regOp φ ξ = 0 := fun ξ =>
      image_eq_zero_of_notMem_tsupport (fun h => by
        have hmem : ξ ∈ K := tsupport_regOp_subset φ h
        rw [hne] at hmem
        exact Set.notMem_empty ξ hmem)
    simp [hφ0, hr0]

private lemma one_step_ibp_cpow {n : ℕ} {α : ℂ} {θ : ℝ}
    (hlo : -Real.pi / 2 < θ) (hhi : θ < 0) (hα : 1 - α ≠ 0)
    {φ : ℝ × (Fin n → ℝ) → ℂ} (hφ : IsTestOnNonzeroX 1 φ) :
    ∫ ξ, (zForm θ ξ) ^ (-α) * φ ξ =
      (Complex.exp (-(2 * Complex.I * (θ : ℂ))) / (1 - α)) *
        ∫ ξ, (zForm θ ξ) ^ (1 - α) * regOp φ ξ := by
  let F : ℂ → ℂ := fun w => w ^ (1 - α) / (1 - α)
  let f : ℂ → ℂ := fun w => w ^ (-α)
  have hFf : ∀ w ∈ Complex.slitPlane, HasDerivAt F (f w) w := by
    intro w hw
    have h1 : HasDerivAt (fun z : ℂ => z ^ (1 - α)) ((1 - α) * w ^ ((1 - α) - 1)) w := by
      simpa using (hasDerivAt_id w).cpow_const (c := 1 - α) hw
    have h2 : HasDerivAt F (((1 - α) * w ^ ((1 - α) - 1)) / (1 - α)) w := h1.div_const (1 - α)
    have hsimp : ((1 - α) * w ^ ((1 - α) - 1)) / (1 - α) = f w := by
      have hexp : (1 - α) - 1 = -α := by ring
      rw [hexp, mul_div_cancel_left₀ _ hα]
    rw [hsimp] at h2
    exact h2
  have hF_cont : ContinuousOn F Complex.slitPlane := by
    intro w hw
    exact ((((hasDerivAt_id _).cpow_const hw).continuousAt).div_const (1 - α)).continuousWithinAt
  have hf_cont : ContinuousOn f Complex.slitPlane := by
    intro w hw
    exact (((hasDerivAt_id _).cpow_const hw).continuousAt).continuousWithinAt
  have hibp := one_step_ibp_prod hlo hhi hφ hFf hF_cont hf_cont
  have hfactor : ∫ ξ, F (zForm θ ξ) * regOp φ ξ =
      (1 / (1 - α)) * ∫ ξ, (zForm θ ξ) ^ (1 - α) * regOp φ ξ := by
    rw [← MeasureTheory.integral_const_mul]
    congr 1
    funext ξ
    simp only [F]
    ring
  rw [hibp, hfactor]
  ring

private lemma k_fold_ibp_cpow {n k : ℕ} {α : ℂ} {θ : ℝ}
    (hlo : -Real.pi / 2 < θ) (hhi : θ < 0)
    (hpoles : ∀ j : Fin k, (((j : ℕ) + 1 : ℂ) - α) ≠ 0)
    {φ : ℝ × (Fin n → ℝ) → ℂ} (hφ : IsTestOnNonzeroX k φ) :
    ∫ ξ, (zForm θ ξ) ^ (-α) * φ ξ =
      (Complex.exp (-(2 * Complex.I * (k : ℂ) * (θ : ℂ))) /
        ∏ j : Fin k, (((j : ℕ) + 1 : ℂ) - α)) *
      ∫ ξ, (zForm θ ξ) ^ ((k : ℂ) - α) * (regOp^[k] φ) ξ := by
  induction k generalizing α φ with
  | zero =>
    simp
  | succ k ih =>
    have h1 : 1 - α ≠ 0 := by
      simpa using hpoles ⟨0, Nat.zero_lt_succ k⟩
    have hφ1 : IsTestOnNonzeroX 1 φ :=
      ⟨hφ.1.of_le (by norm_cast; omega), hφ.2.1, hφ.2.2⟩
    have hstep := one_step_ibp_cpow hlo hhi h1 hφ1
    have hpoles' : ∀ j : Fin k, (((j : ℕ) + 1 : ℂ) - (α - 1)) ≠ 0 := by
      intro j
      have hj := hpoles ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
      have heq : (((j : ℕ) + 1 : ℂ) - (α - 1)) = ((((j.1 + 1 : ℕ) : ℂ) + 1) - α) := by
        push_cast
        ring
      rw [heq]
      exact hj
    have hrec := ih hpoles' (isTestOnNonzeroX_regOp hφ)
    have h1eq : (1 - α) = -(α - 1) := by ring
    rw [hstep]
    have hrec' : ∫ ξ, (zForm θ ξ) ^ (1 - α) * regOp φ ξ =
        (Complex.exp (-(2 * Complex.I * (k : ℂ) * (θ : ℂ))) /
          ∏ j : Fin k, (((j : ℕ) + 1 : ℂ) - (α - 1))) *
        ∫ ξ, (zForm θ ξ) ^ ((k : ℂ) - (α - 1)) * (regOp^[k] (regOp φ)) ξ := by
      rw [h1eq]
      exact hrec
    rw [hrec']
    have hiter : regOp^[k] (regOp φ) = regOp^[k + 1] φ := by
      rw [Function.iterate_succ_apply]
    have hexp : ((k : ℂ) - (α - 1)) = (((k + 1 : ℕ) : ℂ) - α) := by
      push_cast
      ring
    rw [hiter, hexp]
    have hprod : ∏ j : Fin (k + 1), (((j : ℕ) + 1 : ℂ) - α) =
        (1 - α) * ∏ j : Fin k, (((j : ℕ) + 1 : ℂ) - (α - 1)) := by
      rw [Fin.prod_univ_succ]
      congr 1
      · simp
      · apply Finset.prod_congr rfl
        intro j _
        simp only [Fin.val_succ]
        push_cast
        ring
    have hexp_mul : Complex.exp (-(2 * Complex.I * (θ : ℂ))) *
        Complex.exp (-(2 * Complex.I * (k : ℂ) * (θ : ℂ))) =
        Complex.exp (-(2 * Complex.I * ((k + 1 : ℕ) : ℂ) * (θ : ℂ))) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hprod, ← mul_assoc, div_mul_div_comm, hexp_mul]

private lemma exp_neg_two_I_k_pi_div_two (k : ℕ) :
    Complex.exp (-(2 * Complex.I * (k : ℂ) * ((-Real.pi / 2 : ℝ) : ℂ))) = (-1 : ℂ) ^ k := by
  have h1 : -(2 * Complex.I * (k : ℂ) * ((-Real.pi / 2 : ℝ) : ℂ)) =
      (k : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h1, Complex.exp_nat_mul, Complex.exp_pi_mul_I]

private lemma tendsto_logPrim_of_lorentzQ_ne_zero {n : ℕ} (ξ : ℝ × (Fin n → ℝ))
    (hq : lorentzQ ξ ≠ 0) :
    Tendsto (fun θ : ℝ => zForm θ ξ * Complex.log (zForm θ ξ) - zForm θ ξ)
      (nhdsWithin (-Real.pi / 2) (Set.Ioi (-Real.pi / 2)))
      (nhds (boundaryLogPrim (lorentzQ ξ))) := by
  have hlim : Tendsto (fun θ : ℝ => zForm θ ξ)
      (nhdsWithin (-Real.pi / 2) (Set.Ioi (-Real.pi / 2))) (nhds (lorentzQ ξ : ℂ)) :=
    (zForm_tendsto_lorentzQ ξ).mono_left nhdsWithin_le_nhds
  rcases lt_or_gt_of_ne hq with hneg | hpos
  · have hbp : boundaryLogPrim (lorentzQ ξ) =
        (lorentzQ ξ : ℂ) * (Complex.log ((-lorentzQ ξ : ℝ) : ℂ) - Complex.I * Real.pi) -
          (lorentzQ ξ : ℂ) := by
      unfold boundaryLogPrim
      rw [if_neg (not_lt_of_gt hneg), if_pos hneg]
    rw [hbp]
    have hxne : ξ.1 ≠ 0 := by
      intro hx0
      unfold lorentzQ at hneg
      rw [hx0] at hneg
      linarith [sum_sq_nonneg ξ.2]
    have hev : ∀ᶠ θ in nhdsWithin (-Real.pi / 2) (Set.Ioi (-Real.pi / 2)),
        zForm θ ξ * Complex.log (zForm θ ξ) - zForm θ ξ =
          zForm θ ξ * (Complex.log (-(zForm θ ξ)) - Complex.I * Real.pi) - zForm θ ξ := by
      have hIoo : Set.Ioo (-Real.pi / 2) 0 ∈ nhdsWithin (-Real.pi / 2) (Set.Ioi (-Real.pi / 2)) :=
        Ioo_mem_nhdsGT (by linarith [Real.pi_pos])
      filter_upwards [hIoo] with θ hθ
      have him : (zForm θ ξ).im < 0 := by
        rw [zForm_im]
        exact mul_neg_of_neg_of_pos (sin_two_theta_neg hθ.1 hθ.2) (sq_pos_of_ne_zero hxne)
      rw [log_eq_log_neg_sub_pi_I him]
    have hneg_lim : Tendsto (fun θ : ℝ => -(zForm θ ξ))
        (nhdsWithin (-Real.pi / 2) (Set.Ioi (-Real.pi / 2))) (nhds ((-lorentzQ ξ : ℝ) : ℂ)) := by
      simpa using hlim.neg
    have hslit : ((-lorentzQ ξ : ℝ) : ℂ) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      left
      simp [hneg]
    have hlog : Tendsto (fun θ : ℝ => Complex.log (-(zForm θ ξ)))
        (nhdsWithin (-Real.pi / 2) (Set.Ioi (-Real.pi / 2)))
        (nhds (Complex.log ((-lorentzQ ξ : ℝ) : ℂ))) :=
      (((hasDerivAt_id _).clog hslit).continuousAt).tendsto.comp hneg_lim
    exact ((hlim.mul (hlog.sub tendsto_const_nhds)).sub hlim).congr' (hev.mono fun _ h => h.symm)
  · have hbp : boundaryLogPrim (lorentzQ ξ) =
        (lorentzQ ξ : ℂ) * Complex.log (lorentzQ ξ : ℂ) - (lorentzQ ξ : ℂ) := by
      unfold boundaryLogPrim
      rw [if_pos hpos]
    rw [hbp]
    have hslit : (lorentzQ ξ : ℂ) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      left
      simp [hpos]
    have hlog : Tendsto (fun θ : ℝ => Complex.log (zForm θ ξ))
        (nhdsWithin (-Real.pi / 2) (Set.Ioi (-Real.pi / 2)))
        (nhds (Complex.log (lorentzQ ξ : ℂ))) :=
      (((hasDerivAt_id _).clog hslit).continuousAt).tendsto.comp hlim
    exact (hlim.mul hlog).sub hlim

private lemma norm_mul_log_sub_le (w : ℂ) {R : ℝ} (hR : 0 ≤ R) (hwR : ‖w‖ ≤ R) :
    ‖w * Complex.log w - w‖ ≤ 1 + R ^ 2 + (Real.pi + 1) * R := by
  by_cases hw : w = 0
  · subst hw
    simp only [zero_mul, sub_zero, norm_zero]
    positivity
  · have hrpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hlog_norm : ‖Complex.log w‖ ≤ |Real.log ‖w‖| + Real.pi := by
      have hdecomp : Complex.log w = ((Real.log ‖w‖ : ℝ) : ℂ) + ((w.arg : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext
        · simp [Complex.log_re]
        · simp [Complex.log_im]
      calc ‖Complex.log w‖ = ‖((Real.log ‖w‖ : ℝ) : ℂ) + ((w.arg : ℝ) : ℂ) * Complex.I‖ := by rw [hdecomp]
        _ ≤ ‖((Real.log ‖w‖ : ℝ) : ℂ)‖ + ‖((w.arg : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |Real.log ‖w‖| + |w.arg| := by
          simp only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
        _ ≤ |Real.log ‖w‖| + Real.pi := add_le_add_right (Complex.abs_arg_le_pi w) _
    have hrlog : ‖w‖ * |Real.log ‖w‖| ≤ 1 + R ^ 2 := by
      by_cases h1 : 1 ≤ ‖w‖
      · rw [abs_of_nonneg (Real.log_nonneg h1)]
        have hle : Real.log ‖w‖ ≤ ‖w‖ := le_trans (Real.log_le_sub_one_of_pos hrpos) (by linarith)
        have hsq : ‖w‖ * Real.log ‖w‖ ≤ R ^ 2 := by
          calc ‖w‖ * Real.log ‖w‖ ≤ ‖w‖ * ‖w‖ := mul_le_mul_of_nonneg_left hle (norm_nonneg w)
            _ ≤ R * R := mul_le_mul hwR hwR (norm_nonneg w) hR
            _ = R ^ 2 := (sq R).symm
        linarith
      · push Not at h1
        rw [abs_of_neg (Real.log_neg hrpos h1), ← Real.log_inv]
        have hle : Real.log ‖w‖⁻¹ ≤ ‖w‖⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hrpos)
        have hmul : ‖w‖ * Real.log ‖w‖⁻¹ ≤ 1 := by
          calc ‖w‖ * Real.log ‖w‖⁻¹ ≤ ‖w‖ * (‖w‖⁻¹ - 1) :=
                mul_le_mul_of_nonneg_left hle (norm_nonneg w)
            _ = 1 - ‖w‖ := by field_simp [ne_of_gt hrpos]
            _ ≤ 1 := by linarith
        nlinarith [sq_nonneg R]
    calc ‖w * Complex.log w - w‖
        ≤ ‖w * Complex.log w‖ + ‖w‖ := norm_sub_le _ _
      _ = ‖w‖ * ‖Complex.log w‖ + ‖w‖ := by rw [norm_mul]
      _ ≤ ‖w‖ * (|Real.log ‖w‖| + Real.pi) + ‖w‖ :=
        add_le_add_left (mul_le_mul_of_nonneg_left hlog_norm (norm_nonneg w)) _
      _ = ‖w‖ * |Real.log ‖w‖| + (Real.pi + 1) * ‖w‖ := by ring
      _ ≤ (1 + R ^ 2) + (Real.pi + 1) * R :=
        add_le_add hrlog (mul_le_mul_of_nonneg_left hwR (by linarith [Real.pi_pos]))

private lemma norm_mul_log_sub_tendsto_zero :
    Tendsto (fun w : ℂ => w * Complex.log w - w) (nhds 0) (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hest : ∀ᶠ w : ℂ in nhds 0,
      ‖w * Complex.log w - w‖ ≤ 2 * Real.sqrt ‖w‖ + (Real.pi + 1) * ‖w‖ := by
    have hball : Metric.ball (0 : ℂ) 1 ∈ nhds (0 : ℂ) := Metric.ball_mem_nhds 0 zero_lt_one
    filter_upwards [hball] with w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    by_cases hw0 : w = 0
    · subst hw0
      simp only [zero_mul, sub_zero, norm_zero, Real.sqrt_zero, mul_zero, add_zero, le_rfl]
    · have hrpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hlog_norm : ‖Complex.log w‖ ≤ |Real.log ‖w‖| + Real.pi := by
        have hdecomp : Complex.log w = ((Real.log ‖w‖ : ℝ) : ℂ) + ((w.arg : ℝ) : ℂ) * Complex.I := by
          apply Complex.ext
          · simp [Complex.log_re]
          · simp [Complex.log_im]
        calc ‖Complex.log w‖ = ‖((Real.log ‖w‖ : ℝ) : ℂ) + ((w.arg : ℝ) : ℂ) * Complex.I‖ := by rw [hdecomp]
          _ ≤ ‖((Real.log ‖w‖ : ℝ) : ℂ)‖ + ‖((w.arg : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = |Real.log ‖w‖| + |w.arg| := by
            simp only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
          _ ≤ |Real.log ‖w‖| + Real.pi := add_le_add_right (Complex.abs_arg_le_pi w) _
      have hrlog : ‖w‖ * |Real.log ‖w‖| ≤ 2 * Real.sqrt ‖w‖ := by
        rw [abs_of_neg (Real.log_neg hrpos hw)]
        have hsqrt_pos : 0 < Real.sqrt ‖w‖ := Real.sqrt_pos.mpr hrpos
        have hsq : (Real.sqrt ‖w‖) ^ 2 = ‖w‖ := Real.sq_sqrt (norm_nonneg w)
        have hlog_eq : -Real.log ‖w‖ = 2 * Real.log (Real.sqrt ‖w‖)⁻¹ := by
          rw [Real.log_inv, Real.log_sqrt (norm_nonneg w)]
          ring
        have hle : Real.log (Real.sqrt ‖w‖)⁻¹ ≤ (Real.sqrt ‖w‖)⁻¹ :=
          le_trans (Real.log_le_sub_one_of_pos (inv_pos.mpr hsqrt_pos)) (by linarith)
        calc ‖w‖ * (-Real.log ‖w‖) = ‖w‖ * (2 * Real.log (Real.sqrt ‖w‖)⁻¹) := by rw [hlog_eq]
          _ ≤ ‖w‖ * (2 * (Real.sqrt ‖w‖)⁻¹) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by norm_num)) (norm_nonneg w)
          _ = 2 * Real.sqrt ‖w‖ := by
            have hne_s : Real.sqrt ‖w‖ ≠ 0 := ne_of_gt hsqrt_pos
            calc ‖w‖ * (2 * (Real.sqrt ‖w‖)⁻¹) = (Real.sqrt ‖w‖ ^ 2) * (2 * (Real.sqrt ‖w‖)⁻¹) := by rw [hsq]
              _ = 2 * Real.sqrt ‖w‖ := by field_simp [hne_s]
      calc ‖w * Complex.log w - w‖
          ≤ ‖w * Complex.log w‖ + ‖w‖ := norm_sub_le _ _
        _ = ‖w‖ * ‖Complex.log w‖ + ‖w‖ := by rw [norm_mul]
        _ ≤ ‖w‖ * (|Real.log ‖w‖| + Real.pi) + ‖w‖ :=
          add_le_add_left (mul_le_mul_of_nonneg_left hlog_norm (norm_nonneg w)) _
        _ = ‖w‖ * |Real.log ‖w‖| + (Real.pi + 1) * ‖w‖ := by ring
        _ ≤ 2 * Real.sqrt ‖w‖ + (Real.pi + 1) * ‖w‖ := add_le_add_left hrlog _
  have hlim : Tendsto (fun w : ℂ => 2 * Real.sqrt ‖w‖ + (Real.pi + 1) * ‖w‖) (nhds 0) (nhds 0) := by
    have hcont : Continuous (fun w : ℂ => 2 * Real.sqrt ‖w‖ + (Real.pi + 1) * ‖w‖) := by fun_prop
    simpa using (hcont.continuousAt (x := (0 : ℂ))).tendsto
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hest hlim

private lemma tendsto_integral_logPrim {n : ℕ} {ψ : ℝ × (Fin n → ℝ) → ℂ}
    (hcont : Continuous ψ) (hsupp : HasCompactSupport ψ) :
    Tendsto (fun θ : ℝ => ∫ ξ, (zForm θ ξ * Complex.log (zForm θ ξ) - zForm θ ξ) * ψ ξ)
      (nhdsWithin (-Real.pi / 2) (Set.Ioi (-Real.pi / 2)))
      (nhds (∫ ξ, boundaryLogPrim (lorentzQ ξ) * ψ ξ)) := by
  let K : Set (ℝ × (Fin n → ℝ)) := tsupport ψ
  let rad : ℝ × (Fin n → ℝ) → ℝ := fun ξ => ξ.1 ^ 2 + ∑ j : Fin n, (ξ.2 j) ^ 2
  have hrad_cont : Continuous rad := by unfold rad; fun_prop
  obtain ⟨R, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ ξ ∈ K, rad ξ ≤ R := by
    by_cases hne : K.Nonempty
    · obtain ⟨ξ₀, _, hmax⟩ := hsupp.exists_isMaxOn hne hrad_cont.continuousOn
      exact ⟨max 0 (rad ξ₀), le_max_left _ _, fun ξ hξ => le_trans (hmax hξ) (le_max_right _ _)⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨0, le_rfl, fun ξ hξ => by rw [hne] at hξ; cases hξ⟩
  let C : ℝ := 1 + R ^ 2 + (Real.pi + 1) * R
  have hIoo : Set.Ioo (-Real.pi / 2) 0 ∈ nhdsWithin (-Real.pi / 2) (Set.Ioi (-Real.pi / 2)) :=
    Ioo_mem_nhdsGT (by linarith [Real.pi_pos])
  refine tendsto_integral_filter_of_dominated_convergence (fun ξ => C * ‖ψ ξ‖) ?_ ?_ ?_ ?_
  · filter_upwards [hIoo] with θ hθ
    have hcont_θ : Continuous (fun ξ : ℝ × (Fin n → ℝ) =>
        (zForm θ ξ * Complex.log (zForm θ ξ) - zForm θ ξ) * ψ ξ) := by
      have hz_cont : Continuous (fun ξ : ℝ × (Fin n → ℝ) => zForm θ ξ) := by
        unfold zForm
        fun_prop
      have hF_cont : Continuous (fun ξ : ℝ × (Fin n → ℝ) =>
          zForm θ ξ * Complex.log (zForm θ ξ) - zForm θ ξ) := by
        rw [continuous_iff_continuousAt]
        intro ξ
        by_cases hξ : ξ = 0
        · subst hξ
          have hz0 : zForm θ (0 : ℝ × (Fin n → ℝ)) = 0 := by simp [zForm]
          rw [ContinuousAt, hz0]
          simp only [zero_mul, sub_zero]
          exact norm_mul_log_sub_tendsto_zero.comp
            (by simpa [hz0] using (hz_cont.continuousAt (x := (0 : ℝ × (Fin n → ℝ)))).tendsto)
        · have hslit := zForm_mem_slitPlane hθ.1 hθ.2 hξ
          exact (hz_cont.continuousAt.mul
            ((((hasDerivAt_id (zForm θ ξ)).clog hslit).continuousAt).comp
              (f := fun p => zForm θ p) hz_cont.continuousAt)).sub hz_cont.continuousAt
      exact hF_cont.mul hcont
    exact hcont_θ.aestronglyMeasurable
  · filter_upwards [hIoo] with θ _
    filter_upwards with ξ
    by_cases hξ : ξ ∈ K
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        (norm_mul_log_sub_le (zForm θ ξ) hR.1 (le_trans (norm_zForm_le θ ξ) (hR.2 ξ hξ)))
        (norm_nonneg _)
    · have h0 : ψ ξ = 0 := image_eq_zero_of_notMem_tsupport hξ
      simp [h0]
  · exact (hcont.norm.integrable_of_hasCompactSupport hsupp.norm).const_mul C
  · filter_upwards with ξ
    by_cases hq : lorentzQ ξ = 0
    · have hbp : boundaryLogPrim (lorentzQ ξ) = 0 := by
        unfold boundaryLogPrim
        rw [hq]
        simp
      rw [hbp]
      have hz0 : Tendsto (fun θ : ℝ => zForm θ ξ)
          (nhdsWithin (-Real.pi / 2) (Set.Ioi (-Real.pi / 2))) (nhds 0) := by
        have hz : Tendsto (fun θ : ℝ => zForm θ ξ)
          (nhdsWithin (-Real.pi / 2) (Set.Ioi (-Real.pi / 2))) (nhds (lorentzQ ξ : ℂ)) :=
        (zForm_tendsto_lorentzQ ξ).mono_left nhdsWithin_le_nhds
        rw [hq] at hz
        simpa using hz
      exact (norm_mul_log_sub_tendsto_zero.comp hz0).mul_const (ψ ξ)
    · exact (tendsto_logPrim_of_lorentzQ_ne_zero ξ hq).mul_const (ψ ξ)

private lemma two_step_ibp_inv {n : ℕ} {θ : ℝ} (hlo : -Real.pi / 2 < θ) (hhi : θ < 0)
    {φ : ℝ × (Fin n → ℝ) → ℂ} (hφ : IsTestOnNonzeroX 2 φ) :
    ∫ ξ, (zForm θ ξ) ^ (-((1 : ℕ) : ℂ)) * φ ξ =
      Complex.exp (-(2 * Complex.I * (2 : ℂ) * (θ : ℂ))) *
        ∫ ξ, (zForm θ ξ * Complex.log (zForm θ ξ) - zForm θ ξ) * (regOp^[2] φ) ξ := by
  have hstep1 : ∫ ξ, (zForm θ ξ) ^ (-((1 : ℕ) : ℂ)) * φ ξ =
      Complex.exp (-(2 * Complex.I * (θ : ℂ))) * ∫ ξ, Complex.log (zForm θ ξ) * regOp φ ξ := by
    have hφ1 : IsTestOnNonzeroX 1 φ := ⟨hφ.1.of_le (by norm_num), hφ.2.1, hφ.2.2⟩
    have hFf : ∀ w ∈ Complex.slitPlane, HasDerivAt Complex.log (w ^ (-((1 : ℕ) : ℂ))) w := by
      intro w hw
      have h1 : HasDerivAt Complex.log w⁻¹ w := by simpa using (hasDerivAt_id w).clog hw
      have heq : w⁻¹ = w ^ (-((1 : ℕ) : ℂ)) := by
        simp [Complex.cpow_neg_one]
      rw [heq] at h1
      exact h1
    have hF_cont : ContinuousOn Complex.log Complex.slitPlane :=
      fun w hw => (((hasDerivAt_id _).clog hw).continuousAt).continuousWithinAt
    have hf_cont : ContinuousOn (fun w : ℂ => w ^ (-((1 : ℕ) : ℂ))) Complex.slitPlane :=
      fun w hw => (((hasDerivAt_id _).cpow_const hw).continuousAt).continuousWithinAt
    exact one_step_ibp_prod hlo hhi hφ1 hFf hF_cont hf_cont
  have hstep2 : ∫ ξ, Complex.log (zForm θ ξ) * regOp φ ξ =
      Complex.exp (-(2 * Complex.I * (θ : ℂ))) *
        ∫ ξ, (zForm θ ξ * Complex.log (zForm θ ξ) - zForm θ ξ) * regOp (regOp φ) ξ := by
    have hreg1 : IsTestOnNonzeroX 1 (regOp φ) := isTestOnNonzeroX_regOp hφ
    have hFf : ∀ w ∈ Complex.slitPlane,
        HasDerivAt (fun z : ℂ => z * Complex.log z - z) (Complex.log w) w := by
      intro w hw
      have hne : w ≠ 0 := Complex.slitPlane_ne_zero hw
      have hlog : HasDerivAt Complex.log w⁻¹ w := by simpa using (hasDerivAt_id w).clog hw
      have hmul := (hasDerivAt_id w).mul hlog
      have hsub := hmul.sub (hasDerivAt_id w)
      have hsimp : 1 * Complex.log w + w * w⁻¹ - 1 = Complex.log w := by
        rw [one_mul, mul_inv_cancel₀ hne, add_sub_cancel_right]
      have hsub' : HasDerivAt (fun z : ℂ => z * Complex.log z - z)
          (1 * Complex.log w + w * w⁻¹ - 1) w := hsub
      rw [hsimp] at hsub'
      exact hsub'
    have hF_cont : ContinuousOn (fun z : ℂ => z * Complex.log z - z) Complex.slitPlane :=
      fun w hw => ((continuousAt_id.mul (((hasDerivAt_id _).clog hw).continuousAt)).sub continuousAt_id).continuousWithinAt
    have hf_cont : ContinuousOn Complex.log Complex.slitPlane :=
      fun w hw => (((hasDerivAt_id _).clog hw).continuousAt).continuousWithinAt
    exact one_step_ibp_prod hlo hhi hreg1 hFf hF_cont hf_cont
  rw [hstep1, hstep2, ← mul_assoc, ← Complex.exp_add]
  have hexp : -(2 * Complex.I * (θ : ℂ)) + -(2 * Complex.I * (θ : ℂ)) =
      -(2 * Complex.I * (2 : ℂ) * (θ : ℂ)) := by ring
  rw [hexp]
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_458408.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact ⟨fun ξ hξ => open_cover_nonzero ξ hξ,
      fun θ hlo hhi ξ hξ => zForm_mem_slitPlane hlo hhi hξ,
      fun α ξ hq => zForm_cpow_tendsto_of_lorentzQ_ne_zero α ξ hq⟩
  · intro n α φ
    exact ⟨fun hre hcont hsupp => tendsto_integral_of_re_neg hre hcont hsupp,
      fun hposQ => tendsto_integral_of_posQ α hposQ⟩
  · intro n k α θ φ hlo hhi hpoles hφ
    exact k_fold_ibp_cpow hlo hhi hpoles hφ
  · intro n k α φ hre hpoles hφ
    have hreg : IsTestOnNonzeroX 0 (regOp^[k] φ) :=
      isTestOnNonzeroX_iterate k (by simpa using hφ)
    have hIoo : Set.Ioo (-Real.pi / 2) 0 ∈ nhdsWithin (-Real.pi / 2) (Set.Ioi (-Real.pi / 2)) :=
      Ioo_mem_nhdsGT (by linarith [Real.pi_pos])
    have hev : ∀ᶠ θ in nhdsWithin (-Real.pi / 2) (Set.Ioi (-Real.pi / 2)),
        ∫ ξ, (zForm θ ξ) ^ (-α) * φ ξ =
          (Complex.exp (-(2 * Complex.I * (k : ℂ) * (θ : ℂ))) /
            ∏ j : Fin k, (((j : ℕ) + 1 : ℂ) - α)) *
          ∫ ξ, (zForm θ ξ) ^ (-(α - (k : ℂ))) * (regOp^[k] φ) ξ := by
      filter_upwards [hIoo] with θ hθ
      have h := k_fold_ibp_cpow hθ.1 hθ.2 hpoles hφ
      have hexp : ((k : ℂ) - α) = -(α - (k : ℂ)) := by ring
      rw [hexp] at h
      exact h
    have hcoeff : Tendsto (fun θ : ℝ =>
        Complex.exp (-(2 * Complex.I * (k : ℂ) * (θ : ℂ))) /
          ∏ j : Fin k, (((j : ℕ) + 1 : ℂ) - α))
        (nhdsWithin (-Real.pi / 2) (Set.Ioi (-Real.pi / 2)))
        (nhds (((-1 : ℂ) ^ k) / ∏ j : Fin k, (((j : ℕ) + 1 : ℂ) - α))) := by
      have hcont_c : Continuous (fun θ : ℝ =>
          Complex.exp (-(2 * Complex.I * (k : ℂ) * (θ : ℂ))) /
            ∏ j : Fin k, (((j : ℕ) + 1 : ℂ) - α)) := by fun_prop
      have hval : Tendsto (fun θ : ℝ =>
          Complex.exp (-(2 * Complex.I * (k : ℂ) * (θ : ℂ))) /
            ∏ j : Fin k, (((j : ℕ) + 1 : ℂ) - α))
          (nhdsWithin (-Real.pi / 2) (Set.Ioi (-Real.pi / 2)))
          (nhds (Complex.exp (-(2 * Complex.I * (k : ℂ) * ((-Real.pi / 2 : ℝ) : ℂ))) /
            ∏ j : Fin k, (((j : ℕ) + 1 : ℂ) - α))) :=
        (hcont_c.continuousAt (x := -Real.pi / 2)).tendsto.mono_left nhdsWithin_le_nhds
      rw [exp_neg_two_I_k_pi_div_two k] at hval
      exact hval
    have hre' : (α - (k : ℂ)).re < 0 := by
      simp
      linarith
    have hint : Tendsto (fun θ : ℝ =>
        ∫ ξ, (zForm θ ξ) ^ (-(α - (k : ℂ))) * (regOp^[k] φ) ξ)
        (nhdsWithin (-Real.pi / 2) (Set.Ioi (-Real.pi / 2)))
        (nhds (∫ ξ, boundaryPow (α - (k : ℂ)) (lorentzQ ξ) * (regOp^[k] φ) ξ)) :=
      tendsto_integral_of_re_neg hre' hreg.1.continuous hreg.2.1
    exact (hcoeff.mul hint).congr' (hev.mono fun _ h => h.symm)
  · intro n m φ hφ
    have hpoles : ∀ j : Fin m, (((j : ℕ) + 1 : ℂ) - ((m + 1 : ℕ) : ℂ)) ≠ 0 := by
      intro j h0
      have hnat : (j : ℕ) + 1 = m + 1 := by
        have h1 : ((j : ℕ) : ℂ) + 1 = ((m + 1 : ℕ) : ℂ) := sub_eq_zero.mp h0
        have h2 : (((j : ℕ) + 1 : ℕ) : ℂ) = ((m + 1 : ℕ) : ℂ) := by
          simpa only [Nat.cast_add, Nat.cast_one] using h1
        exact Nat.cast_injective h2
      omega
    have hreg2 : IsTestOnNonzeroX 2 (regOp^[m] φ) :=
      isTestOnNonzeroX_iterate m (by simpa [Nat.add_comm] using hφ)
    have hreg0 : IsTestOnNonzeroX 0 (regOp^[m + 2] φ) :=
      isTestOnNonzeroX_iterate (m + 2) (by simpa using hφ)
    have hIoo : Set.Ioo (-Real.pi / 2) 0 ∈ nhdsWithin (-Real.pi / 2) (Set.Ioi (-Real.pi / 2)) :=
      Ioo_mem_nhdsGT (by linarith [Real.pi_pos])
    have hev : ∀ᶠ θ in nhdsWithin (-Real.pi / 2) (Set.Ioi (-Real.pi / 2)),
        ∫ ξ, (zForm θ ξ) ^ (-((m + 1 : ℕ) : ℂ)) * φ ξ =
          (Complex.exp (-(2 * Complex.I * ((m + 2 : ℕ) : ℂ) * (θ : ℂ))) /
            ∏ j : Fin m, (((j : ℕ) + 1 : ℂ) - ((m + 1 : ℕ) : ℂ))) *
          ∫ ξ, (zForm θ ξ * Complex.log (zForm θ ξ) - zForm θ ξ) * (regOp^[m + 2] φ) ξ := by
      filter_upwards [hIoo] with θ hθ
      have hφm : IsTestOnNonzeroX m φ :=
        ⟨hφ.1.of_le (by norm_cast; omega), hφ.2.1, hφ.2.2⟩
      have hm := k_fold_ibp_cpow hθ.1 hθ.2 hpoles hφm
      have hexp1 : ((m : ℂ) - ((m + 1 : ℕ) : ℂ)) = -((1 : ℕ) : ℂ) := by
        push_cast
        ring
      rw [hexp1] at hm
      have hinv := two_step_ibp_inv hθ.1 hθ.2 hreg2
      rw [hm, hinv, ← mul_assoc, div_mul_eq_mul_div, ← Complex.exp_add]
      have hiter : regOp^[2] (regOp^[m] φ) = regOp^[m + 2] φ := by
        rw [← Function.iterate_add_apply, Nat.add_comm]
      have hexp2 : -(2 * Complex.I * (m : ℂ) * (θ : ℂ)) + -(2 * Complex.I * (2 : ℂ) * (θ : ℂ)) =
          -(2 * Complex.I * ((m + 2 : ℕ) : ℂ) * (θ : ℂ)) := by
        push_cast
        ring
      rw [hiter, hexp2]
    have hcoeff : Tendsto (fun θ : ℝ =>
        Complex.exp (-(2 * Complex.I * ((m + 2 : ℕ) : ℂ) * (θ : ℂ))) /
          ∏ j : Fin m, (((j : ℕ) + 1 : ℂ) - ((m + 1 : ℕ) : ℂ)))
        (nhdsWithin (-Real.pi / 2) (Set.Ioi (-Real.pi / 2)))
        (nhds (((-1 : ℂ) ^ (m + 2)) /
          ∏ j : Fin m, (((j : ℕ) + 1 : ℂ) - ((m + 1 : ℕ) : ℂ)))) := by
      have hcont_c : Continuous (fun θ : ℝ =>
          Complex.exp (-(2 * Complex.I * ((m + 2 : ℕ) : ℂ) * (θ : ℂ))) /
            ∏ j : Fin m, (((j : ℕ) + 1 : ℂ) - ((m + 1 : ℕ) : ℂ))) := by fun_prop
      have hval : Tendsto (fun θ : ℝ =>
          Complex.exp (-(2 * Complex.I * ((m + 2 : ℕ) : ℂ) * (θ : ℂ))) /
            ∏ j : Fin m, (((j : ℕ) + 1 : ℂ) - ((m + 1 : ℕ) : ℂ)))
          (nhdsWithin (-Real.pi / 2) (Set.Ioi (-Real.pi / 2)))
          (nhds (Complex.exp (-(2 * Complex.I * ((m + 2 : ℕ) : ℂ) * ((-Real.pi / 2 : ℝ) : ℂ))) /
            ∏ j : Fin m, (((j : ℕ) + 1 : ℂ) - ((m + 1 : ℕ) : ℂ)))) :=
        (hcont_c.continuousAt (x := -Real.pi / 2)).tendsto.mono_left nhdsWithin_le_nhds
      rw [exp_neg_two_I_k_pi_div_two (m + 2)] at hval
      exact hval
    have hint := tendsto_integral_logPrim hreg0.1.continuous hreg0.2.1
    exact (hcoeff.mul hint).congr' (hev.mono fun _ h => h.symm)
