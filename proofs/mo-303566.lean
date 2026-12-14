import OMAStatements.S_mo_303566

/- Crux: For every natural number n ≥ 1, every continuously differentiable
compactly supported u : EuclideanSpace ℝ (Fin n) → ℝ, and every
x : EuclideanSpace ℝ (Fin n), one has
  σ_n * ‖u x‖ₑ ≤ ∫⁻ y, ofReal (‖y - x‖ ^ (-(↑(n - 1) : ℝ))) * ‖fderiv ℝ u y‖ₑ,
where σ_n = (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere univ. -/

noncomputable section

open Set MeasureTheory Metric
open scoped ENNReal

private abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

private abbrev sphereMeasure (n : ℕ) : Measure (sphere (0 : Space n) 1) :=
  (volume : Measure (Space n)).toSphere

private def surface (n : ℕ) : ℝ≥0∞ := sphereMeasure n univ

private def kernel {n : ℕ} (z : Space n) : ℝ≥0∞ :=
  ENNReal.ofReal (‖z‖ ^ (-(↑(n - 1) : ℝ)))

private theorem measurable_kernel {n : ℕ} : Measurable (kernel (n := n)) := by
  unfold kernel
  fun_prop

private theorem lintegral_polar {n : ℕ} (hn : 0 < n) {F : Space n → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ z, F z) = ∫⁻ ω, (∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal (t ^ (n - 1)) * F (t • (ω : Space n))) ∂sphereMeasure n := by
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  calc
    (∫⁻ z, F z) = ∫⁻ z : ({(0 : Space n)}ᶜ : Set (Space n)), F z.1 ∂(volume.comap Subtype.val) := by
      rw [lintegral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
    _ = ∫⁻ p, F ((p.2 : ℝ) • (p.1 : Space n))
        ∂(sphereMeasure n).prod (Measure.volumeIoiPow (n - 1)) := by
      have h := (volume : Measure (Space n)).measurePreserving_homeomorphUnitSphereProd
      have H : Measurable (fun p : sphere (0 : Space n) 1 × Ioi (0 : ℝ) ↦
          F ((p.2 : ℝ) • (p.1 : Space n))) := hF.comp (by fun_prop)
      refine Eq.trans ?_ (by simpa [sphereMeasure, Space, finrank_euclideanSpace_fin] using h.lintegral_comp H)
      apply lintegral_congr
      intro z
      have hz : z.1 ≠ 0 := z.2
      simp [smul_smul, norm_ne_zero_iff.mpr hz]
    _ = _ := by
      let G := fun p : sphere (0 : Space n) 1 × Ioi (0 : ℝ) ↦ F ((p.2 : ℝ) • (p.1 : Space n))
      have hG : Measurable G := hF.comp (by fun_prop)
      refine (lintegral_prod G hG.aemeasurable).trans ?_
      apply lintegral_congr
      intro ω
      have hω : Measurable (fun y : Ioi (0 : ℝ) ↦ G (ω, y)) := hG.comp measurable_prodMk_left
      rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hω]
      exact lintegral_subtype_comap measurableSet_Ioi
        (fun t : ℝ ↦ ENNReal.ofReal (t ^ (n - 1)) * F (t • (ω : Space n)))

private theorem ray_bound {n : ℕ} {u : Space n → ℝ} (hu : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) (x : Space n) (ω : sphere (0 : Space n) 1) :
    ‖u x‖ₑ ≤ ∫⁻ t in Ioi (0 : ℝ), ‖fderiv ℝ u (x + t • (ω : Space n))‖ₑ := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : Space n)
  let b := |R| + ‖x‖ + 1
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hw : ‖(ω : Space n)‖ = 1 := mem_sphere_zero_iff_norm.mp ω.2
  have hz : u (x + b • (ω : Space n)) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hs
    have hball := hR hs
    rw [mem_closedBall, dist_zero_right] at hball
    have ht : ‖b • (ω : Space n)‖ ≤ ‖x + b • (ω : Space n)‖ + ‖x‖ := by
      simpa [add_sub_cancel_left] using norm_sub_le (x + b • (ω : Space n)) x
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb, hw, mul_one] at ht
    dsimp [b] at ht
    linarith [le_abs_self R]
  let f := fun t : ℝ ↦ u (x + t • (ω : Space n))
  let B := fun t : ℝ ↦ ‖fderiv ℝ u (x + t • (ω : Space n))‖
  have hB : Continuous B := (hu.continuous_fderiv one_ne_zero).norm.comp (by fun_prop)
  have hf (t : ℝ) : HasDerivAt f (fderiv ℝ u (x + t • (ω : Space n)) (ω : Space n)) t := by
    apply ((hu.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t
    simpa only [id_eq, one_smul] using
      (((hasDerivAt_id t).smul_const (ω : Space n)).const_add x)
  have H := norm_sub_le_integral_of_norm_deriv_le_of_le (f := f)
    hb (hu.continuous.comp (by fun_prop)).continuousOn
    (fun t _ ↦ (hf t).differentiableAt.differentiableWithinAt)
    (Filter.Eventually.of_forall fun t _ ↦ by
      rw [(hf t).deriv]
      simpa [B, hw] using (fderiv ℝ u (x + t • (ω : Space n))).le_opNorm (ω : Space n))
    (hB.intervalIntegrable 0 b)
  have H' : ‖u x‖ ≤ ∫ t in Ioc 0 b, B t := by
    simpa [f, hz, intervalIntegral.integral_of_le hb] using H
  rw [← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal H').trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal (hB.intervalIntegrable 0 b).1
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)]
  simpa only [B, ofReal_norm] using
    (lintegral_mono_set (μ := volume) (f := fun t : ℝ ↦ ENNReal.ofReal (B t))
      (Ioc_subset_Ioi_self : Ioc (0 : ℝ) b ⊆ Ioi 0))

private theorem potential_bound {n : ℕ} (hn : 0 < n) {u : Space n → ℝ}
    (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) (x : Space n) :
    surface n * ‖u x‖ₑ ≤ ∫⁻ y, kernel (y - x) * ‖fderiv ℝ u y‖ₑ := by
  have hg : Continuous (fderiv ℝ u) := hu.continuous_fderiv one_ne_zero
  let F := fun z : Space n ↦ kernel z * ‖fderiv ℝ u (x + z)‖ₑ
  have hF : Measurable F := measurable_kernel.mul (hg.measurable.enorm.comp (by fun_prop))
  calc
    surface n * ‖u x‖ₑ = ∫⁻ _ : sphere (0 : Space n) 1, ‖u x‖ₑ ∂sphereMeasure n := by
      rw [lintegral_const, mul_comm, surface]
    _ ≤ ∫⁻ ω, (∫⁻ t in Ioi (0 : ℝ), ‖fderiv ℝ u (x + t • (ω : Space n))‖ₑ) ∂sphereMeasure n :=
      lintegral_mono (ray_bound hu hc x)
    _ = ∫⁻ z, F z := by
      rw [lintegral_polar hn hF]
      apply lintegral_congr
      intro ω
      have hw : ‖(ω : Space n)‖ = 1 := mem_sphere_zero_iff_norm.mp ω.2
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro t ht
      have ht' : 0 < t := ht
      have hk : ENNReal.ofReal (t ^ (n - 1)) * kernel (t • (ω : Space n)) = 1 := by
        rw [kernel, norm_smul, Real.norm_eq_abs, abs_of_pos ht', hw, mul_one,
          ← ENNReal.ofReal_mul (pow_nonneg ht'.le _), ← Real.rpow_natCast,
          ← Real.rpow_add ht']
        simp
      simp only [F, ← mul_assoc, hk, one_mul]
    _ = ∫⁻ y, kernel (y - x) * ‖fderiv ℝ u y‖ₑ := by
      simpa [F, add_sub_cancel_left] using
        lintegral_add_left_eq_self (μ := volume)
          (fun y : Space n ↦ kernel (y - x) * ‖fderiv ℝ u y‖ₑ) x

private theorem radpow_ball {n : ℕ} (hn : 0 < n) {s R : ℝ} (hR : 0 < R)
    (hs : 0 < (n : ℝ) + s) :
    (∫⁻ z in ball (0 : Space n) R, ENNReal.ofReal (‖z‖ ^ s)) =
      surface n * ENNReal.ofReal (R ^ ((n : ℝ) + s) / ((n : ℝ) + s)) := by
  have hcast : (↑(n - 1) : ℝ) = n - 1 := by simpa using (Nat.cast_sub (R := ℝ) hn)
  let F := fun z : Space n ↦ ENNReal.ofReal (‖z‖ ^ s)
  have hF : Measurable F := by dsimp [F]; fun_prop
  have hpow : -1 < (n : ℝ) + s - 1 := by linarith
  have hI : (∫⁻ t in Ioo (0 : ℝ) R, ENNReal.ofReal (t ^ ((n : ℝ) + s - 1))) =
      ENNReal.ofReal (R ^ ((n : ℝ) + s) / ((n : ℝ) + s)) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hi := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := R) hpow
    rw [← ofReal_integral_eq_lintegral_ofReal hi.1]
    · rw [← intervalIntegral.integral_of_le hR.le, integral_rpow (Or.inl hpow)]
      simp [sub_add_cancel, Real.zero_rpow hs.ne']
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact Real.rpow_nonneg ht.1.le _
  change (∫⁻ z in ball (0 : Space n) R, F z) = _
  rw [← lintegral_indicator measurableSet_ball, lintegral_polar hn (hF.indicator measurableSet_ball)]
  have hω (ω : sphere (0 : Space n) 1) :
      (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (n - 1)) *
        (ball (0 : Space n) R).indicator F (t • (ω : Space n))) =
      ENNReal.ofReal (R ^ ((n : ℝ) + s) / ((n : ℝ) + s)) := by
    rw [← hI, ← inter_eq_left.mpr (Ioo_subset_Ioi_self : Ioo (0 : ℝ) R ⊆ Ioi 0),
      ← setLIntegral_indicator measurableSet_Ioo]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht' : 0 < t := ht
    have hw : ‖(ω : Space n)‖ = 1 := mem_sphere_zero_iff_norm.mp ω.2
    have hnorm : ‖t • (ω : Space n)‖ = t := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht', hw, mul_one]
    change ENNReal.ofReal (t ^ (n - 1)) * (ball (0 : Space n) R).indicator F
      (t • (ω : Space n)) = (Ioo (0 : ℝ) R).indicator
        (fun v : ℝ ↦ ENNReal.ofReal (v ^ ((n : ℝ) + s - 1))) t
    by_cases h : t < R
    · have hball : t • (ω : Space n) ∈ ball (0 : Space n) R := by
        simpa [mem_ball, dist_zero_right, hnorm] using h
      rw [indicator_of_mem hball, indicator_of_mem (show t ∈ Ioo (0 : ℝ) R from ⟨ht', h⟩),
        show F (t • (ω : Space n)) = ENNReal.ofReal (‖t • (ω : Space n)‖ ^ s) by rfl,
        hnorm, ← ENNReal.ofReal_mul (pow_nonneg ht'.le _), ← Real.rpow_natCast,
        ← Real.rpow_add ht', hcast]
      congr 2
      ring
    · have hball : t • (ω : Space n) ∉ ball (0 : Space n) R := by
        simpa [mem_ball, dist_zero_right, hnorm] using h
      rw [indicator_of_notMem hball, indicator_of_notMem (fun htR : t ∈ Ioo (0 : ℝ) R ↦ h htR.2),
        mul_zero]
  simp_rw [hω, lintegral_const]
  exact mul_comm _ _

private theorem moment_bound {n : ℕ} (hn : 0 < n) {Ω : Set (Space n)}
    (hm₀ : volume Ω ≠ 0) (hmTop : volume Ω ≠ ⊤) (x : Space n) {r : ℝ} (hr : 0 ≤ r)
    (hd : 0 < (n : ℝ) - (↑(n - 1) : ℝ) * r) :
    (∫⁻ y in Ω, kernel (y - x) ^ r) ≤
      ENNReal.ofReal (((surface n).toReal / ((n : ℝ) - (↑(n - 1) : ℝ) * r) + 1) *
        (volume Ω).toReal ^ (((n : ℝ) - (↑(n - 1) : ℝ) * r) / n)) := by
  let m := (volume Ω).toReal
  let d := (n : ℝ) - (↑(n - 1) : ℝ) * r
  let R := m ^ (1 / (n : ℝ))
  let s : ℝ := -(↑(n - 1) : ℝ) * r
  have hm : 0 < m := ENNReal.toReal_pos hm₀ hmTop
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hR : 0 < R := Real.rpow_pos_of_pos hm _
  have hs : s ≤ 0 := by
    dsimp [s]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hr
  have hds : (n : ℝ) + s = d := by dsimp [s,d]; ring
  have hd' : 0 < d := hd
  let F := fun y : Space n ↦ ENNReal.ofReal (‖y - x‖ ^ s)
  let G := (ball x R).indicator F
  have he (y : Space n) : kernel (y - x) ^ r = F y := by
    rw [kernel, ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hr,
      ← Real.rpow_mul (norm_nonneg _)]
  have hb : ∀ y, F y ≤ G y + ENNReal.ofReal (R ^ s) := by
    intro y
    by_cases hy : y ∈ ball x R
    · exact le_add_right (by simp [G, hy])
    · dsimp only [G]
      rw [indicator_of_notMem hy, zero_add]
      have hy' : R ≤ ‖y - x‖ := le_of_not_gt (by simpa [mem_ball, dist_eq_norm] using hy)
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hR hy' hs)
  have hnear : (∫⁻ y, G y) = surface n * ENNReal.ofReal (R ^ d / d) := by
    have H : (∫⁻ y, G (x + y)) = ∫⁻ y, G y := lintegral_add_left_eq_self G x
    rw [← H, ← hds, ← radpow_ball hn hR (hds ▸ hd')]
    rw [← lintegral_indicator measurableSet_ball]
    apply lintegral_congr
    intro y
    have hmem : x + y ∈ ball x R ↔ y ∈ ball (0 : Space n) R := by
      simp [mem_ball, dist_eq_norm, add_sub_cancel_left]
    by_cases hy : y ∈ ball (0 : Space n) R
    · simp [G, F, hy, hmem.mpr hy, add_sub_cancel_left]
    · have hy' : x + y ∉ ball x R := fun h ↦ hy (hmem.mp h)
      simp [G, hy, hy']
  have hσ : surface n ≠ ⊤ := measure_ne_top (sphereMeasure n) univ
  have hRp (v : ℝ) : R ^ v = m ^ (v / (n : ℝ)) := by
    dsimp only [R]
    rw [← Real.rpow_mul hm.le]
    congr 1
    ring
  have hfar : R ^ s * m = m ^ (d / (n : ℝ)) := by
    calc
      R ^ s * m = m ^ (s / (n : ℝ)) * m ^ (1 : ℝ) := by rw [hRp, Real.rpow_one]
      _ = m ^ (d / (n : ℝ)) := by
        rw [← Real.rpow_add hm, ← hds]
        congr 1
        field_simp
        ring
  calc
    (∫⁻ y in Ω, kernel (y - x) ^ r) = ∫⁻ y in Ω, F y := by simp only [he]
    _ ≤ ∫⁻ y in Ω, G y + ENNReal.ofReal (R ^ s) := lintegral_mono hb
    _ ≤ (∫⁻ y, G y) + ENNReal.ofReal (R ^ s) * volume Ω := by
      rw [lintegral_add_right _ measurable_const, setLIntegral_const]
      exact add_le_add (lintegral_mono' Measure.restrict_le_self le_rfl) le_rfl
    _ = ENNReal.ofReal (((surface n).toReal / d + 1) * m ^ (d / (n : ℝ))) := by
      rw [hnear]
      conv_lhs => rw [← ENNReal.ofReal_toReal hσ, ← ENNReal.ofReal_toReal hmTop]
      rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _), ← ENNReal.ofReal_add]
      · change ENNReal.ofReal ((surface n).toReal * (R ^ d / d) + R ^ s * m) = _
        rw [hfar, hRp]
        congr 1
        ring
      · positivity
      · positivity

private theorem surface_pos {n : ℕ} (hn : 0 < n) : 0 < (surface n).toReal := by
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have ht : surface n ≠ ⊤ := measure_ne_top (sphereMeasure n) univ
  have hσ : surface n ≠ 0 := by
    exact fun h ↦ (Measure.toSphere_ne_zero (volume : Measure (Space n))) (Measure.measure_univ_eq_zero.mp h)
  exact ENNReal.toReal_pos hσ ht

private theorem holder_three {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f g h : α → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a + (b + c) = 1) :
    (∫⁻ x, f x ^ a * (g x ^ b * h x ^ c) ∂μ) ≤
      (∫⁻ x, f x ∂μ) ^ a * ((∫⁻ x, g x ∂μ) ^ b * (∫⁻ x, h x ∂μ) ^ c) := by
  have hm : ∀ i ∈ (Finset.univ : Finset (Fin 2)), AEMeasurable (![g, h] i) μ := by
    intro i _
    fin_cases i
    · exact hg.aemeasurable
    · exact hh.aemeasurable
  have hp : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ (![b,c] : Fin 2 → ℝ) i := by
    intro i _
    fin_cases i
    · exact hb
    · exact hc
  have hs' : a + ∑ i : Fin 2, (![b,c] : Fin 2 → ℝ) i = 1 := by
    simpa [Fin.sum_univ_two] using hs
  simpa [Fin.prod_univ_two] using
    ENNReal.lintegral_mul_prod_norm_pow_le Finset.univ hf.aemeasurable hm a hs' ha hp

private theorem kernel_operator_bound {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [SFinite μ] {K : α → α → ℝ≥0∞} (hK : Measurable (Function.uncurry K))
    {g U : α → ℝ≥0∞} (hg : Measurable g) (hU : ∀ x, U x ≤ ∫⁻ y, K x y * g y ∂μ)
    {p r Q : ℝ} (hQ : 0 < Q) (hpQ : p ≤ Q) (hrQ : r ≤ Q) (hp : 0 < p) (hr : 0 < r)
    (he : 1 / p + 1 / r = 1 + 1 / Q) {M : ℝ≥0∞}
    (hrow : ∀ x, ∫⁻ y, K x y ^ r ∂μ ≤ M)
    (hcol : ∀ y, ∫⁻ x, K x y ^ r ∂μ ≤ M) :
    (∫⁻ x, U x ^ Q ∂μ) ^ (1 / Q) ≤ M ^ (1 / r) * (∫⁻ y, g y ^ p ∂μ) ^ (1 / p) := by
  let a : ℝ := 1 / Q
  let b : ℝ := 1 / r - a
  let c : ℝ := 1 / p - a
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := sub_nonneg.mpr (one_div_le_one_div_of_le hr hrQ)
  have hc : 0 ≤ c := sub_nonneg.mpr (one_div_le_one_div_of_le hp hpQ)
  have hs : a + (b + c) = 1 := by dsimp [a,b,c]; linarith
  have hAQ : a * Q = 1 := by dsimp [a]; field_simp
  have hR : r * a + r * b = 1 := by dsimp [b]; field_simp; ring
  have hP : p * a + p * c = 1 := by dsimp [c]; field_simp; ring
  let G := ∫⁻ y, g y ^ p ∂μ
  let F := fun x ↦ ∫⁻ y, K x y ^ r * g y ^ p ∂μ
  let L := M ^ b * G ^ c
  have hpoint (x : α) : U x ≤ F x ^ a * L := by
    have hkx : Measurable (K x) := hK.comp measurable_prodMk_left
    refine (hU x).trans ?_
    calc
      (∫⁻ y, K x y * g y ∂μ) =
          ∫⁻ y, (K x y ^ r * g y ^ p) ^ a * ((K x y ^ r) ^ b * (g y ^ p) ^ c) ∂μ := by
        apply lintegral_congr
        intro y
        rw [ENNReal.mul_rpow_of_nonneg _ _ ha, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        rw [mul_mul_mul_comm, ← ENNReal.rpow_add_of_nonneg _ _ (mul_nonneg hr.le ha)
          (mul_nonneg hr.le hb), ← ENNReal.rpow_add_of_nonneg _ _ (mul_nonneg hp.le ha)
          (mul_nonneg hp.le hc), hR, hP, ENNReal.rpow_one, ENNReal.rpow_one]
      _ ≤ F x ^ a * ((∫⁻ y, K x y ^ r ∂μ) ^ b * G ^ c) :=
        holder_three μ ((hkx.pow_const r).mul (hg.pow_const p)) (hkx.pow_const r)
          (hg.pow_const p) ha hb hc hs
      _ ≤ F x ^ a * L := by
        dsimp [L]
        gcongr
        exact hrow x
  have hm : Measurable (fun z : α × α ↦ K z.1 z.2 ^ r * g z.2 ^ p) :=
    (hK.pow_const r).mul ((hg.comp measurable_snd).pow_const p)
  have hF : (∫⁻ x, F x ∂μ) ≤ M * G := by
    calc
      (∫⁻ x, F x ∂μ) = ∫⁻ y, ∫⁻ x, K x y ^ r * g y ^ p ∂μ ∂μ :=
        lintegral_lintegral_swap hm.aemeasurable
      _ ≤ ∫⁻ y, M * g y ^ p ∂μ := by
        refine lintegral_mono fun y ↦ ?_
        have hky : Measurable (fun x ↦ K x y ^ r) := (hK.comp measurable_prodMk_right).pow_const r
        rw [lintegral_mul_const _ hky]
        gcongr
        exact hcol y
      _ = M * G := lintegral_const_mul _ (hg.pow_const p)
  calc
    (∫⁻ x, U x ^ Q ∂μ) ^ a ≤ (∫⁻ x, F x * L ^ Q ∂μ) ^ a := by
      apply ENNReal.rpow_le_rpow _ ha
      refine lintegral_mono fun x ↦ (ENNReal.rpow_le_rpow (hpoint x) hQ.le).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ hQ.le, ← ENNReal.rpow_mul, hAQ, ENNReal.rpow_one]
    _ = (∫⁻ x, F x ∂μ) ^ a * L := by
      have hmF : Measurable F := hm.lintegral_prod_right'
      rw [lintegral_mul_const _ hmF,
        ENNReal.mul_rpow_of_nonneg _ _ ha, ← ENNReal.rpow_mul, mul_comm Q a, hAQ, ENNReal.rpow_one]
    _ ≤ (M * G) ^ a * L := by
      gcongr
    _ = M ^ (1 / r) * G ^ (1 / p) := by
      have hba : a + b = 1 / r := by dsimp [b]; ring
      have hca : a + c = 1 / p := by dsimp [c]; ring
      dsimp only [L]
      rw [ENNReal.mul_rpow_of_nonneg _ _ ha, mul_mul_mul_comm,
        ← ENNReal.rpow_add_of_nonneg _ _ ha hb, ← ENNReal.rpow_add_of_nonneg _ _ ha hc, hba, hca]

private theorem lower_exponent {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f : α → ℝ≥0∞} (hf : Measurable f) {q Q : ℝ} (hq : 0 < q) (hqQ : q ≤ Q) :
    (∫⁻ x, f x ^ q ∂μ) ^ (1 / q) ≤
      (μ univ) ^ (1 / q - 1 / Q) * (∫⁻ x, f x ^ Q ∂μ) ^ (1 / Q) := by
  have hQ : 0 < Q := hq.trans_le hqQ
  have h₁ : 0 ≤ q / Q := div_nonneg hq.le hQ.le
  have h₂ : 0 ≤ 1 - q / Q := sub_nonneg.mpr ((div_le_one hQ).2 hqQ)
  have h₃ : Q * (q / Q) = q := by field_simp
  have h₄ : q / Q * (1 / q) = 1 / Q := by field_simp
  have h₅ : (1 - q / Q) * (1 / q) = 1 / q - 1 / Q := by field_simp
  have H := ENNReal.lintegral_mul_norm_pow_le (μ := μ)
    (hf.pow_const Q).aemeasurable (g := fun _ ↦ 1) aemeasurable_const h₁ h₂
    (add_sub_cancel ..)
  simp only [← ENNReal.rpow_mul, h₃, ENNReal.one_rpow, mul_one, lintegral_const, one_mul] at H
  apply (ENNReal.rpow_le_rpow H (by positivity : 0 ≤ 1 / q)).trans_eq
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 1 / q),
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, h₄, h₅, mul_comm]

private theorem scalar_growth {A n q Q r a : ℝ} (hA : 1 ≤ A) (hn : 1 ≤ n)
    (hq : 1 < q) (hQ : Q = q + n) (ha : a = 1 - 1 / n) (hr : 1 ≤ r)
    (hre : 1 / r = a + 1 / Q) :
    (A * Q) ^ (1 / r) ≤ A * Real.exp 1 * (n + 1) * q ^ a := by
  have hq₀ : 0 < q := zero_lt_one.trans hq
  have hQ₁ : 1 ≤ Q := by linarith
  have hQ₀ : 0 < Q := zero_lt_one.trans_le hQ₁
  have ha₀ : 0 ≤ a := by rw [ha, sub_nonneg]; exact (div_le_one (by linarith)).2 hn
  have ha₁ : a ≤ 1 := by rw [ha]; exact sub_le_self _ (by positivity)
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hr₁ : 1 / r ≤ 1 := (div_le_one hr₀).2 hr
  have hroot : Q ^ (1 / Q) ≤ Real.exp 1 := by
    rw [Real.rpow_def_of_pos hQ₀, Real.exp_le_exp]
    have hlog := Real.log_le_sub_one_of_pos hQ₀
    simpa [div_eq_mul_inv] using ((div_le_iff₀ hQ₀).2 (show Real.log Q ≤ 1 * Q by linarith))
  have hqQ : Q ≤ (n + 1) * q := by
    have H := mul_nonneg (show 0 ≤ n by linarith) (show 0 ≤ q - 1 by linarith)
    nlinarith
  have hQpow : Q ^ a ≤ (n + 1) * q ^ a := by
    calc
      Q ^ a ≤ ((n + 1) * q) ^ a := Real.rpow_le_rpow hQ₀.le hqQ ha₀
      _ = (n + 1) ^ a * q ^ a := Real.mul_rpow (by positivity) hq₀.le
      _ ≤ (n + 1) * q ^ a := mul_le_mul_of_nonneg_right
        (Real.rpow_le_self_of_one_le (by linarith) ha₁) (Real.rpow_nonneg hq₀.le _)
  rw [Real.mul_rpow (zero_le_one.trans hA) hQ₀.le, hre, Real.rpow_add hQ₀, ← hre]
  calc
    A ^ (1 / r) * (Q ^ a * Q ^ (1 / Q)) ≤ A * (((n + 1) * q ^ a) * Real.exp 1) := by
      gcongr
      exact Real.rpow_le_self_of_one_le hA hr₁
    _ = _ := by ring

private theorem lintegral_enorm_rpow {α E : Type*} [MeasurableSpace α] [SeminormedAddGroup E]
    {μ : Measure α} {f : α → E} {p : ℝ} (hp : 0 ≤ p)
    (hf : Integrable (fun x ↦ ‖f x‖ ^ p) μ) :
    (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) = ENNReal.ofReal (∫ x, ‖f x‖ ^ p ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal hf
    (Filter.Eventually.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg (f x)) p)]
  apply lintegral_congr
  intro x
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp]

theorem OMA.solution : type_of% @OMA.S_mo_303566.main := by
  intro n hn
  have hn₀ : 0 < n := hn
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnR : (0 : ℝ) < n := zero_lt_one.trans_le hn₁
  let σ := (surface n).toReal
  let A := σ + 1
  let B := A * Real.exp 1 * ((n : ℝ) + 1)
  have hσ : 0 < σ := surface_pos hn₀
  have hA : 1 ≤ A := by dsimp [A]; linarith
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B / σ, div_pos hB hσ, ?_⟩
  intro Ω _ hΩb q hq u hu hc hsub
  have hq₀ : 0 < q := zero_lt_one.trans hq
  by_cases hzero : volume Ω = 0
  · rw [Measure.restrict_eq_zero.mpr hzero]
    simp [hzero, Real.zero_rpow (inv_ne_zero hq₀.ne')]
  have hΩtop : volume Ω ≠ ⊤ := hΩb.measure_lt_top.ne
  let m := (volume Ω).toReal
  have hm : 0 < m := ENNReal.toReal_pos hzero hΩtop
  let Q := q + (n : ℝ)
  let a := 1 - 1 / (n : ℝ)
  let r := 1 / (a + 1 / Q)
  have ha : 0 ≤ a := sub_nonneg.mpr ((div_le_one hnR).mpr hn₁)
  have hQn : (n : ℝ) < Q := by dsimp [Q]; linarith
  have hQq : q ≤ Q := by dsimp [Q]; linarith
  have hQ : 0 < Q := hnR.trans hQn
  have hQ₁ : 1 ≤ Q := hn₁.trans hQn.le
  have hv : 0 < a + 1 / Q := by positivity
  have hr₁ : 1 ≤ r := by
    apply (one_le_div hv).mpr
    have H := one_div_le_one_div_of_le hnR hQn.le
    dsimp [a]
    linarith
  have hr : 0 < r := zero_lt_one.trans_le hr₁
  have hrQ : r ≤ Q := by
    have hv' : 1 / Q ≤ a + 1 / Q := le_add_of_nonneg_left ha
    simpa [r, one_div] using one_div_le_one_div_of_le (one_div_pos.mpr hQ) hv'
  have hrinv : 1 / r = a + 1 / Q := by simp [r, one_div]
  have he : 1 / (n : ℝ) + 1 / r = 1 + 1 / Q := by rw [hrinv]; dsimp [a]; ring
  let d := (n : ℝ) - (↑(n - 1) : ℝ) * r
  have hdeq : d = (n : ℝ) * r / Q := by
    have hrE : r * (a + 1 / Q) = 1 := by rw [← hrinv]; field_simp
    have haE : (n : ℝ) * a = (n : ℝ) - 1 := by dsimp [a]; field_simp
    calc
      d = (n : ℝ) * (r * (a + 1 / Q)) - ((n : ℝ) - 1) * r := by
        dsimp only [d]
        rw [hrE, Nat.cast_sub hn, Nat.cast_one, mul_one]
      _ = (n : ℝ) * a * r + (n : ℝ) * r / Q - ((n : ℝ) - 1) * r := by ring
      _ = _ := by rw [haE]; ring
  have hd : 0 < d := by rw [hdeq]; positivity
  have hdm : d / (n : ℝ) = r / Q := by rw [hdeq]; field_simp
  have hdi : 1 / d ≤ Q := by
    apply (div_le_iff₀ hd).mpr
    have E : Q * d = (n : ℝ) * r := by rw [hdeq]; field_simp
    rw [E]
    exact one_le_mul_of_one_le_of_one_le hn₁ hr₁
  let D := A * Q
  have hD : 0 < D := by dsimp [D]; positivity
  have hDb : σ / d + 1 ≤ D := by
    dsimp only [D, A]
    rw [show σ / d = σ * (1 / d) by ring, add_mul, one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hdi hσ.le) hQ₁
  let M := ENNReal.ofReal D * (volume Ω) ^ (r / Q)
  have hrow (x : Space n) : (∫⁻ y in Ω, kernel (y - x) ^ r) ≤ M := by
    refine (moment_bound hn₀ hzero hΩtop x hr.le hd).trans ?_
    change ENNReal.ofReal ((σ / d + 1) * m ^ (d / (n : ℝ))) ≤ M
    dsimp only [M]
    rw [hdm, ← ENNReal.ofReal_toReal hΩtop, ENNReal.ofReal_rpow_of_nonneg hm.le
      (div_nonneg hr.le hQ.le), ← ENNReal.ofReal_mul hD.le]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hDb (Real.rpow_nonneg hm.le _))
  have hcol (y : Space n) : (∫⁻ x in Ω, kernel (y - x) ^ r) ≤ M := by
    simpa only [kernel, norm_sub_rev y] using hrow y
  have hM : M ^ (1 / r) = ENNReal.ofReal (D ^ (1 / r)) * (volume Ω) ^ (1 / Q) := by
    have hexp : r / Q * (1 / r) = 1 / Q := by field_simp
    dsimp only [M]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr.le),
      ← ENNReal.ofReal_rpow_of_nonneg hD.le (one_div_nonneg.mpr hr.le),
      ← ENNReal.rpow_mul, hexp]
  have hu₁ : ContDiff ℝ 1 u := hu.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  have hgu : Continuous (fderiv ℝ u) := hu₁.continuous_fderiv one_ne_zero
  let F := fun x : Space n ↦ ‖u x‖ₑ
  let G := fun x : Space n ↦ ‖fderiv ℝ u x‖ₑ
  let U := fun x ↦ surface n * F x
  let μ := (volume : Measure (Space n)).restrict Ω
  let K := fun x y : Space n ↦ kernel (y - x)
  have hF : Measurable F := hu.continuous.measurable.enorm
  have hG : Measurable G := hgu.measurable.enorm
  have hU : Measurable U := measurable_const.mul hF
  have hK : Measurable (Function.uncurry K) := measurable_kernel.comp (measurable_snd.sub measurable_fst)
  have hpoint (x : Space n) : U x ≤ ∫⁻ y, K x y * G y ∂μ := by
    have heq : (∫⁻ y, K x y * G y ∂μ) = ∫⁻ y, K x y * G y := by
      apply setLIntegral_eq_of_support_subset
      intro y hy
      by_contra hyo
      have hy₀ : fderiv ℝ u y = 0 := by
        by_contra hne
        exact hyo (hsub (support_fderiv_subset ℝ hne))
      apply hy
      change K x y * ‖fderiv ℝ u y‖ₑ = 0
      rw [hy₀, ← ofReal_norm, norm_zero, ENNReal.ofReal_zero, mul_zero]
    rw [heq]
    exact potential_bound hn₀ hu₁ hc x
  have hlarge := kernel_operator_bound μ hK hG hpoint hQ hQn.le hrQ hnR hr he hrow hcol
  have hsmall := lower_exponent μ hU hq₀ hQq
  have hμ : μ univ = volume Ω := by simp [μ]
  let J := (∫⁻ y, G y ^ (n : ℝ) ∂μ) ^ (1 / (n : ℝ))
  have hag : 0 ≤ 1 / q - 1 / Q := sub_nonneg.mpr (one_div_le_one_div_of_le hq₀ hQq)
  have hbound : (∫⁻ x, U x ^ q ∂μ) ^ (1 / q) ≤
      ENNReal.ofReal (D ^ (1 / r)) * (volume Ω) ^ (1 / q) * J := by
    rw [hM] at hlarge
    refine hsmall.trans (le_trans (mul_le_mul_of_nonneg_left hlarge zero_le) ?_)
    rw [hμ]
    change (volume Ω) ^ (1 / q - 1 / Q) * (ENNReal.ofReal (D ^ (1 / r)) *
      (volume Ω) ^ (1 / Q) * J) ≤ _
    have H : (volume Ω) ^ (1 / q - 1 / Q) * (volume Ω) ^ (1 / Q) =
        (volume Ω) ^ (1 / q) := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ hag (one_div_nonneg.mpr hQ.le), sub_add_cancel]
    rw [show (volume Ω) ^ (1 / q - 1 / Q) * (ENNReal.ofReal (D ^ (1 / r)) *
        (volume Ω) ^ (1 / Q) * J) = ENNReal.ofReal (D ^ (1 / r)) *
        ((volume Ω) ^ (1 / q - 1 / Q) * (volume Ω) ^ (1 / Q)) * J by ac_rfl, H]
  have hg_int : Integrable (fun x ↦ ‖fderiv ℝ u x‖ ^ (n : ℝ)) μ :=
    (hgu.norm.rpow_const (fun _ ↦ Or.inr hnR.le)).continuousOn.integrableOn_compact
      hΩb.isCompact_closure |>.mono_set subset_closure
  have hf_int : Integrable (fun x ↦ ‖u x‖ ^ q) μ :=
    (hu.continuous.norm.rpow_const (fun _ ↦ Or.inr hq₀.le)).continuousOn.integrableOn_compact
      hΩb.isCompact_closure |>.mono_set subset_closure
  have hGpow : (∫⁻ y, G y ^ (n : ℝ) ∂μ) = ENNReal.ofReal (∫ y, ‖fderiv ℝ u y‖ ^ (n : ℝ) ∂μ) :=
    lintegral_enorm_rpow hnR.le hg_int
  have hFpow : (∫⁻ x, F x ^ q ∂μ) = ENNReal.ofReal (∫ x, |u x| ^ q ∂μ) := by
    simpa only [Real.norm_eq_abs] using lintegral_enorm_rpow hq₀.le hf_int
  have hJtop : J ≠ ⊤ := by
    dsimp only [J]
    rw [hGpow]
    exact ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  have hUeq : (∫⁻ x, U x ^ q ∂μ) ^ (1 / q) =
      surface n * (∫⁻ x, F x ^ q ∂μ) ^ (1 / q) := by
    simp_rw [U, ENNReal.mul_rpow_of_nonneg _ _ hq₀.le]
    have H : q * (1 / q) = 1 := by field_simp
    rw [lintegral_const_mul _ (hF.pow_const q),
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq₀.le),
      ← ENNReal.rpow_mul, H, ENNReal.rpow_one]
  have htop : ENNReal.ofReal (D ^ (1 / r)) * (volume Ω) ^ (1 / q) * J ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) hΩtop)) hJtop
  rw [hUeq] at hbound
  have H := ENNReal.toReal_mono htop hbound
  simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, hFpow, J, hGpow] at H
  have hfn : 0 ≤ ∫ x, |u x| ^ q ∂μ :=
    integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hgn : 0 ≤ ∫ x, ‖fderiv ℝ u x‖ ^ (n : ℝ) ∂μ :=
    integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [ENNReal.toReal_ofReal hfn, ENNReal.toReal_ofReal hgn,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hD.le _)] at H
  have hDq : D ^ (1 / r) ≤ B * q ^ a := by
    simpa only [D, B, mul_assoc] using scalar_growth hA hn₁ hq (rfl : Q = q + n)
      (rfl : a = 1 - 1 / (n : ℝ)) hr₁ hrinv
  apply (mul_le_mul_iff_right₀ hσ).mp
  calc
    σ * (∫ x in Ω, |u x| ^ q) ^ (1 / q) ≤
        D ^ (1 / r) * m ^ (1 / q) *
          (∫ x in Ω, ‖fderiv ℝ u x‖ ^ (n : ℝ)) ^ (1 / (n : ℝ)) := by
      simpa only [σ, m, μ] using H
    _ ≤ (B * q ^ a) * m ^ (1 / q) *
          (∫ x in Ω, ‖fderiv ℝ u x‖ ^ (n : ℝ)) ^ (1 / (n : ℝ)) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDq (by positivity))
        (Real.rpow_nonneg hgn _)
    _ = σ * (B / σ * m ^ (1 / q) * q ^ a *
          (∫ x in Ω, ‖fderiv ℝ u x‖ ^ (n : ℝ)) ^ (1 / (n : ℝ))) := by
      field_simp

end
