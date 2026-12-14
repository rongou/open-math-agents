import OMAStatements.S_mo_459757

/- Crux (regularization transfers the weak derivative to the convolution).
For every n : ℕ, every f g : Space n → ℂ, and every i : Fin n,
if LocallyIntegrable f volume and IsWeakPartial f g i, then for every
φ : 𝓢(Space n, ℂ) with HasCompactSupport φ and every x : Space n,
the Fréchet derivative at x of a ↦ ∫ y, f y * φ (a - y), applied to
Pi.single i 1, equals ∫ y, g y * φ (x - y).
-/

open MeasureTheory Set Filter
open scoped SchwartzMap Convolution NNReal
open OMA.S_mo_459757

private lemma regularize_derivative {n : ℕ} {f g : Space n → ℂ} {i : Fin n}
    (hf : LocallyIntegrable f volume) (hweak : IsWeakPartial f g i)
    (φ : 𝓢(Space n, ℂ)) (hφ : HasCompactSupport φ) (x : Space n) :
    fderiv ℝ (fun a => ∫ y, f y * φ (a - y)) x (Pi.single i 1) =
      ∫ y, g y * φ (x - y) := by
  let L := ContinuousLinearMap.mul ℝ ℂ
  have hD := hφ.hasFDerivAt_convolution_right L hf
    (φ.smooth 1) x
  have hD' : fderiv ℝ (fun a => ∫ y, f y * φ (a - y)) x =
      ∫ y, L.precompR (Space n) (f y) (fderiv ℝ φ (x - y)) := hD.fderiv
  let v : Space n := Pi.single i 1
  have hI : Integrable (fun y => L.precompR (Space n) (f y) (fderiv ℝ φ (x - y))) :=
    (hφ.fderiv ℝ).convolutionExists_right (L.precompR (Space n)) hf
      ((φ.smooth 1).continuous_fderiv (by simp)) x
  let e : Space n ≃ₜ Space n := (Homeomorph.neg (Space n)).trans (Homeomorph.addRight x)
  have he (y : Space n) : e y = x - y := by
    change -y + x = x - y
    abel
  have htest : HasCompactSupport (fun y => φ (x - y)) := by
    simpa only [Function.comp_def, he] using hφ.comp_homeomorph e
  let ψ := htest.toSchwartzMap ((φ.smooth ⊤).comp (show ContDiff ℝ (↑(⊤ : ℕ∞)) (fun y => x - y) by fun_prop))
  have hψ (y : Space n) : fderiv ℝ ψ y v = -(fderiv ℝ φ (x - y) v) := by
    change fderiv ℝ (fun z => φ (x - z)) y v = _
    have hy := (hasFDerivAt_const (𝕜 := ℝ) x y).sub (hasFDerivAt_id y)
    have hd := (φ.differentiable (x - y)).hasFDerivAt.comp y hy
    change HasFDerivAt (fun z => φ (x - z)) _ y at hd
    rw [hd.fderiv]
    simp
  have hw := hweak ψ htest
  change (∫ y, f y * fderiv ℝ ψ y v) = - (∫ y, g y * φ (x - y)) at hw
  simp only [hψ, mul_neg, integral_neg, neg_inj] at hw
  rw [hD']
  change (∫ y, L.precompR (Space n) (f y) (fderiv ℝ φ (x - y))) v = _
  let ev : ((Space n) →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ v
  change ev (∫ y, L.precompR (Space n) (f y) (fderiv ℝ φ (x - y))) = _
  rw [← ev.integral_comp_comm hI]
  exact hw

private lemma cube_eq_ball {n : ℕ} (a : Space n) {r : ℝ} (hr : 0 < r) :
    cube a r = Metric.ball a r := by
  ext x
  change (∀ i, |x i - a i| < r) ↔ dist x a < r
  rw [dist_pi_lt_iff hr]
  simp only [Real.dist_eq]

private lemma ball_volume_real {n : ℕ} (a : Space n) {r : ℝ} (hr : 0 < r) :
    volume.real (Metric.ball a r) = (2 * r) ^ n := by
  rw [measureReal_def, Real.volume_pi_ball a hr, Fintype.card_fin,
    ENNReal.toReal_ofReal (by positivity)]

private lemma locallyIntegrable_ball {n : ℕ} {g : Space n → ℂ}
    (hg : LocallyIntegrable g volume) (a : Space n) (r : ℝ) :
    IntegrableOn g (Metric.ball a r) :=
  (hg.integrableOn_isCompact (isCompact_closedBall a r)).mono_set Metric.ball_subset_closedBall

-- Comparing the two means over the unit ball suffices for a polynomial mass bound.
private lemma bmo_ball_growth {n : ℕ} {g : Space n → ℂ} (hg : BMO g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R →
      (∫ x in Metric.ball (0 : Space n) R, ‖g x‖) ≤ C * R ^ (n + n) := by
  obtain ⟨hloc, B, hB⟩ := hg
  let m (R : ℝ) := ⨍ x in Metric.ball (0 : Space n) R, g x
  let b (R : ℝ) := Metric.ball (0 : Space n) R
  let D : ℝ := max B 0
  have hD : 0 ≤ D := le_max_right _ _
  have hfinite (R : ℝ) : volume (b R) ≠ ⊤ := measure_ball_lt_top.ne
  have hmean (R : ℝ) : (∫ x in b R, g x) = volume.real (b R) • m R :=
    (measure_smul_setAverage g (hfinite R)).symm
  have hosc (R : ℝ) (hR : 0 < R) :
      (∫ x in b R, ‖g x - m R‖) ≤ volume.real (b R) * D := by
    have H := hB 0 R hR
    simp only [cube_eq_ball _ hR] at H
    rw [← measure_smul_setAverage _ (hfinite R), smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (H.trans (le_max_left _ _)) (by positivity)
  have hint (R : ℝ) (c : ℂ) : IntegrableOn (fun x => g x - c) (b R) :=
    (locallyIntegrable_ball hloc 0 R).sub (integrableOn_const (hfinite R))
  refine ⟨2 ^ n * (2 * D + ‖m 1‖), by positivity, ?_⟩
  intro R hR
  have hR' : 0 < R := zero_lt_one.trans_le hR
  have hv1 : volume.real (b 1) = 2 ^ n := by
    simpa [b] using ball_volume_real (0 : Space n) zero_lt_one
  have hvR : volume.real (b R) = 2 ^ n * R ^ n := by
    rw [show b R = Metric.ball (0 : Space n) R by rfl, ball_volume_real _ hR', mul_pow]
  have hms : ‖m 1 - m R‖ ≤ R ^ n * D := by
    have he : (∫ x in b 1, (g x - m R)) = volume.real (b 1) • (m 1 - m R) := by
      rw [integral_sub (locallyIntegrable_ball hloc 0 1) (integrableOn_const (hfinite 1)),
        hmean, setIntegral_const, smul_sub]
    have H := calc
      (2 : ℝ) ^ n * ‖m 1 - m R‖ = ‖∫ x in b 1, (g x - m R)‖ := by
        rw [he, norm_smul, hv1, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      _ ≤ ∫ x in b 1, ‖g x - m R‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in b R, ‖g x - m R‖ :=
        setIntegral_mono_set (hint R (m R)).norm (ae_of_all _ fun _ => norm_nonneg _)
          (Filter.Eventually.of_forall (Metric.ball_subset_ball hR))
      _ ≤ volume.real (b R) * D := hosc R hR'
      _ = 2 ^ n * (R ^ n * D) := by rw [hvR, mul_assoc]
    exact le_of_mul_le_mul_left H (by positivity)
  have hm : ‖m R‖ ≤ ‖m 1‖ + R ^ n * D := by
    calc
      ‖m R‖ = ‖m 1 - (m 1 - m R)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖m 1‖ + ‖m 1 - m R‖ := norm_sub_le _ _
      _ ≤ _ := by gcongr
  have hpow : 1 ≤ R ^ n := one_le_pow₀ hR
  have habs : (∫ x in b R, ‖g x‖) ≤ volume.real (b R) * (D + ‖m R‖) := by
    calc
      (∫ x in b R, ‖g x‖) ≤ ∫ x in b R, (‖g x - m R‖ + ‖m R‖) := by
        apply setIntegral_mono_on (locallyIntegrable_ball hloc 0 R).norm
          ((hint R (m R)).norm.add (integrableOn_const (hfinite R))) Metric.isOpen_ball.measurableSet
        intro x _
        change ‖g x‖ ≤ ‖g x - m R‖ + ‖m R‖
        simpa only [sub_add_cancel] using norm_add_le (g x - m R) (m R)
      _ = (∫ x in b R, ‖g x - m R‖) + volume.real (b R) * ‖m R‖ := by
        rw [integral_add (hint R (m R)).norm (integrableOn_const (hfinite R)),
          setIntegral_const, smul_eq_mul]
      _ ≤ _ := by rw [mul_add]; exact add_le_add (hosc R hR') le_rfl
  refine habs.trans ?_
  have hAux : D + ‖m R‖ ≤ (2 * D + ‖m 1‖) * R ^ n := by
    have h₁ : D ≤ D * R ^ n := le_mul_of_one_le_right hD hpow
    have h₂ : ‖m 1‖ ≤ ‖m 1‖ * R ^ n := le_mul_of_one_le_right (norm_nonneg _) hpow
    nlinarith only [hm, h₁, h₂]
  calc
    volume.real (b R) * (D + ‖m R‖) ≤ volume.real (b R) * ((2 * D + ‖m 1‖) * R ^ n) :=
      mul_le_mul_of_nonneg_left hAux (by positivity)
    _ = _ := by rw [hvR, pow_add]; ring

private noncomputable def weight {n : ℕ} (k : ℕ) (x : Space n) : ℝ :=
  ((1 + ‖x‖) ^ k)⁻¹

private lemma weight_pos {n : ℕ} (k : ℕ) (x : Space n) : 0 < weight k x := by
  unfold weight
  positivity

private lemma weight_continuous {n : ℕ} (k : ℕ) : Continuous (weight k : Space n → ℝ) := by
  unfold weight
  have hc : Continuous (fun x : Space n => 1 + ‖x‖) := by fun_prop
  exact (hc.pow k).inv₀ (fun x => (pow_pos (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg x)) _).ne')

-- One additional power of decay makes the dyadic shell bounds summable.
private lemma weighted_of_ball_growth {n p : ℕ} {g : Space n → ℂ}
    (hg : LocallyIntegrable g volume) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ R : ℝ, 1 ≤ R →
      (∫ x in Metric.ball (0 : Space n) R, ‖g x‖) ≤ C * R ^ p) :
    Integrable (fun x => ‖g x‖ * weight (p + 1) x) := by
  let s (j : ℕ) : Set (Space n) :=
    {x | (2 : ℝ) ^ j ≤ 1 + ‖x‖ ∧ 1 + ‖x‖ < 2 ^ (j + 1)}
  have hs (j : ℕ) : MeasurableSet (s j) :=
    (measurableSet_le measurable_const (measurable_const.add measurable_norm)).inter
      (measurableSet_lt (measurable_const.add measurable_norm) measurable_const)
  have hsR (j : ℕ) : s j ⊆ Metric.ball (0 : Space n) (2 ^ (j+1)) := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right]
    exact (lt_add_of_pos_left _ zero_lt_one).trans hx.2
  have hcover : (⋃ j, s j) = univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near (le_add_of_nonneg_right (norm_nonneg x))
      (show (1 : ℝ) < 2 by norm_num)
    exact mem_iUnion.mpr ⟨j, hj, hj'⟩
  let w : Space n → ℝ := weight (p + 1)
  have hdom (j : ℕ) {x : Space n} (hx : x ∈ s j) :
      w x ≤ (((2 : ℝ) ^ j) ^ (p+1))⁻¹ := by
    unfold w weight
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hx.1 _)
  have hi (j : ℕ) : IntegrableOn (fun x => ‖g x‖ * w x) (s j) := by
    have hgin := ((locallyIntegrable_ball hg 0 (2 ^ (j+1))).mono_set (hsR j)).norm
    apply (hgin.mul_const (((2 : ℝ) ^ j) ^ (p+1))⁻¹).mono'
      (hgin.aestronglyMeasurable.mul (weight_continuous _).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem (hs j)] with x hx
    change ‖‖g x‖ * w x‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (weight_pos _ _).le)]
    exact mul_le_mul_of_nonneg_left (hdom j hx) (norm_nonneg _)
  suffices IntegrableOn (fun x => ‖g x‖ * w x) univ by simpa [IntegrableOn] using this
  rw [← hcover]
  apply integrableOn_iUnion_of_summable_integral_norm hi
  refine .of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
    (fun j => ?_) (summable_geometric_two.mul_left (C * (2 : ℝ) ^ p))
  have hgin : IntegrableOn (fun x => ‖g x‖) (Metric.ball (0 : Space n) (2 ^ (j+1))) :=
    (locallyIntegrable_ball hg 0 (2 ^ (j+1))).norm
  change (∫ x in s j, ‖‖g x‖ * w x‖) ≤ _
  simp_rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg (g _)) (show 0 ≤ w _ from (weight_pos _ _).le))]
  have hden : 0 ≤ (((2 : ℝ) ^ j) ^ (p+1))⁻¹ := by positivity
  calc
    (∫ x in s j, ‖g x‖ * w x) ≤ ∫ x in s j, ‖g x‖ * (((2 : ℝ) ^ j) ^ (p+1))⁻¹ :=
      setIntegral_mono_on (hi j) ((hgin.mono_set (hsR j)).mul_const _) (hs j)
        (fun x hx => mul_le_mul_of_nonneg_left (hdom j hx) (norm_nonneg _))
    _ ≤ (∫ x in Metric.ball (0 : Space n) (2 ^ (j+1)), ‖g x‖) *
        (((2 : ℝ) ^ j) ^ (p+1))⁻¹ := by
      rw [integral_mul_const]
      apply mul_le_mul_of_nonneg_right _ hden
      exact setIntegral_mono_set hgin (ae_of_all _ fun _ => norm_nonneg _)
        (Eventually.of_forall (hsR j))
    _ ≤ (C * ((2 : ℝ) ^ (j+1)) ^ p) * (((2 : ℝ) ^ j) ^ (p+1))⁻¹ :=
      mul_le_mul_of_nonneg_right (h _ (one_le_pow₀ (by norm_num))) hden
    _ = C * (2 : ℝ) ^ p * ((1 : ℝ) / 2) ^ j := by
      rw [pow_succ (2 : ℝ) j, mul_pow, pow_succ ((2 : ℝ) ^ j), div_pow, one_pow]
      field_simp

private noncomputable def regularize {n : ℕ} (f φ : Space n → ℂ) (a : Space n) : ℂ :=
  ∫ y, f y * φ (a - y)

private lemma regularize_integrable {n : ℕ} {f φ : Space n → ℂ}
    (hf : LocallyIntegrable f volume) (hc : Continuous φ) (hφ : HasCompactSupport φ)
    (a : Space n) : Integrable (fun y => f y * φ (a - y)) :=
  hφ.convolutionExists_right (ContinuousLinearMap.mul ℝ ℂ) hf hc a

private lemma regularize_differentiable {n : ℕ} {f : Space n → ℂ}
    (hf : LocallyIntegrable f volume) (φ : 𝓢(Space n, ℂ)) (hφ : HasCompactSupport φ) :
    Differentiable ℝ (regularize f φ) :=
  fun x => (hφ.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℂ) hf
    (φ.smooth 1) x).differentiableAt

private lemma coordinate_opNorm {n : ℕ} (L : Space n →L[ℝ] ℂ) :
    ‖L‖ ≤ ∑ i : Fin n, ‖L (Pi.single i 1)‖ := by
  apply L.opNorm_le_bound (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  intro x
  have hx : ∑ i : Fin n, x i • (Pi.single i 1 : Space n) = x := by
    have h (i : Fin n) : x i • (Pi.single i 1 : Space n) = Pi.single i (x i) := by
      ext j
      by_cases h : j = i
      · subst j
        simp
      · simp [Pi.single_eq_of_ne h]
    simp_rw [h]
    ext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      exact Pi.single_eq_of_ne hij.symm _
    · simp
  calc
    ‖L x‖ = ‖∑ i : Fin n, x i • L (Pi.single i 1)‖ := by
      conv_lhs => rw [← hx]
      simp
    _ ≤ ∑ i : Fin n, ‖x i‖ * ‖L (Pi.single i 1)‖ := by
      simpa only [norm_smul] using norm_sum_le Finset.univ (fun i => x i • L (Pi.single i 1))
    _ ≤ ∑ i : Fin n, ‖x‖ * ‖L (Pi.single i 1)‖ :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (norm_le_pi_norm x i) (norm_nonneg _))
    _ = _ := by rw [← Finset.mul_sum, mul_comm]

private lemma weight_le_shift {n : ℕ} (k : ℕ) (a y : Space n) :
    weight k (a-y) ≤ (1+‖a‖)^k * weight k y := by
  have hnorm : ‖y‖ ≤ ‖a‖ + ‖a-y‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le a (a-y)
  have h : 1+‖y‖ ≤ (1+‖a‖)*(1+‖a-y‖) := by
    nlinarith only [hnorm, mul_nonneg (norm_nonneg a) (norm_nonneg (a-y))]
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1+‖y‖) h k
  rw [mul_pow] at hp
  unfold weight
  rw [← one_div, ← div_eq_mul_inv]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).2 (by simpa using hp)

private lemma weight_antitone {n : ℕ} {k N : ℕ} (h : k ≤ N) (x : Space n) :
    weight N x ≤ weight k x :=
  inv_anti₀ (by positivity) (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg x)) h)

private noncomputable def testSeminorm (n k : ℕ) : Seminorm ℂ 𝓢(Space n, ℂ) :=
  (Finset.Iic (k, 0)).sup (fun m => SchwartzMap.seminorm ℂ m.1 m.2)

private lemma testSeminorm_continuous (n k : ℕ) : Continuous (testSeminorm n k) :=
  Seminorm.continuous_finsetSup (fun i _ =>
    (schwartz_withSeminorms ℂ (Space n) ℂ).continuous_seminorm i)

private noncomputable def decayBound {n : ℕ} (k : ℕ) (φ : 𝓢(Space n, ℂ)) : ℝ :=
  2 ^ k * testSeminorm n k φ

private lemma decayBound_nonneg {n : ℕ} (k : ℕ) (φ : 𝓢(Space n, ℂ)) :
    0 ≤ decayBound k φ :=
  mul_nonneg (by positivity) (apply_nonneg _ _)

private lemma norm_le_decayBound {n : ℕ} (k : ℕ) (φ : 𝓢(Space n, ℂ)) (x : Space n) :
    ‖φ x‖ ≤ decayBound k φ * weight k x := by
  unfold weight
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  simpa only [decayBound, testSeminorm, norm_iteratedFDeriv_zero] using
    SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k, 0)) (k := k) (n := 0)
      le_rfl le_rfl φ x

private lemma norm_regularize_le {n k : ℕ} {f φ : Space n → ℂ} {A : ℝ}
    (hf : Integrable (fun y => ‖f y‖ * weight k y)) (hA : 0 ≤ A)
    (hφ : ∀ z, ‖φ z‖ ≤ A * weight k z) (a : Space n) :
    ‖regularize f φ a‖ ≤ ((1+‖a‖)^k * A) * ∫ y, ‖f y‖ * weight k y := by
  unfold regularize
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_const_mul]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (hf.const_mul _)
  filter_upwards with y
  calc
    ‖f y * φ (a-y)‖ = ‖f y‖ * ‖φ (a-y)‖ := norm_mul _ _
    _ ≤ ‖f y‖ * (A * weight k (a-y)) := mul_le_mul_of_nonneg_left (hφ _) (norm_nonneg _)
    _ ≤ ‖f y‖ * (A * ((1+‖a‖)^k * weight k y)) := by
      gcongr
      exact weight_le_shift k a y
    _ = _ := by ring

private lemma norm_regularize_fderiv_le {n k : ℕ} {f : Space n → ℂ} {g : Fin n → Space n → ℂ}
    (hf : LocallyIntegrable f volume) (hw : ∀ i, IsWeakPartial f (g i) i)
    (hg : ∀ i, Integrable (fun y => ‖g i y‖ * weight k y))
    (φ : 𝓢(Space n, ℂ)) (hφ : HasCompactSupport φ) {A : ℝ} (hA : 0 ≤ A)
    (hdecay : ∀ z, ‖φ z‖ ≤ A * weight k z) (a : Space n) :
    ‖fderiv ℝ (regularize f φ) a‖ ≤ (((1+‖a‖)^k * A) *
      ∑ i, ∫ y, ‖g i y‖ * weight k y) := by
  refine (coordinate_opNorm _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  change ‖fderiv ℝ (fun a => ∫ y, f y * φ (a-y)) a (Pi.single i 1)‖ ≤ _
  rw [regularize_derivative hf (hw i) φ hφ a]
  exact norm_regularize_le (hg i) hA hdecay a

-- Integrate the derivative bound along the segment from the origin to the evaluation point.
private lemma regularize_change_le {n k : ℕ} {f : Space n → ℂ} {g : Fin n → Space n → ℂ}
    (hf : LocallyIntegrable f volume) (hw : ∀ i, IsWeakPartial f (g i) i)
    (hg : ∀ i, Integrable (fun y => ‖g i y‖ * weight k y))
    (φ : 𝓢(Space n, ℂ)) (hφ : HasCompactSupport φ) {A R : ℝ} (hA : 0 ≤ A)
    (hdecay : ∀ z, ‖φ z‖ ≤ A * weight k z) (x : Space n) (hx : ‖x‖ ≤ R) :
    ‖regularize f φ x - regularize f φ 0‖ ≤
      (((1+R)^k * A) * (∑ i, ∫ y, ‖g i y‖ * weight k y)) * ‖x‖ := by
  have hR : 0 ≤ R := (norm_nonneg x).trans hx
  have h₀ : (0 : Space n) ∈ Metric.closedBall 0 R := by simpa
  have hx' : x ∈ Metric.closedBall (0 : Space n) R := by simpa [Metric.mem_closedBall]
  simpa only [sub_zero] using
    (convex_closedBall (0 : Space n) R).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => regularize_differentiable hf φ hφ y)
      (fun y hy => (norm_regularize_fderiv_le hf hw hg φ hφ hA hdecay y).trans
        (by
          apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg (fun i _ =>
            integral_nonneg (fun z => mul_nonneg (norm_nonneg _) (weight_pos _ _).le)))
          apply mul_le_mul_of_nonneg_right _ hA
          exact pow_le_pow_left₀ (by positivity) (add_le_add le_rfl
            (show ‖y‖ ≤ R by simpa [Metric.mem_closedBall] using hy)) _)) h₀ hx'

private lemma regularize_assoc {n : ℕ} {f : Space n → ℂ} (hf : LocallyIntegrable f volume)
    (φ ψ : 𝓢(Space n, ℂ)) (hφ : HasCompactSupport φ) (hψ : HasCompactSupport ψ)
    (x : Space n) :
    regularize (regularize f φ) ψ x = regularize f (regularize φ ψ) x := by
  let L := ContinuousLinearMap.mul ℝ ℂ
  let M := ContinuousLinearMap.mul ℝ ℝ
  let φn : Space n → ℝ := fun y => ‖φ y‖
  let ψn : Space n → ℝ := fun y => ‖ψ y‖
  let gn := φn ⋆[M, volume] ψn
  have hφn : HasCompactSupport φn := HasCompactSupport.comp_left hφ norm_zero
  have hψn : HasCompactSupport ψn := HasCompactSupport.comp_left hψ norm_zero
  have hcφn : Continuous φn := φ.continuous.norm
  have hcψn : Continuous ψn := ψ.continuous.norm
  have hgn : HasCompactSupport gn := hφn.convolution M hψn
  have hcgn : Continuous gn :=
    hψn.continuous_convolution_right M hcφn.locallyIntegrable hcψn
  change ((f ⋆[L, volume] φ) ⋆[L, volume] ψ) x = (f ⋆[L, volume] (φ ⋆[L, volume] ψ)) x
  exact convolution_assoc L L L L mul_assoc hf.aestronglyMeasurable
    φ.continuous.aestronglyMeasurable ψ.continuous.aestronglyMeasurable
    (Eventually.of_forall (hφ.convolutionExists_right L hf φ.continuous))
    (Eventually.of_forall (hψn.convolutionExists_right M hcφn.locallyIntegrable hcψn))
    (hgn.convolutionExists_right M
      (locallyIntegrableOn_univ.mp (hf.locallyIntegrableOn univ).norm) hcgn x)

private lemma regularize_comm {n : ℕ} (φ ψ : Space n → ℂ) :
    regularize φ ψ = regularize ψ φ := by
  let L := ContinuousLinearMap.mul ℝ ℂ
  have hL : L.flip = L := by
    ext a b
    exact mul_comm b a
  change φ ⋆[L, volume] ψ = ψ ⋆[L, volume] φ
  rw [← convolution_flip, hL]

private noncomputable def centeredBump (n : ℕ) : ContDiffBump (0 : Space n) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private noncomputable def bumpDensity (n : ℕ) : Space n → ℝ :=
  (centeredBump n).normed volume

private lemma bumpDensity_nonneg {n : ℕ} (x : Space n) :
    0 ≤ bumpDensity n x := (centeredBump n).nonneg_normed x

private lemma bumpDensity_zero {n : ℕ} {x : Space n} (hx : 1 ≤ ‖x‖) :
    bumpDensity n x = 0 := by
  apply Function.notMem_support.mp
  change x ∉ Function.support ((centeredBump n).normed volume)
  rw [ContDiffBump.support_normed_eq]
  simpa [centeredBump, Metric.mem_ball] using not_lt_of_ge hx

private lemma bumpDensity_complex_support (n : ℕ) :
    HasCompactSupport (fun x => (bumpDensity n x : ℂ)) :=
  HasCompactSupport.comp_left ((centeredBump n).hasCompactSupport_normed (μ := volume))
    Complex.ofReal_zero

private noncomputable def averagingBump (n : ℕ) : 𝓢(Space n, ℂ) :=
  (bumpDensity_complex_support n).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp
      (show ContDiff ℝ (↑(⊤ : ℕ∞)) (bumpDensity n) from (centeredBump n).contDiff_normed))

private lemma averagingBump_support (n : ℕ) : HasCompactSupport (averagingBump n) :=
  bumpDensity_complex_support n

private lemma regularize_average_close {n : ℕ} {F : Space n → ℂ} (hF : Continuous F)
    {D : ℝ} (hD : ∀ x, ‖x‖ ≤ 1 → ‖F x - F 0‖ ≤ D) :
    ‖regularize F (averagingBump n) 0 - F 0‖ ≤ D := by
  have he (x : Space n) : F x * averagingBump n (0 - x) = bumpDensity n x • F x := by
    rw [zero_sub]
    change F x * ((centeredBump n).normed volume (-x) : ℂ) = _
    rw [ContDiffBump.normed_neg, Complex.real_smul, mul_comm]
    rfl
  have hI : Integrable (fun x => bumpDensity n x • F x) := by
    simpa only [he] using
      regularize_integrable hF.locallyIntegrable (averagingBump n).continuous
        (averagingBump_support n) 0
  have hC : Integrable (fun x => bumpDensity n x • F 0) :=
    ((centeredBump n).integrable_normed (μ := volume)).smul_const _
  have h₀ : (∫ x, bumpDensity n x • F 0) = F 0 :=
    (centeredBump n).integral_normed_smul volume (F 0)
  unfold regularize
  simp_rw [he]
  rw [← h₀, ← integral_sub hI hC]
  simp_rw [← smul_sub]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hi : (∫ x, D * bumpDensity n x) = D := by
    rw [integral_const_mul]
    change D * (∫ x, (centeredBump n).normed volume x) = D
    rw [ContDiffBump.integral_normed, mul_one]
  rw [← hi]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    (((centeredBump n).integrable_normed (μ := volume)).const_mul D)
  filter_upwards with x
  change ‖bumpDensity n x • (F x - F 0)‖ ≤ D * bumpDensity n x
  rw [norm_smul, Real.norm_of_nonneg (bumpDensity_nonneg x), mul_comm D]
  by_cases hx : ‖x‖ ≤ 1
  · exact mul_le_mul_of_nonneg_left (hD x hx) (bumpDensity_nonneg x)
  · simp [bumpDensity_zero (le_of_not_ge hx)]

private lemma integrable_weight {n : ℕ} :
    Integrable (weight (volume : Measure (Space n)).integrablePower : Space n → ℝ) := by
  have he (x : Space n) :
      (1 + ‖x‖) ^ (-(volume : Measure (Space n)).integrablePower : ℝ) =
        weight (volume : Measure (Space n)).integrablePower x := by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, weight]
  simpa only [he] using
    Measure.integrable_pow_neg_integrablePower (volume : Measure (Space n))

private lemma weight_integrable_of_growth {n p : ℕ} {F : Space n → ℂ} (hF : Continuous F)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, ‖F x‖ ≤ C * (1+‖x‖)^p) :
    Integrable (fun x => ‖F x‖ * weight (p + (volume : Measure (Space n)).integrablePower) x) := by
  apply (integrable_weight.const_mul C).mono'
    (hF.norm.aestronglyMeasurable.mul (weight_continuous _).aestronglyMeasurable)
  filter_upwards with x
  change ‖‖F x‖ * weight _ x‖ ≤ C * weight _ x
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (weight_pos _ _).le)]
  refine (mul_le_mul_of_nonneg_right (h x) (weight_pos _ _).le).trans_eq ?_
  unfold weight
  rw [pow_add]
  field_simp

-- Average with a fixed bump and exchange the two convolutions. The fixed smoothing
-- grows polynomially, and the difference from the average is controlled by the derivatives.
private lemma regularize_test_bound {n k : ℕ} {f : Space n → ℂ}
    {g : Fin n → Space n → ℂ}
    (hf : LocallyIntegrable f volume) (hw : ∀ i, IsWeakPartial f (g i) i)
    (hg : ∀ i, Integrable (fun y => ‖g i y‖ * weight k y)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : 𝓢(Space n, ℂ)), HasCompactSupport φ →
      ∀ A : ℝ, 0 ≤ A →
        (∀ z, ‖φ z‖ ≤ A * weight (k + 1 + (volume : Measure (Space n)).integrablePower) z) →
        ‖regularize f φ 0‖ ≤ C * A := by
  let ρ := averagingBump n
  have hρ : HasCompactSupport ρ := averagingBump_support n
  let G := regularize f ρ
  have hcG : Continuous G := (regularize_differentiable hf ρ hρ).continuous
  let S : ℝ := ∑ i, ∫ y, ‖g i y‖ * weight k y
  have hS : 0 ≤ S :=
    Finset.sum_nonneg (fun i _ =>
      integral_nonneg (fun z => mul_nonneg (norm_nonneg _) (weight_pos _ _).le))
  let B := decayBound k ρ * S
  have hB : 0 ≤ B := mul_nonneg (decayBound_nonneg _ _) hS
  have hgrowth (x : Space n) : ‖G x‖ ≤ (‖G 0‖ + B) * (1+‖x‖)^(k+1) := by
    have hh := regularize_change_le hf hw hg ρ hρ (decayBound_nonneg k ρ)
      (norm_le_decayBound k ρ) x (le_refl ‖x‖)
    calc
      ‖G x‖ = ‖(G x - G 0) + G 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖G x - G 0‖ + ‖G 0‖ := norm_add_le _ _
      _ ≤ (((1+‖x‖)^k * decayBound k ρ) * S) * ‖x‖ + ‖G 0‖ := add_le_add hh le_rfl
      _ = B * ((1+‖x‖)^k * ‖x‖) + ‖G 0‖ := by dsimp only [B]; ring
      _ ≤ B * (1+‖x‖)^(k+1) + ‖G 0‖ * (1+‖x‖)^(k+1) := by
        apply add_le_add
        · rw [pow_succ]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_left zero_le_one) (by positivity)) hB
        · exact le_mul_of_one_le_right (norm_nonneg _)
            (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))
      _ = _ := by ring
  let N := k + 1 + (volume : Measure (Space n)).integrablePower
  have hN : k ≤ N := by dsimp [N]; omega
  have hIG : Integrable (fun y => ‖G y‖ * weight N y) :=
    weight_integrable_of_growth hcG (add_nonneg (norm_nonneg _) hB) hgrowth
  let I : ℝ := ∫ y, ‖G y‖ * weight N y
  have hI : 0 ≤ I := integral_nonneg (fun _ => mul_nonneg (norm_nonneg _) (weight_pos _ _).le)
  refine ⟨I + 2 ^ k * S, add_nonneg hI (mul_nonneg (by positivity) hS), ?_⟩
  intro φ hφ A hA hdecay
  let F := regularize f φ
  have hdecay' z := (hdecay z).trans (mul_le_mul_of_nonneg_left (weight_antitone hN z) hA)
  have hclose : ‖regularize F ρ 0 - F 0‖ ≤ (2 ^ k * A) * S := by
    apply regularize_average_close (regularize_differentiable hf φ hφ).continuous
    intro x hx
    have H := regularize_change_le hf hw hg φ hφ hA hdecay' x hx
    have hD : 0 ≤ (2 ^ k * A) * S := mul_nonneg (mul_nonneg (by positivity) hA) hS
    have H' : ‖F x - F 0‖ ≤ (((1+(1 : ℝ))^k * A) * S) * ‖x‖ := H
    norm_num only [one_add_one_eq_two] at H'
    exact H'.trans (mul_le_of_le_one_right hD hx)
  have hassoc : regularize F ρ 0 = regularize G φ 0 := by
    calc
      regularize F ρ 0 = regularize f (regularize φ ρ) 0 := regularize_assoc hf φ ρ hφ hρ 0
      _ = regularize f (regularize ρ φ) 0 := by rw [regularize_comm φ ρ]
      _ = regularize G φ 0 := (regularize_assoc hf ρ φ hρ hφ 0).symm
  have hterm : ‖regularize F ρ 0‖ ≤ A * I := by
    rw [hassoc]
    simpa only [norm_zero, add_zero, one_pow, one_mul] using norm_regularize_le hIG hA hdecay 0
  change ‖F 0‖ ≤ _
  calc
    ‖F 0‖ = ‖regularize F ρ 0 - (regularize F ρ 0 - F 0)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖regularize F ρ 0‖ + ‖regularize F ρ 0 - F 0‖ := norm_sub_le _ _
    _ ≤ (A * I) + ((2 ^ k * A) * S) := add_le_add hterm hclose
    _ = _ := by ring

private def compactTests (n : ℕ) : Submodule ℂ 𝓢(Space n, ℂ) where
  carrier := {φ | HasCompactSupport (φ : Space n → ℂ)}
  zero_mem' := HasCompactSupport.zero
  add_mem' := fun h₁ h₂ => h₁.add h₂
  smul_mem' := fun c _ h => HasCompactSupport.smul_left (f := fun _ => c) h

private noncomputable def testIntegral {n : ℕ} {f : Space n → ℂ}
    (hf : LocallyIntegrable f volume) : Module.Dual ℂ (compactTests n) where
  toFun φ := ∫ x, f x * φ.1 x
  map_add' φ ψ := by
    have hφ := hf.integrable_smul_right_of_hasCompactSupport φ.1.continuous φ.2
    have hψ := hf.integrable_smul_right_of_hasCompactSupport ψ.1.continuous ψ.2
    change (∫ x, f x * (φ.1 x + ψ.1 x)) = _
    simp_rw [mul_add]
    exact integral_add hφ hψ
  map_smul' c φ := by
    change (∫ x, f x * (c * φ.1 x)) = c * ∫ x, f x * φ.1 x
    simp_rw [mul_left_comm (f _), integral_const_mul]

theorem OMA.solution : type_of% @OMA.S_mo_459757.main := by
  intro n _ f hf h
  choose g hB hw using h
  let k := n + n + 1
  let N := k + 1 + (volume : Measure (Space n)).integrablePower
  have hg (i : Fin n) : Integrable (fun y => ‖g i y‖ * weight k y) := by
    obtain ⟨C, hC, hgrowth⟩ := bmo_ball_growth (hB i)
    exact weighted_of_ball_growth (hB i).1 hC hgrowth
  obtain ⟨C, hC, hbound⟩ := regularize_test_bound hf hw hg
  let C' : ℝ≥0 := ⟨C * 2 ^ N, mul_nonneg hC (by positivity)⟩
  let P : Seminorm ℂ 𝓢(Space n, ℂ) := C' • testSeminorm n N
  have hP : Continuous P := (testSeminorm_continuous n N).const_smul C'
  have hdom (φ : compactTests n) : ‖testIntegral hf φ‖ ≤ P φ.1 := by
    let ψf : Space n → ℂ := fun z => φ.1 (-z)
    have hψf : HasCompactSupport ψf := φ.2.comp_homeomorph (Homeomorph.neg (Space n))
    let ψ := hψf.toSchwartzMap ((φ.1.smooth ⊤).comp (show ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun x : Space n => -x) by fun_prop))
    have he (z : Space n) : ψ z = φ.1 (-z) := rfl
    have hd (z : Space n) : ‖ψ z‖ ≤ decayBound N φ.1 * weight N z := by
      rw [he]
      simpa only [weight, norm_neg] using norm_le_decayBound N φ.1 (-z)
    have hv := hbound ψ hψf (decayBound N φ.1) (decayBound_nonneg N φ.1) hd
    have hr : regularize f ψ 0 = testIntegral hf φ := by
      unfold regularize
      simp only [zero_sub, he, neg_neg]
      rfl
    rw [hr] at hv
    exact hv.trans_eq (by
      change C * (2 ^ N * testSeminorm n N φ.1) = (C * 2 ^ N) * testSeminorm n N φ.1
      rw [mul_assoc])
  letI : PolynormableSpace ℂ 𝓢(Space n, ℂ) :=
    (schwartz_withSeminorms ℂ (Space n) ℂ).toPolynormableSpace
  obtain ⟨T, hT, _⟩ :=
    Module.Dual.exists_continuous_extension_of_le_seminorm (compactTests n) (testIntegral hf) hP hdom
  exact ⟨ContinuousLinearMap.toPointwiseConvergenceCLM _ _ _ _ T, fun φ hφ => hT ⟨φ, hφ⟩⟩
