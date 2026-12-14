import OMAStatements.S_mo_159641

/-
Crux: For every natural n and every continuous f : (Fin (n + 1) → ℝ) → ℂ
with f 0 = 0, there exists a test function φ such that the real part of
∫ x, f (jet n φ x) is strictly greater than
-∑' m : ℕ, ((1 / 2 : ℝ) ^ m / (m + 1)) *
  ∫ x, (1 - Real.cos (iteratedDeriv m (φ : ℝ → ℝ) x)).
-/

open OMA.S_mo_159641
open scoped Distributions ComplexOrder Topology Matrix
open Set Filter MeasureTheory Function

namespace OMA.Mo159641Counterexample

noncomputable section

private def D (m : ℕ) (φ : Test) : ℝ → ℝ :=
  iteratedDeriv m (φ : ℝ → ℝ)

private lemma smooth (φ : Test) (m : ℕ) : ContDiff ℝ m (φ : ℝ → ℝ) :=
  φ.contDiff.of_le (show (m : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) from mod_cast le_top)

private lemma D_cont (m : ℕ) (φ : Test) : Continuous (D m φ) :=
  (smooth φ m).continuous_iteratedDeriv m le_rfl

private lemma D_add (m : ℕ) (φ ψ : Test) (x : ℝ) :
    D m (φ + ψ) x = D m φ x + D m ψ x :=
  iteratedDeriv_fun_add (smooth φ m).contDiffAt (smooth ψ m).contDiffAt

private lemma D_sub (m : ℕ) (φ ψ : Test) (x : ℝ) :
    D m (φ - ψ) x = D m φ x - D m ψ x :=
  iteratedDeriv_fun_sub (smooth φ m).contDiffAt (smooth ψ m).contDiffAt

private lemma D_smul (m : ℕ) (c : ℝ) (φ : Test) (x : ℝ) :
    D m (c • φ) x = c * D m φ x :=
  iteratedDeriv_const_mul_field c (φ : ℝ → ℝ)

private lemma D_zero (m : ℕ) (x : ℝ) : D m 0 x = 0 :=
  iteratedDeriv_fun_const_zero

private lemma D_eq_zero (m : ℕ) (φ : Test) {x : ℝ}
    (hx : x ∉ tsupport (φ : ℝ → ℝ)) : D m φ x = 0 := by
  have h : EqOn (φ : ℝ → ℝ) (fun _ => (0 : ℝ)) (tsupport (φ : ℝ → ℝ))ᶜ :=
    fun y hy => image_eq_zero_of_notMem_tsupport hy
  simpa only [D, iteratedDeriv_fun_const_zero] using
    h.iteratedDeriv_of_isOpen (isClosed_tsupport _).isOpen_compl m hx

private lemma D_tsupport (m : ℕ) (φ : Test) :
    tsupport (D m φ) ⊆ tsupport (φ : ℝ → ℝ) :=
  closure_minimal (fun _ hx => by
    by_contra h
    exact hx (D_eq_zero m φ h)) (isClosed_tsupport _)

private lemma D_compact (m : ℕ) (φ : Test) : HasCompactSupport (D m φ) :=
  φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) (D_tsupport m φ)

private def loss (r : ℝ) : ℝ := 1 - Real.cos r

private lemma loss_zero : loss 0 = 0 := by simp [loss]

private lemma loss_cont : Continuous loss :=
  continuous_const.sub Real.continuous_cos

private lemma loss_nonneg (r : ℝ) : 0 ≤ loss r :=
  sub_nonneg.mpr (Real.cos_le_one r)

private lemma loss_le (r : ℝ) : loss r ≤ 2 := by
  unfold loss
  linarith [Real.neg_one_le_cos r]

private lemma loss_lipschitz (r s : ℝ) : |loss r - loss s| ≤ |r - s| := by
  rw [loss, loss, sub_sub_sub_cancel_left, abs_sub_comm]
  exact Real.abs_cos_sub_cos_le r s

private def weight (m : ℕ) : ℝ := (1 / 2 : ℝ) ^ m / ((m : ℝ) + 1)

private lemma weight_pos (m : ℕ) : 0 < weight m := by unfold weight; positivity

private lemma weight_le (m : ℕ) : weight m ≤ (1 / 2 : ℝ) ^ m := by
  exact div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) m])

private def piece (m : ℕ) (φ : Test) : ℝ := ∫ x : ℝ, loss (D m φ x)

private def energy (φ : Test) : ℝ := ∑' m, weight m * piece m φ

private def law (φ : Test) : ℂ := (Real.exp (-energy φ) : ℝ)

private lemma loss_integrable (m : ℕ) (φ : Test) :
    Integrable (fun x => loss (D m φ x)) :=
  (loss_cont.comp (D_cont m φ)).integrable_of_hasCompactSupport
    ((D_compact m φ).comp_left loss_zero)

private lemma piece_nonneg (m : ℕ) (φ : Test) : 0 ≤ piece m φ :=
  integral_nonneg (fun x => loss_nonneg _)

private lemma compact_box {K : Set ℝ} (hK : IsCompact K) :
    ∃ R : ℝ, 0 ≤ R ∧ K ⊆ Icc (-R) R := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp
    hK.isBounded
  refine ⟨max 0 R, le_max_left .., ?_⟩
  simpa [Real.closedBall_eq_Icc] using hR.trans (Metric.closedBall_subset_closedBall (le_max_right 0 R))

private lemma piece_le (m : ℕ) (φ : Test) (R : ℝ) (hR : 0 ≤ R)
    (hbox : tsupport (φ : ℝ → ℝ) ⊆ Icc (-R) R) : piece m φ ≤ 4 * R := by
  have hz : ∀ x ∉ Icc (-R) R, loss (D m φ x) = 0 :=
    fun x hx => by rw [D_eq_zero m φ (fun h => hx (hbox h)), loss_zero]
  have h := norm_setIntegral_le_of_norm_le_const
    (μ := volume) (s := Icc (-R) R) (f := fun x => loss (D m φ x)) (C := 2) (by simp)
    (fun x _ => by rw [Real.norm_eq_abs, abs_of_nonneg (loss_nonneg _)]; exact loss_le _)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz] at h
  change ‖piece m φ‖ ≤ _ at h
  rw [Real.norm_eq_abs, abs_of_nonneg (piece_nonneg m φ), measureReal_def, Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith)] at h
  linarith

private lemma summable_energy (φ : Test) : Summable (fun m => weight m * piece m φ) := by
  obtain ⟨R, hR, hbox⟩ := compact_box φ.hasCompactSupport
  apply Summable.of_nonneg_of_le (fun m => mul_nonneg (weight_pos m).le (piece_nonneg m φ))
    (fun m => mul_le_mul (weight_le m) (piece_le m φ R hR hbox)
      (piece_nonneg m φ) (by positivity))
  exact (summable_geometric_of_abs_lt_one (by norm_num : |(1 / 2 : ℝ)| < 1)).mul_right (4 * R)

private lemma energy_ge (m : ℕ) (φ : Test) : weight m * piece m φ ≤ energy φ :=
  (summable_energy φ).le_tsum m (fun i _ => mul_nonneg (weight_pos i).le (piece_nonneg i φ))

private lemma law_zero : law 0 = 1 := by
  simp [law, energy, piece, D_zero, loss_zero]

private lemma law_stationary : Stationary law := by
  intro a φ ψ h
  have he : (ψ : ℝ → ℝ) = fun x => φ (x - a) := funext h
  have hp (m : ℕ) : piece m ψ = piece m φ := by
    simpa only [piece, D, he, iteratedDeriv_comp_sub_const] using
      integral_sub_right_eq_self (fun x => loss (D m φ x)) a
  simp only [law, energy, hp]

private lemma law_independent : IndependentValues law := by
  intro φ ψ h
  have hp (m : ℕ) : piece m (φ + ψ) = piece m φ + piece m ψ := by
    unfold piece
    rw [← integral_add (loss_integrable m φ) (loss_integrable m ψ)]
    apply integral_congr_ae
    filter_upwards with x
    change loss (D m (φ + ψ) x) = loss (D m φ x) + loss (D m ψ x)
    rw [D_add]
    by_cases hx : x ∈ tsupport (φ : ℝ → ℝ)
    · rw [D_eq_zero m ψ (fun hy => Set.disjoint_left.mp h hx hy), add_zero, loss_zero, add_zero]
    · rw [D_eq_zero m φ hx, zero_add, loss_zero, zero_add]
  have he : energy (φ + ψ) = energy φ + energy ψ := by
    simp only [energy, hp, mul_add]
    exact (summable_energy φ).tsum_add (summable_energy ψ)
  simp [law, he, neg_add, Real.exp_add, mul_comm]

private def bump : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

private def profile (m : ℕ) : Test :=
  ⟨fun x => bump x * ((m.factorial : ℝ)⁻¹ * x ^ m),
    bump.contDiff.mul (contDiff_const.mul (contDiff_id.pow m)),
    bump.hasCompactSupport.mul_right, Set.subset_univ _⟩

private lemma profile_support (m : ℕ) :
    tsupport (profile m : ℝ → ℝ) ⊆ Icc (-1) 1 := by
  refine tsupport_mul_subset_left.trans ?_
  rw [bump.tsupport_eq, Real.closedBall_eq_Icc]
  simp [bump]

private lemma profile_derivative (m : ℕ) : D m (profile m) 0 = 1 := by
  have he : EqOn (profile m : ℝ → ℝ) (fun x => (m.factorial : ℝ)⁻¹ * x ^ m)
      (Metric.ball 0 (1 / 2)) := by
    intro x hx
    change bump x * ((m.factorial : ℝ)⁻¹ * x ^ m) = _
    rw [bump.one_of_mem_closedBall (Metric.ball_subset_closedBall hx), one_mul]
  calc
    D m (profile m) 0 = iteratedDeriv m (fun x : ℝ => (m.factorial : ℝ)⁻¹ * x ^ m) 0 :=
      he.iteratedDeriv_of_isOpen Metric.isOpen_ball m (Metric.mem_ball_self (by norm_num))
    _ = 1 := by
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero, if_pos rfl]
      exact inv_mul_cancel₀ (by exact_mod_cast (Nat.factorial_ne_zero m))

private lemma profile_piece_pos (m : ℕ) : 0 < piece m (profile m) := by
  apply (integral_pos_iff_support_of_nonneg (fun x => loss_nonneg _) (loss_integrable m _)).2
  have hs : IsOpen (support (fun x => loss (D m (profile m) x))) :=
    (loss_cont.comp (D_cont m (profile m))).isOpen_support
  apply hs.measure_pos volume
  refine ⟨0, ?_⟩
  change loss (D m (profile m) 0) ≠ 0
  rw [profile_derivative]
  intro h
  have hc : Real.cos 1 = 1 := by linarith [show 1 - Real.cos 1 = 0 from h]
  have : (1 : ℝ) = 0 := (Real.cos_eq_one_iff_of_lt_of_lt
    (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])).mp hc
  norm_num at this

private def compressFun (m : ℕ) (t : ℝ) (x : ℝ) : ℝ :=
  t ^ m * profile m (t⁻¹ * x)

private lemma compress_support (m : ℕ) (t : ℝ) (ht : 0 < t) :
    tsupport (compressFun m t) ⊆ Icc (-t) t := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  by_contra h
  have hz : (profile m : ℝ → ℝ) (t⁻¹ * x) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hs
    obtain ⟨hl, hu⟩ := profile_support m hs
    rw [← div_eq_inv_mul, le_div_iff₀ ht] at hl
    rw [← div_eq_inv_mul, div_le_iff₀ ht] at hu
    exact h ⟨by simpa using hl, by simpa using hu⟩
  exact hx (by simp [compressFun, hz])

private def compress (m : ℕ) (t : ℝ) (ht : 0 < t) : Test :=
  ⟨compressFun m t,
    contDiff_const.mul ((profile m).contDiff.comp (contDiff_const.mul contDiff_id)),
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (compress_support m t ht),
    Set.subset_univ _⟩

private lemma D_compress (m j : ℕ) (t : ℝ) (ht : 0 < t) (hj : j ≤ m) (x : ℝ) :
    D j (compress m t ht) x = t ^ (m - j) * D j (profile m) (t⁻¹ * x) := by
  change iteratedDeriv j (fun x => t ^ m * profile m (t⁻¹ * x)) x = _
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_comp_const_mul (smooth (profile m) j)]
  simp only [Pi.smul_apply, smul_eq_mul, inv_pow, D]
  rw [← mul_assoc, ← pow_sub₀ t ht.ne' hj]

private lemma integral_rescale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) (t : ℝ) (ht : 0 < t) :
    (∫ x : ℝ, g (t⁻¹ * x)) = t • (∫ x : ℝ, g x) := by
  rw [Measure.integral_comp_mul_left, inv_inv, abs_of_pos ht]

private lemma obstruction (n : ℕ) (f : (Fin (n + 1) → ℝ) → ℂ)
    (hf : Continuous f) (h0 : f 0 = 0) :
    ∃ φ : Test, -energy φ < (∫ x : ℝ, f (jet n φ x)).re := by
  let m := n + 1
  let c := weight m * piece m (profile m)
  have hc : 0 < c := mul_pos (weight_pos _) (profile_piece_pos _)
  have hf' : ContinuousAt f 0 := hf.continuousAt
  obtain ⟨r, hr, hfr⟩ := Metric.continuousAt_iff.mp hf' (c / 4) (by positivity)
  have hb (i : Fin (n + 1)) : ∃ B : ℝ, ∀ y, ‖D i.val (profile m) y‖ ≤ B :=
    (D_compact i.val (profile m)).exists_bound_of_continuous (D_cont _ _)
  choose B hB using hb
  let M : ℝ := ∑ i, max 0 (B i)
  have hM : 0 ≤ M := Finset.sum_nonneg (fun i _ => le_max_left 0 (B i))
  have hBM (i : Fin (n + 1)) : B i ≤ M :=
    (le_max_right 0 (B i)).trans (Finset.single_le_sum
      (f := fun j => max 0 (B j)) (fun j _ => le_max_left 0 (B j)) (Finset.mem_univ i))
  let t : ℝ := min 1 (r / (M + 1)) / 2
  have ht : 0 < t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 := by dsimp [t]; linarith [min_le_left (1 : ℝ) (r / (M + 1))]
  have htM : t * M < r := by
    have h := min_le_right (1 : ℝ) (r / (M + 1))
    have hh := (le_div_iff₀ (show 0 < M + 1 by positivity)).mp h
    dsimp [t] at *
    nlinarith
  let J (y : ℝ) : Fin (n + 1) → ℝ := fun i => t ^ (m - i.val) * D i.val (profile m) y
  have hJ (y : ℝ) : ‖J y‖ < r := by
    refine (pi_norm_lt_iff hr).mpr fun i => ?_
    have hi : 1 ≤ m - i.val := by have := i.isLt; dsimp [m]; omega
    change ‖t ^ (m - i.val) * D i.val (profile m) y‖ < r
    rw [norm_mul, Real.norm_eq_abs (t ^ (m - i.val)), abs_of_pos (pow_pos ht _)]
    have hp : t ^ (m - i.val) ≤ t := by
      simpa only [pow_one] using pow_le_pow_of_le_one ht.le ht1 hi
    exact (mul_le_mul hp ((hB i y).trans (hBM i)) (norm_nonneg _) ht.le).trans_lt htM
  have hsmall (y : ℝ) : ‖f (J y)‖ ≤ c / 4 := by
    have h := hfr (x := J y) (by simpa [dist_zero_right] using hJ y)
    simpa [h0, dist_zero_right] using h.le
  have hzero (y : ℝ) (hy : y ∉ Icc (-1 : ℝ) 1) : f (J y) = 0 := by
    have hz : J y = 0 := by
      ext i
      change t ^ (m - i.val) * D i.val (profile m) y = 0
      rw [D_eq_zero _ _ (fun h => hy (profile_support m h)), mul_zero]
    rw [hz, h0]
  have hbound : ‖∫ y : ℝ, f (J y)‖ ≤ c / 2 := by
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc (-1 : ℝ) 1)
      (f := fun y => f (J y)) (C := c / 4) (by simp) (fun y _ => hsmall y)
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero, measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by norm_num)] at h
    linarith
  refine ⟨compress m t ht, ?_⟩
  have hp : piece m (compress m t ht) = t * piece m (profile m) := by
    simp only [piece, D_compress m m t ht le_rfl, Nat.sub_self, pow_zero, one_mul]
    exact integral_rescale (fun x => loss (D m (profile m) x)) t ht
  have hj (x : ℝ) : jet n (compress m t ht) x = J (t⁻¹ * x) := by
    ext i
    exact D_compress m i.val t ht (Nat.le_of_lt i.isLt) x
  simp only [hj]
  rw [integral_rescale (fun y => f (J y)) t ht]
  have hl : -(c / 2) ≤ (∫ y : ℝ, f (J y)).re := by
    linarith [Complex.abs_re_le_norm (∫ y : ℝ, f (J y)),
      neg_abs_le ((∫ y : ℝ, f (J y)).re)]
  have hge := energy_ge m (compress m t ht)
  rw [hp] at hge
  rw [Complex.smul_re]
  change -energy (compress m t ht) < t * (∫ y : ℝ, f (J y)).re
  have htc : 0 < t * c := mul_pos ht hc
  change 0 < t * (weight m * piece m (profile m)) at htc
  dsimp [c] at hl
  nlinarith [mul_le_mul_of_nonneg_left hl ht.le]

private def window (R : ℝ) : Set ℝ := Icc (-R) R

private def outside (N m : ℕ) : Set ℝ :=
  if m < N then univ else (window (m : ℝ))ᶜ

private lemma outside_measurable (N m : ℕ) : MeasurableSet (outside N m) := by
  unfold outside window
  split <;> simp

private def boundPiece (N m : ℕ) (φ : Test) : ℝ :=
  weight m * ∫ x in outside N m, ‖D m φ x‖

private lemma boundPiece_zero (N m : ℕ) (φ : Test) (hm : N ≤ m)
    (hs : tsupport (φ : ℝ → ℝ) ⊆ window (m : ℝ)) : boundPiece N m φ = 0 := by
  unfold boundPiece outside
  rw [if_neg (not_lt.mpr hm)]
  have hi : (∫ x in (window (m : ℝ))ᶜ, ‖D m φ x‖) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    rw [D_eq_zero m φ (fun h => hx (hs h)), norm_zero]
  rw [hi, mul_zero]

private lemma boundPiece_nonneg (N m : ℕ) (φ : Test) : 0 ≤ boundPiece N m φ :=
  mul_nonneg (weight_pos m).le (integral_nonneg (fun _ => norm_nonneg _))

private lemma box_mono {R S : ℝ} (h : R ≤ S) : window R ⊆ window S :=
  Icc_subset_Icc (neg_le_neg h) h

private lemma volume_window (R : ℝ) (hR : 0 ≤ R) : volume.real (window R) = 2 * R := by
  rw [window, measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
  ring

private lemma bound_summable (N : ℕ) (φ : Test) : Summable (fun m => boundPiece N m φ) := by
  obtain ⟨R, _, hR⟩ := compact_box φ.hasCompactSupport
  obtain ⟨r : ℕ, hr⟩ := exists_nat_ge R
  refine summable_of_ne_finset_zero (s := Finset.range (max N r)) fun m hm => ?_
  have hm' : max N r ≤ m := by simpa using hm
  exact boundPiece_zero N m φ ((le_max_left ..).trans hm')
    (hR.trans (box_mono (hr.trans (Nat.cast_le.mpr ((le_max_right ..).trans hm')))))

private lemma D_integrable (m : ℕ) (φ : Test) : Integrable (D m φ) :=
  (D_cont m φ).integrable_of_hasCompactSupport (D_compact m φ)

private def boundSeminorm (N : ℕ) : Seminorm ℝ Test := by
  refine Seminorm.of (fun φ => ∑' m, boundPiece N m φ) ?_ ?_
  · intro φ ψ
    rw [← (bound_summable N φ).tsum_add (bound_summable N ψ)]
    refine (bound_summable N (φ + ψ)).tsum_le_tsum (fun m => ?_)
      ((bound_summable N φ).add (bound_summable N ψ))
    unfold boundPiece
    rw [← mul_add, ← integral_add (D_integrable m φ).norm.integrableOn
      (D_integrable m ψ).norm.integrableOn]
    refine mul_le_mul_of_nonneg_left (integral_mono (D_integrable m (φ + ψ)).norm.integrableOn
      ((D_integrable m φ).norm.add (D_integrable m ψ).norm).integrableOn (fun x => ?_))
      (weight_pos m).le
    change ‖D m (φ + ψ) x‖ ≤ ‖D m φ x‖ + ‖D m ψ x‖
    rw [D_add]
    exact norm_add_le _ _
  · intro r φ
    rw [← tsum_mul_left]
    congr 1
    funext m
    unfold boundPiece
    simp only [D_smul, norm_mul, integral_const_mul]
    ring

private lemma seminorm_cont (p : Seminorm ℝ Test)
    (h : ∀ (K : TopologicalSpace.Compacts ℝ) (hK : (K : Set ℝ) ⊆
       ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ)),
      Continuous fun f : 𝓓^{⊤}_{K}(ℝ, ℝ) => p (TestFunction.ofSupportedIn hK f)) :
    Continuous p := by
  let p' : Seminorm ℝ (ULift.{0} Test) := p.comp (ULift.moduleEquiv : ULift.{0} Test ≃ₗ[ℝ] Test).toLinearMap
  let normed := p'.toAddGroupSeminorm.toSeminormedAddCommGroup
  letI : SeminormedAddCommGroup (ULift.{0} Test) := normed
  letI : TopologicalSpace (ULift.{0} Test) := normed.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  letI : NormedSpace ℝ (ULift.{0} Test) := ⟨fun r x => by
    change p' (r • x) ≤ ‖r‖ * p' x
    rw [map_smul_eq_mul]⟩
  let u : Test →ₗ[ℝ] ULift.{0} Test := (ULift.moduleEquiv : ULift.{0} Test ≃ₗ[ℝ] Test).symm.toLinearMap
  have hu : Continuous u := by
    rw [TestFunction.continuous_iff_continuous_comp]
    intro K hK
    let g : 𝓓^{⊤}_{K}(ℝ, ℝ) →ₗ[ℝ] ULift.{0} Test :=
      u.comp (TestFunction.ofSupportedInCLM ℝ hK).toLinearMap
    change Continuous g
    apply (WithSeminorms.continuous_iff_continuous_comp (norm_withSeminorms ℝ _) g).2
    intro i
    exact h K hK
  exact continuous_norm.comp hu

private lemma bound_cont (N : ℕ) : Continuous (boundSeminorm N) := by
  apply seminorm_cont
  intro K hK
  obtain ⟨R, hR0, hR⟩ := compact_box K.isCompact
  obtain ⟨r : ℕ, hr⟩ := exists_nat_ge R
  let s := Finset.range (max N r)
  let q : ℕ → Seminorm ℝ 𝓓^{⊤}_{K}(ℝ, ℝ) := ContDiffMapSupportedIn.seminorm ℝ ℝ ℝ ⊤ K
  let C (m : ℕ) : NNReal := ⟨weight m * (2 * R), mul_nonneg (weight_pos m).le (by positivity)⟩
  let Q (m : ℕ) : Seminorm ℝ 𝓓^{⊤}_{K}(ℝ, ℝ) := C m • q m
  let u : 𝓓^{⊤}_{K}(ℝ, ℝ) →ₗ[ℝ] Test :=
    (TestFunction.ofSupportedInCLM ℝ hK).toLinearMap
  change Continuous ((boundSeminorm N).comp u)
  refine Seminorm.continuous_of_le (q := ∑ m ∈ s, Q m) ?_ ?_
  · refine Seminorm.continuous_finsetSum (fun m _ => ?_)
    change Continuous (fun φ : 𝓓^{⊤}_{K}(ℝ, ℝ) => (C m : ℝ) * q m φ)
    exact continuous_const.mul
      ((ContDiffMapSupportedIn.withSeminorms ℝ ℝ ℝ ⊤ K).continuous_seminorm m)
  · intro φ
    have hφ : tsupport ((u φ : Test) : ℝ → ℝ) ⊆ window R := φ.tsupport_subset.trans hR
    change (∑' m, boundPiece N m (u φ)) ≤ _
    rw [tsum_eq_sum (s := s)]
    · change _ ≤ FunLike.coeAddMonoidHom _ _ _ (∑ m ∈ s, Q m) φ
      simp_rw [map_sum, Finset.sum_apply]
      refine Finset.sum_le_sum fun m _ => ?_
      have hb (x : ℝ) : ‖D m (u φ) x‖ ≤ q m φ := by
        rw [D, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        exact ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm ℝ le_top
      have hz (x : ℝ) (hx : x ∉ window R) : ‖D m (u φ) x‖ = 0 :=
        by rw [D_eq_zero m (u φ) (fun h => hx (hφ h)), norm_zero]
      have hi := norm_setIntegral_le_of_norm_le_const (μ := volume)
        (s := window R ∩ outside N m) (f := fun x => ‖D m (u φ) x‖) (C := q m φ)
        ((measure_mono inter_subset_left).trans_lt (isCompact_Icc.measure_lt_top))
        (fun x _ => by simpa only [norm_norm] using hb x)
      have he : (∫ x in window R ∩ outside N m, ‖D m (u φ) x‖) =
          ∫ x in outside N m, ‖D m (u φ) x‖ := by
        rw [← Measure.restrict_restrict (μ := volume) (s := window R)
          (t := outside N m) measurableSet_Icc]
        exact setIntegral_eq_integral_of_forall_compl_eq_zero hz
      rw [he, Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))] at hi
      have hvol : volume.real (window R ∩ outside N m) ≤ 2 * R := by
        rw [← volume_window R hR0]
        exact measureReal_mono inter_subset_left (isCompact_Icc.measure_lt_top.ne)
      change boundPiece N m (u φ) ≤ weight m * (2 * R) * q m φ
      unfold boundPiece
      rw [mul_assoc, mul_comm (2 * R)]
      exact mul_le_mul_of_nonneg_left (hi.trans (mul_le_mul_of_nonneg_left hvol (apply_nonneg _ _)))
        (weight_pos m).le
    · intro m hm
      have hm' : max N r ≤ m := by simpa [s] using hm
      exact boundPiece_zero N m (u φ) ((le_max_left ..).trans hm')
        (hφ.trans (box_mono (hr.trans (Nat.cast_le.mpr ((le_max_right ..).trans hm')))))

private def errorTerm (N m : ℕ) : ℝ :=
  if m < N then 0 else 4 * (1 / 2 : ℝ) ^ m

private lemma loss_gap_bound (N m : ℕ) (φ ψ : Test) :
    |weight m * piece m φ - weight m * piece m ψ| ≤
      boundPiece N m (φ - ψ) + errorTerm N m := by
  let g : ℝ → ℝ := fun x => loss (D m φ x) - loss (D m ψ x)
  have hg : Integrable g := (loss_integrable m φ).sub (loss_integrable m ψ)
  have hi := norm_integral_le_integral_norm (μ := volume) g
  rw [← integral_add_compl (outside_measurable N m) hg.norm] at hi
  have hleft : (∫ x in outside N m, ‖g x‖) ≤ ∫ x in outside N m, ‖D m (φ - ψ) x‖ := by
    refine integral_mono hg.norm.integrableOn (D_integrable m (φ - ψ)).norm.integrableOn fun x => ?_
    simpa only [g, Real.norm_eq_abs, D_sub] using loss_lipschitz (D m φ x) (D m ψ x)
  have hright : weight m * (∫ x in (outside N m)ᶜ, ‖g x‖) ≤ errorTerm N m := by
    unfold outside errorTerm
    split
    · simp
    · rw [compl_compl]
      have hh := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := window (m : ℝ))
        (f := fun x => ‖g x‖) (C := 2) isCompact_Icc.measure_lt_top (fun x _ => by
          rw [norm_norm, Real.norm_eq_abs, abs_le]
          constructor <;> dsimp [g] <;>
            linarith [loss_nonneg (D m φ x), loss_nonneg (D m ψ x),
              loss_le (D m φ x), loss_le (D m ψ x)])
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _)),
        volume_window _ (Nat.cast_nonneg m)] at hh
      have hh' : (∫ x in window (m : ℝ), ‖g x‖) ≤ 4 * (m : ℝ) := by linarith
      refine (mul_le_mul_of_nonneg_left hh' (weight_pos m).le).trans ?_
      unfold weight
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have hp : 0 ≤ 4 * (1 / 2 : ℝ) ^ m := by positivity
      nlinarith
  rw [← mul_sub, abs_mul, abs_of_nonneg (weight_pos m).le]
  have hp : piece m φ - piece m ψ = ∫ x, g x := by
    exact (integral_sub (loss_integrable m φ) (loss_integrable m ψ)).symm
  rw [hp, ← Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left hi (weight_pos m).le).trans (by
    rw [mul_add, boundPiece]
    exact add_le_add (mul_le_mul_of_nonneg_left hleft (weight_pos m).le) hright)

private lemma error_summable (N : ℕ) : Summable (errorTerm N) := by
  have h := (summable_geometric_of_abs_lt_one
    (by norm_num : |(1 / 2 : ℝ)| < 1)).mul_left (4 : ℝ)
  refine Summable.of_nonneg_of_le (fun m => ?_)
    (fun m => show errorTerm N m ≤ 4 * (1 / 2 : ℝ) ^ m from ?_) h
  · unfold errorTerm
    split <;> positivity
  · unfold errorTerm
    split <;> first | positivity | rfl

private lemma error_small {ε : ℝ} (hε : 0 < ε) : ∃ N, (∑' m, errorTerm N m) < ε := by
  let b : ℕ → ℝ := fun m => 4 * (1 / 2 : ℝ) ^ m
  have hb : Summable b := (summable_geometric_of_abs_lt_one
    (by norm_num : |(1 / 2 : ℝ)| < 1)).mul_left (4 : ℝ)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_order.mp hb.tendsto_sum_tsum_nat).1 ((∑' m, b m) - ε) (by linarith))
  have hN' := hN N le_rfl
  let a : ℕ → ℝ := fun m => if m < N then b m else 0
  have ha0 (m : ℕ) (hm : m ∉ Finset.range N) : a m = 0 :=
    if_neg (by simpa only [Finset.mem_range] using hm)
  have ha : Summable a := summable_of_ne_finset_zero ha0
  have he : (∑' m, b m) = (∑ m ∈ Finset.range N, b m) + ∑' m, errorTerm N m := by
    calc
      (∑' m, b m) = ∑' m, (a m + errorTerm N m) := by
        apply tsum_congr
        intro m
        by_cases hm : m < N <;> simp [a, b, errorTerm, hm]
      _ = (∑' m, a m) + ∑' m, errorTerm N m := ha.tsum_add (error_summable N)
      _ = (∑ m ∈ Finset.range N, b m) + ∑' m, errorTerm N m := by
        rw [tsum_eq_sum ha0]
        congr 1
        exact Finset.sum_congr rfl (fun m hm => if_pos (Finset.mem_range.mp hm))
  exact ⟨N, by linarith⟩

private lemma energy_continuous : Continuous energy := by
  rw [continuous_iff_continuousAt]
  intro φ
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := error_small (show 0 < ε / 2 by positivity)
  have hcont : ContinuousAt (fun ψ : Test => boundSeminorm N (ψ - φ)) φ :=
    (bound_cont N).continuousAt.comp (continuousAt_id.sub continuousAt_const)
  have hzero : boundSeminorm N (φ - φ) = 0 := by simp
  have hn : Tendsto (fun ψ : Test => boundSeminorm N (ψ - φ)) (𝓝 φ) (𝓝 0) := by
    simpa only [ContinuousAt, hzero] using hcont
  filter_upwards [(tendsto_order.mp hn).2 (ε / 2) (by positivity)] with ψ hψ
  change boundSeminorm N (ψ - φ) < ε / 2 at hψ
  change dist (energy ψ) (energy φ) < ε
  unfold energy
  rw [Real.dist_eq, ← (summable_energy ψ).tsum_sub (summable_energy φ)]
  have hsum := ((summable_energy ψ).sub (summable_energy φ)).abs
  have htotal := (bound_summable N (ψ - φ)).add (error_summable N)
  have hh := hsum.tsum_le_tsum (fun m => loss_gap_bound N m ψ φ) htotal
  rw [(bound_summable N (ψ - φ)).tsum_add (error_summable N)] at hh
  change _ ≤ boundSeminorm N (ψ - φ) + ∑' m, errorTerm N m at hh
  have h := norm_tsum_le_tsum_norm
    (f := fun m => weight m * piece m ψ - weight m * piece m φ)
    (by simpa only [Real.norm_eq_abs] using hsum)
  simp only [Real.norm_eq_abs] at h
  linarith [h.trans hh]

private lemma law_continuous : Continuous law :=
  Complex.continuous_ofReal.comp (Real.continuous_exp.comp energy_continuous.neg)

private lemma psd_limit {k : ℕ} {A : ℕ → Matrix (Fin k) (Fin k) ℂ}
    {B : Matrix (Fin k) (Fin k) ℂ} (hA : ∀ n, (A n).PosSemidef)
    (hB : ∀ i j, Tendsto (fun n => A n i j) atTop (𝓝 (B i j))) : B.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · apply Matrix.IsHermitian.ext
    intro i j
    apply tendsto_nhds_unique (Complex.continuous_conj.continuousAt.tendsto.comp (hB j i))
    exact (hB i j).congr (fun n => ((hA n).isHermitian.apply i j).symm)
  · intro v
    have hl : Tendsto (fun n => star v ⬝ᵥ (A n).mulVec v) atTop
        (𝓝 (star v ⬝ᵥ B.mulVec v)) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.row]
      refine tendsto_finsetSum _ fun i _ => ?_
      exact tendsto_const_nhds.mul (tendsto_finsetSum _ fun j _ =>
        (hB i j).mul tendsto_const_nhds)
    exact ge_of_tendsto hl (Eventually.of_forall fun n => (hA n).dotProduct_mulVec_nonneg _)

private def hadPower {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) :
    ℕ → Matrix (Fin k) (Fin k) ℂ
  | 0 => Matrix.of fun _ _ => 1
  | n + 1 => hadPower A n ⊙ A

private lemma hadPower_apply {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) (n : ℕ)
    (i j : Fin k) : hadPower A n i j = A i j ^ n := by
  induction n with
  | zero => simp [hadPower]
  | succ n ih => simp [hadPower, Matrix.hadamard_apply, ih, pow_succ]

private lemma hadPower_psd {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ}
    (hA : A.PosSemidef) (n : ℕ) : (hadPower A n).PosSemidef := by
  induction n with
  | zero =>
    simpa [hadPower, Matrix.vecMulVec] using
      (Matrix.posSemidef_vecMulVec_self_star (fun _ : Fin k => (1 : ℂ)))
  | succ n ih => exact ih.hadamard hA

private lemma psd_exp {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ} (hA : A.PosSemidef) :
    (Matrix.of fun i j => Complex.exp (A i j)).PosSemidef := by
  let S (n : ℕ) : Matrix (Fin k) (Fin k) ℂ :=
    ∑ m ∈ Finset.range n, ((m.factorial : ℝ)⁻¹) • hadPower A m
  apply psd_limit (A := S)
  · intro n
    exact Matrix.posSemidef_sum _ (fun m _ => (hadPower_psd hA m).smul (by positivity))
  · intro i j
    have h := NormedSpace.expSeries_div_hasSum_exp (A i j)
    rw [← Complex.exp_eq_exp_ℂ] at h
    have ht := h.summable.tendsto_sum_tsum_nat
    rw [h.tsum_eq] at ht
    simpa only [S, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, hadPower_apply, Complex.real_smul,
      Complex.ofReal_inv, Complex.ofReal_natCast, div_eq_mul_inv, mul_comm]
      using ht

private lemma psd_integral {k : ℕ} {μ : Measure ℝ} (g : ℝ → Matrix (Fin k) (Fin k) ℂ)
    (hg : ∀ i j, Integrable (fun x => g x i j) μ) (h : ∀ x, (g x).PosSemidef) :
    (Matrix.of fun i j => ∫ x, g x i j ∂μ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · apply Matrix.IsHermitian.ext
    intro i j
    simp only [Matrix.of_apply]
    change (starRingEnd ℂ) (∫ x, g x j i ∂μ) = _
    rw [← integral_conj (f := fun x => g x j i)]
    exact integral_congr_ae (Eventually.of_forall fun x => (h x).isHermitian.apply i j)
  · intro v
    have hterm (i j : Fin k) : Integrable (fun x => star v i * (g x i j * v j)) μ :=
      ((hg i j).mul_const (v j)).const_mul (star v i)
    have hsum :
        (∫ x, star v ⬝ᵥ (g x).mulVec v ∂μ) =
          star v ⬝ᵥ (Matrix.of fun i j => ∫ x, g x i j ∂μ).mulVec v := by
      simp only [dotProduct, Matrix.mulVec, Matrix.row, Matrix.of_apply, Finset.mul_sum]
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hterm i j)]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum _ (fun j _ => hterm i j)]
      simp_rw [integral_const_mul, integral_mul_const]
    rw [← hsum]
    exact integral_nonneg (fun x => (h x).dotProduct_mulVec_nonneg v)

private lemma psd_cos {k : ℕ} (a : Fin k → ℝ) :
    (Matrix.of fun i j => (Real.cos (a i - a j) : ℂ)).PosSemidef := by
  let u : Fin k → ℂ := fun i => (Real.cos (a i) : ℂ)
  let v : Fin k → ℂ := fun i => (Real.sin (a i) : ℂ)
  have h := (Matrix.posSemidef_vecMulVec_self_star u).add
    (Matrix.posSemidef_vecMulVec_self_star v)
  convert h using 1
  ext i j
  change (Real.cos (a i - a j) : ℂ) =
    (Real.cos (a i) : ℂ) * star (Real.cos (a j) : ℂ) +
      (Real.sin (a i) : ℂ) * star (Real.sin (a j) : ℂ)
  simp only [Real.cos_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.star_def, Complex.conj_ofReal]

private lemma law_pd : PositiveDefinite law := by
  intro k φ
  let K : Set ℝ := ⋃ i : Fin k, ⋃ j : Fin k, tsupport ((φ i - φ j : Test) : ℝ → ℝ)
  have hK : IsCompact K := isCompact_iUnion (fun i => isCompact_iUnion
    (fun j => (φ i - φ j).hasCompactSupport))
  have hsub (i j : Fin k) : tsupport ((φ i - φ j : Test) : ℝ → ℝ) ⊆ K :=
    (subset_iUnion (fun j => tsupport ((φ i - φ j : Test) : ℝ → ℝ)) j).trans
      (subset_iUnion (fun i => ⋃ j, tsupport ((φ i - φ j : Test) : ℝ → ℝ)) i)
  let J (m : ℕ) : Matrix (Fin k) (Fin k) ℂ :=
    Matrix.of fun i j => ∫ x in K, ((1 - loss (D m (φ i - φ j) x) : ℝ) : ℂ)
  have hconst : IntegrableOn (fun _ : ℝ => (1 : ℝ)) K := integrableOn_const hK.measure_lt_top.ne
  have hJ (m : ℕ) : (J m).PosSemidef := by
    apply psd_integral (fun x => Matrix.of fun i j => ((1 - loss (D m (φ i - φ j) x) : ℝ) : ℂ))
    · intro i j
      exact (hconst.sub (loss_integrable m (φ i - φ j)).integrableOn).ofReal
    · intro x
      simpa only [loss, sub_sub_cancel, D_sub] using psd_cos (fun i => D m (φ i) x)
  have hJentry (m : ℕ) (i j : Fin k) :
      J m i j = ((volume.real K - piece m (φ i - φ j) : ℝ) : ℂ) := by
    have hz : ∀ x ∉ K, loss (D m (φ i - φ j) x) = 0 := by
      intro x hx
      rw [D_eq_zero _ _ (fun hs => hx (hsub i j hs)), loss_zero]
    simp only [J, Matrix.of_apply, integral_complex_ofReal, Complex.ofReal_inj]
    rw [integral_sub hconst (loss_integrable m _).integrableOn,
      setIntegral_eq_integral_of_forall_compl_eq_zero hz, integral_const]
    simp [measureReal_def, piece]
  let A (n : ℕ) : Matrix (Fin k) (Fin k) ℂ := ∑ m ∈ Finset.range n, weight m • J m
  let C (n : ℕ) : ℝ := ∑ m ∈ Finset.range n, weight m * volume.real K
  let E (n : ℕ) (u : Test) : ℝ := ∑ m ∈ Finset.range n, weight m * piece m u
  have hA (n : ℕ) : (A n).PosSemidef :=
    Matrix.posSemidef_sum _ (fun m _ => (hJ m).smul (weight_pos m).le)
  have hentry (n : ℕ) (i j : Fin k) :
      A n i j = ((C n - E n (φ i - φ j) : ℝ) : ℂ) := by
    simp only [A, Matrix.sum_apply, Matrix.smul_apply, hJentry, Complex.real_smul,
      ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_inj, C, E,
      ← Finset.sum_sub_distrib, mul_sub]
  apply psd_limit (A := fun n => Matrix.of fun i j => ((Real.exp (-E n (φ i - φ j)) : ℝ) : ℂ))
  · intro n
    have hh := (psd_exp (hA n)).smul (Real.exp_nonneg (-C n))
    convert hh using 1
    ext i j
    simp only [Matrix.smul_apply, Matrix.of_apply, hentry, ← Complex.ofReal_exp,
      Complex.real_smul, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    ring
  · intro i j
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (Real.continuous_exp.continuousAt.tendsto.comp
        (summable_energy (φ i - φ j)).tendsto_sum_tsum_nat.neg))

end

end OMA.Mo159641Counterexample

open OMA.Mo159641Counterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159641.main) := by
  intro h
  obtain ⟨n, f, hf, h0, he⟩ := h law law_zero law_continuous law_pd law_stationary law_independent
  obtain ⟨φ, hφ⟩ := obstruction n f hf h0
  have hn := congrArg norm (he φ)
  simp only [law, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), Complex.norm_exp] at hn
  exact hφ.ne (Real.exp_injective hn)
