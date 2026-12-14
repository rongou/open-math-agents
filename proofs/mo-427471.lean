import OMAStatements.S_mo_427471

/-
Crux. Let r_j = (1 / 4) ^ (j + 2) and d_j = r_j ^ 2 for j : ℕ.
Fix a nonnegative smooth real bump b supported in [0, 1] with positive
integral. Fix a smooth real cutoff a supported in [-2, 2] and equal to
one on [-1, 1]. Define g(t) = ∑' j : ℕ, b ((t - r_j) / d_j).
For every m : ℕ and every C : ℝ with 0 ≤ C, there exists j : ℕ such
that, with k = 2 * m + 3, s(t) = (t - r_j) / d_j,
f(t) = a (s(t)) * (s(t)) ^ k, and D h(t) = t * deriv h t,
  C * (∑ l ∈ Finset.range (m + 1),
    Real.sqrt (∫ t : ℝ, ‖iteratedDeriv l f t‖ ^ 2)) <
  ‖∫ t : ℝ, g t * (D^[k] f) t‖.
The rescaled operator is h ↦ (1 + r_j * s) * deriv h s. Its polynomial
iterates on s ^ k have nonnegative coefficients and constant term at
least k.factorial after k steps. This yields the lower bound using just
the jth packet. The crude upper bound on the test norm is a fixed
multiple of d_j ^ (-m), which already suffices for this k.
-/

open scoped ContDiff Manifold SchwartzMap Topology FourierTransform
open Set MeasureTheory Filter
open OMA.S_mo_427471

namespace OMA.Mo427471

noncomputable section

universe u v

private def packetStep (q : ℝ) (p : Polynomial ℝ) : Polynomial ℝ :=
  (1 + Polynomial.C q * Polynomial.X) * p.derivative

private theorem packetStep_coeff_ge {q : ℝ} (hq : 0 ≤ q) {p : Polynomial ℝ}
    (hp : ∀ l, 0 ≤ p.coeff l) (l : ℕ) :
    p.derivative.coeff l ≤ (packetStep q p).coeff l := by
  rw [packetStep, add_mul, one_mul, Polynomial.coeff_add, mul_assoc,
    Polynomial.coeff_C_mul]
  apply le_add_of_nonneg_right
  apply mul_nonneg hq
  cases l with
  | zero => simp
  | succ l =>
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
    exact mul_nonneg (hp _) (by positivity)

private theorem packetIter_coeff_ge {q : ℝ} (hq : 0 ≤ q) {p : Polynomial ℝ}
    (hp : ∀ l, 0 ≤ p.coeff l) (k l : ℕ) :
    ((Polynomial.derivative (R := ℝ))^[k] p).coeff l ≤ ((packetStep q)^[k] p).coeff l := by
  induction k generalizing l with
  | zero => simp
  | succ k ih =>
    have hderiv : ∀ (j : ℕ) (l : ℕ), 0 ≤ ((Polynomial.derivative (R := ℝ))^[j] p).coeff l := by
      intro j
      induction j with
      | zero => simpa
      | succ j hj =>
        intro l
        rw [Function.iterate_succ_apply', Polynomial.coeff_derivative]
        exact mul_nonneg (hj _) (by positivity)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine le_trans ?_ (packetStep_coeff_ge hq (fun j => (hderiv k j).trans (ih j)) l)
    simp only [Polynomial.coeff_derivative]
    exact mul_le_mul_of_nonneg_right (ih _) (by positivity)

private theorem coeff_zero_le_eval {p : Polynomial ℝ} (hp : ∀ l, 0 ≤ p.coeff l)
    {s : ℝ} (hs : 0 ≤ s) : p.coeff 0 ≤ p.eval s := by
  rw [Polynomial.eval_eq_sum_range]
  calc
    p.coeff 0 = p.coeff 0 * s ^ 0 := by simp
    _ ≤ _ := Finset.single_le_sum
      (fun l _ => mul_nonneg (hp l) (pow_nonneg hs l)) (Finset.mem_range.mpr (Nat.zero_lt_succ _))

private def normalizedEuler (q : ℝ) (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  (1 + q * s) * deriv f s

private theorem normalizedEuler_iter_eval (q : ℝ) (k : ℕ) (p : Polynomial ℝ) :
    (normalizedEuler q)^[k] (fun s => p.eval s) =
       fun s => (((packetStep q)^[k] p).eval s) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    funext s
    simp [normalizedEuler, packetStep, Polynomial.deriv]

private theorem normalizedEuler_pow_ge {q s : ℝ} (hq : 0 ≤ q) (hs : 0 ≤ s) (k : ℕ) :
    (k.factorial : ℝ) ≤ (normalizedEuler q)^[k] (fun t => t ^ k) s := by
  let p : Polynomial ℝ := Polynomial.X ^ k
  have hp : ∀ l, 0 ≤ p.coeff l := by
    intro l
    simp only [p, Polynomial.coeff_X_pow]
    split <;> positivity
  have hd : (Polynomial.derivative (R := ℝ))^[k] p = Polynomial.C (k.factorial : ℝ) := by
    simp [p, Polynomial.iterate_derivative_X_pow_eq_C_mul, Nat.descFactorial_self]
  have hcoeff := packetIter_coeff_ge hq hp k
  have hnonneg : ∀ l, 0 ≤ ((packetStep q)^[k] p).coeff l := by
    intro l
    have h := hcoeff l
    rw [hd] at h
    exact le_trans (by simp only [Polynomial.coeff_C]; split <;> positivity) h
  have hfun : (fun t : ℝ => t ^ k) = (fun t => p.eval t) := by
    funext t
    simp [p]
  rw [hfun, normalizedEuler_iter_eval]
  have hzero : (k.factorial : ℝ) ≤ ((packetStep q)^[k] p).coeff 0 := by
    simpa [hd] using hcoeff 0
  exact hzero.trans (coeff_zero_le_eval hnonneg hs)

private def euler (f : ℝ → ℝ) (t : ℝ) : ℝ := t * deriv f t

private theorem euler_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (euler f) := by
  have h : ContDiff ℝ (∞ + 1) f := by simpa using hf
  exact contDiff_id.mul h.deriv' 

private theorem normalizedEuler_contDiff (q : ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (normalizedEuler q f) := by
  have h : ContDiff ℝ (∞ + 1) f := by simpa using hf
  exact (contDiff_const.add (contDiff_const.mul contDiff_id)).mul h.deriv' 

private theorem euler_tsupport (k : ℕ) (f : ℝ → ℝ) :
    tsupport (euler^[k] f) ⊆ tsupport f := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact Subset.trans
      (tsupport_mul_subset_right (f := fun t : ℝ => t) (g := deriv (euler^[k] f)))
      (Subset.trans tsupport_deriv_subset ih)

private theorem normalizedEuler_congr (q : ℝ) (k : ℕ) {f g : ℝ → ℝ} {s : ℝ}
    (h : f =ᶠ[𝓝 s] g) :
    (normalizedEuler q)^[k] f =ᶠ[𝓝 s] (normalizedEuler q)^[k] g := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    filter_upwards [ih.deriv] with t ht
    simp only [normalizedEuler, ht]

private def rescale (r d : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := f ((t - r) / d)

private theorem euler_rescale {r d : ℝ} (hr : r ≠ 0) (hd : d ≠ 0) (k : ℕ)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    euler^[k] (rescale r d f) =
      fun t => (r / d) ^ k * rescale r d ((normalizedEuler (d / r))^[k] f) t := by
  have hfn : ∀ j : ℕ, ContDiff ℝ ∞ ((normalizedEuler (d / r))^[j] f) := by
    intro j
    induction j with
    | zero => exact hf
    | succ j hj =>
      rw [Function.iterate_succ_apply']
      exact normalizedEuler_contDiff _ hj
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    funext t
    let F := (normalizedEuler (d / r))^[k] f
    have hF : DifferentiableAt ℝ F ((t - r) / d) := (hfn k).differentiable (by simp) _
    have hs : HasDerivAt (fun x : ℝ => (x - r) / d) (1 / d) t :=
      ((hasDerivAt_id t).sub_const r).div_const d
    have h := ((hF.hasDerivAt.comp t hs).const_mul ((r / d) ^ k)).deriv
    change t * deriv (fun x => (r / d) ^ k * F ((x - r) / d)) t =
      (r / d) ^ (k + 1) * ((1 + d / r * ((t - r) / d)) * deriv F ((t - r) / d))
    simp only [Function.comp_apply] at h
    rw [h, pow_succ]
    have hid : r / d * (1 + d / r * ((t - r) / d)) = t / d := by
      field_simp
      <;> ring
    calc
      _ = (r / d) ^ k * (t / d) * deriv F ((t - r) / d) := by ring
      _ = _ := by rw [← hid]; ring

private def radius (j : ℕ) : ℝ := (1 / 4 : ℝ) ^ (j + 2)

private def width (j : ℕ) : ℝ := radius j ^ 2

private theorem radius_pos (j : ℕ) : 0 < radius j := by
  unfold radius
  positivity

private theorem width_pos (j : ℕ) : 0 < width j := by
  exact sq_pos_of_pos (radius_pos j)

private theorem radius_le (j : ℕ) : radius j ≤ 1 / 16 := by
  calc
    radius j ≤ (1 / 4 : ℝ) ^ (2 : ℕ) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = _ := by norm_num

private theorem radius_tendsto : Tendsto radius atTop (𝓝 0) := by
  convert (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num)
      (by norm_num)).comp (tendsto_add_atTop_nat 2) using 1
  funext j
  simp [radius, Nat.add_comm]

private def band (j : ℕ) : Set ℝ := Icc (radius j / 2) (3 * radius j / 2)

private theorem mem_bands_eq {j l : ℕ} {t : ℝ} (hj : t ∈ band j) (hl : t ∈ band l) :
    j = l := by
  have impossible (a b : ℕ) (hab : a < b) (ha : t ∈ band a) (hb : t ∈ band b) : False := by
    have h : radius b ≤ radius a / 4 := by
      calc
        radius b ≤ (1 / 4 : ℝ) ^ ((a + 2) + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = _ := by rw [pow_succ]; unfold radius; ring
    exact (by linarith [ha.1, hb.2, radius_pos a] : False)
  rcases lt_trichotomy j l with h | h | h
  · exact (impossible j l h hj hl).elim
  · exact h
  · exact (impossible l j h hl hj).elim

private theorem band_small {j : ℕ} {t : ℝ} (ht : t ∈ band j) : |t| < 1 := by
  have ht0 : 0 ≤ t := by linarith [ht.1, radius_pos j]
  rw [abs_of_nonneg ht0]
  linarith [ht.2, radius_le j]

private theorem rescale_tsupport_subset (j : ℕ) {f : ℝ → ℝ}
    (hf : tsupport f ⊆ Icc (-2 : ℝ) 2) :
    tsupport (rescale (radius j) (width j) f) ⊆ band j := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  have hs := hf (subset_tsupport _ (show (t - radius j) / width j ∈ Function.support f from ht))
  have h₁ := (le_div_iff₀ (width_pos j)).mp hs.1
  have h₂ := (div_le_iff₀ (width_pos j)).mp hs.2
  have h₃ : width j ≤ radius j / 4 := by
    unfold width
    nlinarith [mul_nonneg (radius_pos j).le (show 0 ≤ 1 / 4 - radius j by
      linarith [radius_le j])]
  exact ⟨by linarith, by linarith⟩

private def bump : ContDiffBump (1 / 2 : ℝ) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def cutoff : ContDiffBump (0 : ℝ) where
  rIn := 3 / 2
  rOut := 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private theorem bump_tsupport : tsupport (bump : ℝ → ℝ) = Icc (0 : ℝ) 1 := by
  rw [bump.tsupport_eq, Real.closedBall_eq_Icc]
  norm_num [bump]

private theorem cutoff_tsupport : tsupport (cutoff : ℝ → ℝ) = Icc (-2 : ℝ) 2 := by
  rw [cutoff.tsupport_eq, Real.closedBall_eq_Icc]
  norm_num [cutoff]

private def packet (j : ℕ) : ℝ → ℝ := rescale (radius j) (width j) bump

private theorem packet_tsupport (j : ℕ) : tsupport (packet j) ⊆ band j :=
  rescale_tsupport_subset j (bump_tsupport ▸ fun _ h => ⟨by linarith [h.1], by linarith [h.2]⟩)

private theorem packet_contDiff (j : ℕ) : ContDiff ℝ ∞ (packet j) :=
  bump.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

private theorem packet_zero {j : ℕ} {t : ℝ} (ht : t ∉ band j) : packet j t = 0 :=
  Function.notMem_support.mp (fun h => ht (packet_tsupport j (subset_tsupport _ h)))

private def packetDensity (t : ℝ) : ℝ := ∑' j : ℕ, packet j t

private theorem packetDensity_eq {j : ℕ} {t : ℝ} (ht : t ∈ band j) :
    packetDensity t = packet j t := by
  exact tsum_eq_single j (fun l hl => packet_zero (fun h => hl (mem_bands_eq h ht)))

private theorem packetDensity_zero {t : ℝ} (ht : ∀ j, t ∉ band j) : packetDensity t = 0 := by
  simp [packetDensity, packet_zero (ht _)]

private theorem packetDensity_norm_le (t : ℝ) : ‖packetDensity t‖ ≤ 1 := by
  by_cases h : ∃ j, t ∈ band j
  · obtain ⟨j, hj⟩ := h
    rw [packetDensity_eq hj]
    change ‖bump _‖ ≤ 1
    rw [Real.norm_of_nonneg bump.nonneg]
    exact bump.le_one
  · rw [packetDensity_zero (not_exists.mp h), norm_zero]
    norm_num

private theorem packetDensity_support {t : ℝ} (ht : 1 ≤ |t|) : packetDensity t = 0 :=
  packetDensity_zero (fun _ h => (band_small h).not_ge ht)

private theorem packetDensity_measurable : Measurable packetDensity :=
  Measurable.tsum (fun j => (packet_contDiff j).continuous.measurable)

private theorem packetDensity_contDiffAt {t : ℝ} (ht : t ≠ 0) :
    ContDiffAt ℝ ∞ packetDensity t := by
  have h₀ := abs_pos.mpr ht
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (radius_tendsto.eventually (gt_mem_nhds (show (0 : ℝ) < |t| / 4 by positivity)))
  have hmem : ∀ᶠ s : ℝ in 𝓝 t, |t| / 2 < |s| :=
    (isOpen_lt continuous_const continuous_abs).mem_nhds (by dsimp; linarith)
  have heq : packetDensity =ᶠ[𝓝 t] fun s => ∑ j ∈ Finset.range N, packet j s := by
    filter_upwards [hmem] with s hs
    exact tsum_eq_sum fun j hj => by
      apply packet_zero
      intro hjs
      have hs₀ : 0 ≤ s := by linarith [hjs.1, radius_pos j]
      rw [abs_of_nonneg hs₀] at hs
      have hsmall := hN j (Nat.le_of_not_gt (fun h => hj (Finset.mem_range.mpr h)))
      change radius j < |t| / 4 at hsmall
      linarith [hjs.2]
  exact (ContDiff.sum (fun j _ => packet_contDiff j)).contDiffAt.congr_of_eventuallyEq heq

private theorem integral_rescale (r : ℝ) {d : ℝ} (hd : 0 < d) (f : ℝ → ℝ) :
    (∫ t, rescale r d f t) = d * ∫ t, f t := by
  simp only [rescale, div_eq_inv_mul]
  rw [integral_sub_right_eq_self (fun x => f (d⁻¹ * x)),
    Measure.integral_comp_inv_mul_left, abs_of_pos hd, smul_eq_mul]

private def profile (k : ℕ) (s : ℝ) : ℝ := cutoff s * s ^ k

private theorem profile_contDiff (k : ℕ) : ContDiff ℝ ∞ (profile k) :=
  cutoff.contDiff.mul (contDiff_id.pow k)

private theorem profile_tsupport (k : ℕ) : tsupport (profile k) ⊆ Icc (-2 : ℝ) 2 :=
  cutoff_tsupport ▸ tsupport_mul_subset_left

private def scalarTest (j k : ℕ) := rescale (radius j) (width j) (profile k)

private theorem scalarTest_contDiff (j k : ℕ) : ContDiff ℝ ∞ (scalarTest j k) :=
  (profile_contDiff k).comp ((contDiff_id.sub contDiff_const).div_const _)

private theorem scalarTest_tsupport (j k : ℕ) : tsupport (scalarTest j k) ⊆ band j :=
  rescale_tsupport_subset j (profile_tsupport k)

private theorem euler_iter_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    ContDiff ℝ ∞ (euler^[k] f) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact euler_contDiff ih

private theorem lower_on_packet (j k : ℕ) {t : ℝ} (ht : packet j t ≠ 0) :
    (radius j / width j) ^ k * (k.factorial : ℝ) ≤ euler^[k] (scalarTest j k) t := by
  let s := (t - radius j) / width j
  have hs : s ∈ Icc (0 : ℝ) 1 := by
    rw [← bump_tsupport]
    exact subset_tsupport _ ht
  have hs' : s ∈ Metric.ball (0 : ℝ) cutoff.rIn := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    change s < (3 : ℝ) / 2
    linarith [hs.2]
  have hcut : profile k =ᶠ[𝓝 s] fun x => x ^ k := by
    filter_upwards [cutoff.eventuallyEq_one_of_mem_ball hs'] with x hx
    simp [profile, hx]
  have hEq := (normalizedEuler_congr (width j / radius j) k hcut).eq_of_nhds
  rw [scalarTest, euler_rescale (radius_pos j).ne' (width_pos j).ne' k (profile_contDiff k)]
  change _ ≤ (radius j / width j) ^ k * (normalizedEuler (width j / radius j))^[k] (profile k) s
  rw [hEq]
  exact mul_le_mul_of_nonneg_left
    (normalizedEuler_pow_ge (div_nonneg (width_pos j).le (radius_pos j).le) hs.1 k)
    (pow_nonneg (div_nonneg (radius_pos j).le (width_pos j).le) _)

private theorem bump_integral_pos : 0 < ∫ t, bump t := by
  refine bump.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (x := 1 / 2) bump.hasCompactSupport (fun t => bump.nonneg) ?_
  rw [bump.one_of_mem_closedBall (Metric.mem_closedBall_self (le_of_lt bump.rIn_pos))]
  norm_num

private theorem packet_integral_lower (j k : ℕ) :
    width j * (radius j / width j) ^ k * (k.factorial : ℝ) * (∫ t, bump t) ≤
      ‖∫ t, packetDensity t * euler^[k] (scalarTest j k) t‖ := by
  let A := (radius j / width j) ^ k * (k.factorial : ℝ)
  let D := euler^[k] (scalarTest j k)
  have hD := euler_tsupport k (scalarTest j k)
  have hzero : ∀ t ∉ band j, D t = 0 := fun t ht =>
    Function.notMem_support.mp (fun ht' => ht (scalarTest_tsupport j k (hD (subset_tsupport _ ht'))))
  have hEq : (fun t => packetDensity t * D t) = fun t => packet j t * D t := by
    funext t
    by_cases ht : t ∈ band j
    · rw [packetDensity_eq ht]
    · rw [hzero t ht, mul_zero, mul_zero]
  have hpacket : Integrable (packet j) :=
    (packet_contDiff j).continuous.integrable_of_hasCompactSupport
      (isCompact_Icc.of_isClosed_subset isClosed_closure (packet_tsupport j))
  have hcont : Continuous (fun t => packet j t * D t) :=
    (packet_contDiff j).continuous.mul (euler_iter_contDiff (scalarTest_contDiff j k) k).continuous
  have hpd : Integrable (fun t => packet j t * D t) :=
    hcont.integrable_of_hasCompactSupport
      (isCompact_Icc.of_isClosed_subset isClosed_closure
        (Subset.trans tsupport_mul_subset_left (packet_tsupport j)))
  have hmono : (∫ t, A * packet j t) ≤ ∫ t, packet j t * D t := by
    apply integral_mono (hpacket.const_mul A) hpd
    intro t
    by_cases ht : packet j t = 0
    · simp [ht]
    · change A * packet j t ≤ packet j t * D t
      rw [mul_comm A]
      exact mul_le_mul_of_nonneg_left (lower_on_packet j k ht) bump.nonneg
  rw [integral_const_mul, packet, integral_rescale _ (width_pos j)] at hmono
  rw [hEq]
  calc
    _ = A * (width j * ∫ t, bump t) := by unfold A; ring
    _ ≤ _ := hmono.trans (le_abs_self _)

private def scalarSobolev (m : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ l ∈ Finset.range (m + 1), Real.sqrt (∫ t, ‖iteratedDeriv l f t‖ ^ 2)

private theorem scalarSobolev_nonneg (m : ℕ) (f : ℝ → ℝ) : 0 ≤ scalarSobolev m f :=
  Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _)

private theorem rescale_iteratedDeriv (r d : ℝ) (l : ℕ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) :
    iteratedDeriv l (rescale r d f) =
      fun t => d⁻¹ ^ l * iteratedDeriv l f ((t - r) / d) := by
  change iteratedDeriv l (fun t => f ((t - r) / d)) = _
  simp only [div_eq_inv_mul]
  rw [iteratedDeriv_comp_sub_const (f := fun x => f (d⁻¹ * x)),
    iteratedDeriv_comp_const_mul (hf.of_le (by exact_mod_cast le_top))]

private theorem scalarSobolev_rescale_le (r : ℝ) {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1)
    (m : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    scalarSobolev m (rescale r d f) ≤ (d⁻¹) ^ m * scalarSobolev m f := by
  have hpow (l : ℕ) : 0 ≤ d⁻¹ ^ l := pow_nonneg (inv_nonneg.mpr hd.le) _
  unfold scalarSobolev
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro l hl
  have hlm : l ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
  let g : ℝ → ℝ := fun t => ‖iteratedDeriv l f t‖ ^ 2
  have hEq : (fun t => ‖iteratedDeriv l (rescale r d f) t‖ ^ 2) =
      fun t => (d⁻¹ ^ l) ^ 2 * rescale r d g t := by
    rw [rescale_iteratedDeriv r d l hf]
    funext t
    simp only [norm_mul, Real.norm_of_nonneg (hpow l), mul_pow, rescale, g]
  rw [hEq, integral_const_mul, integral_rescale _ hd, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (hpow l), Real.sqrt_mul hd.le]
  change d⁻¹ ^ l * (Real.sqrt d * Real.sqrt (∫ t, g t)) ≤ _
  have hs : Real.sqrt d ≤ 1 := by simpa using Real.sqrt_le_sqrt hd'
  have hp : d⁻¹ ^ l ≤ d⁻¹ ^ m := pow_le_pow_right₀ ((one_le_inv₀ hd).mpr hd') hlm
  exact mul_le_mul hp
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (∫ t, g t)))
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (hpow m)

private theorem scalar_crux (m : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ j : ℕ, C * scalarSobolev m (scalarTest j (2 * m + 3)) <
      ‖∫ t, packetDensity t * euler^[2 * m + 3] (scalarTest j (2 * m + 3)) t‖ := by
  let k := 2 * m + 3
  let A := (k.factorial : ℝ) * (∫ t, bump t)
  let B := C * scalarSobolev m (profile k)
  have hA : 0 < A := mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) bump_integral_pos
  have hB : 0 ≤ B := mul_nonneg hC (scalarSobolev_nonneg _ _)
  have hBA : 0 < A / (B + 1) := div_pos hA (by positivity)
  obtain ⟨j, hj⟩ := (radius_tendsto.eventually (gt_mem_nhds hBA)).exists
  change radius j < A / (B + 1) at hj
  have hr := radius_pos j
  have hd := width_pos j
  have hd' : width j ≤ 1 := by
    unfold width
    nlinarith [radius_le j, mul_nonneg hr.le (show 0 ≤ 1 - radius j by linarith [radius_le j])]
  have hinv : radius j / width j = (radius j)⁻¹ := by
    unfold width
    field_simp
    <;> ring
  have hpow : (width j)⁻¹ ^ m = (radius j)⁻¹ ^ (2 * m) := by
    rw [width, ← inv_pow, pow_mul]
  have hmult : width j * (radius j / width j) ^ k = (radius j)⁻¹ ^ (2 * m) * (radius j)⁻¹ := by
    rw [hinv, show k = 2 * m + 1 + 2 by rfl, pow_add,
      pow_succ, width]
    field_simp [hr.ne']
    <;> ring
  have hcross : B < (radius j)⁻¹ * A := by
    have hh := (lt_div_iff₀ (by positivity : 0 < B + 1)).mp hj
    have hh' : B * radius j < A := by nlinarith
    rw [inv_mul_eq_div]
    exact (lt_div_iff₀ hr).mpr hh'
  refine ⟨j, ?_⟩
  calc
    _ ≤ C * ((width j)⁻¹ ^ m * scalarSobolev m (profile k)) :=
      mul_le_mul_of_nonneg_left (scalarSobolev_rescale_le _ hd hd' _ (profile_contDiff k)) hC
    _ = (radius j)⁻¹ ^ (2 * m) * B := by rw [hpow]; unfold B; ring
    _ < (radius j)⁻¹ ^ (2 * m) * ((radius j)⁻¹ * A) :=
      mul_lt_mul_of_pos_left hcross (pow_pos (inv_pos.mpr hr) _)
    _ = width j * (radius j / width j) ^ k * (k.factorial : ℝ) * (∫ t, bump t) := by
      rw [hmult]
      unfold A
      ring
    _ ≤ _ := packet_integral_lower j k

private abbrev BaseCircle := Metric.sphere (0 : Coord 2) 1

local instance : Fact (Module.finrank ℝ (Coord 2) = 1 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

private def baseNorth : BaseCircle :=
  ⟨EuclideanSpace.single 0 1, by simp [Metric.mem_sphere]⟩

private def baseChartA : OpenPartialHomeomorph BaseCircle (Coord 1) :=
  stereographic' 1 baseNorth

private theorem baseChartA_target : baseChartA.target = Set.univ :=
  stereographic'_target baseNorth

private theorem baseChartA_source : baseChartA.source = {baseNorth}ᶜ :=
  stereographic'_source baseNorth

private def baseOrigin : BaseCircle := baseChartA.symm 0

private theorem baseChartA_symm_mem (z : Coord 1) : baseChartA.symm z ∈ baseChartA.source :=
  baseChartA.map_target (by rw [baseChartA_target]; exact mem_univ z)

private theorem baseChartA_symm_apply (z : Coord 1) : baseChartA (baseChartA.symm z) = z :=
  baseChartA.right_inv (by rw [baseChartA_target]; exact mem_univ z)

private theorem baseOrigin_ne : baseOrigin ≠ baseNorth := by
  have h := baseChartA_symm_mem 0
  simpa [baseChartA_source, baseOrigin] using h

private def basePatch : Set BaseCircle :=
  baseChartA.symm '' Metric.closedBall (0 : Coord 1) 1

private theorem basePatch_closed : IsClosed basePatch := by
  apply IsCompact.isClosed
  apply (isCompact_closedBall _ _).image_of_continuousOn
  exact baseChartA.continuousOn_symm.mono (by rw [baseChartA_target]; exact subset_univ _)

private theorem baseNorth_not_mem_patch : baseNorth ∉ basePatch := by
  rintro ⟨z, hz, e⟩
  have h : baseNorth ∈ baseChartA.source := e ▸ baseChartA_symm_mem z
  simpa [baseChartA_source] using h

private def baseChartB : OpenPartialHomeomorph BaseCircle (Coord 1) :=
  (stereographic' 1 baseOrigin).restr basePatchᶜ

private theorem baseChartB_source : baseChartB.source = {baseOrigin}ᶜ ∩ basePatchᶜ := by
  simp [baseChartB, OpenPartialHomeomorph.restr_source, basePatch_closed.isOpen_compl.interior_eq]

private theorem baseNorth_mem_chartB : baseNorth ∈ baseChartB.source := by
  rw [baseChartB_source]
  exact ⟨baseOrigin_ne.symm, baseNorth_not_mem_patch⟩

private abbrev circGroupoid := contDiffGroupoid ∞ (Model 1)

private theorem baseChartA_max : baseChartA ∈ circGroupoid.maximalAtlas BaseCircle := by
  apply circGroupoid.subset_maximalAtlas
  exact ⟨baseNorth, rfl⟩

private theorem baseChartB_max : baseChartB ∈ circGroupoid.maximalAtlas BaseCircle := by
  apply restr_mem_maximalAtlas circGroupoid ?_ basePatch_closed.isOpen_compl
  apply circGroupoid.subset_maximalAtlas
  exact ⟨baseOrigin, rfl⟩

private abbrev Circle := ULift.{u} BaseCircle

private def forgetLift : Circle.{u} ≃ₜ BaseCircle := Homeomorph.ulift

local instance : SecondCountableTopology Circle.{u} :=
  forgetLift.{u}.secondCountableTopology

private def liftChart (e : OpenPartialHomeomorph BaseCircle (Coord 1)) :
    OpenPartialHomeomorph Circle.{u} (Coord 1) :=
  forgetLift.{u}.transOpenPartialHomeomorph e

private def north : Circle.{u} := ⟨baseNorth⟩

private def chartA : OpenPartialHomeomorph Circle.{u} (Coord 1) := liftChart baseChartA

private def origin : Circle.{u} := chartA.symm 0

private def circlePatch : Set Circle.{u} := forgetLift ⁻¹' basePatch

private def chartB : OpenPartialHomeomorph Circle.{u} (Coord 1) := liftChart baseChartB

private theorem chartA_target : chartA.{u}.target = Set.univ :=
  baseChartA_target

private theorem chartA_source : chartA.{u}.source = {north.{u}}ᶜ := by
  change forgetLift.{u} ⁻¹' baseChartA.source = _
  rw [baseChartA_source]
  ext x
  cases x
  simp [forgetLift, Homeomorph.ulift, north]

private theorem chartB_source : chartB.{u}.source = {origin.{u}}ᶜ ∩ circlePatch.{u}ᶜ := by
  change forgetLift.{u} ⁻¹' baseChartB.source = _
  rw [baseChartB_source]
  ext x
  cases x
  simp [forgetLift, Homeomorph.ulift, circlePatch,
    show origin.{u} = ULift.up baseOrigin from rfl]

private theorem chartA_symm_mem (z : Coord 1) : chartA.{u}.symm z ∈ chartA.{u}.source :=
  chartA.map_target (by rw [chartA_target]; exact mem_univ z)

private theorem chartA_symm_apply (z : Coord 1) : chartA.{u} (chartA.{u}.symm z) = z :=
  chartA.right_inv (by rw [chartA_target]; exact mem_univ z)

private theorem origin_ne : origin.{u} ≠ north.{u} := by
  have h := chartA_symm_mem.{u} 0
  simpa [chartA_source, origin] using h

private theorem circlePatch_closed : IsClosed circlePatch.{u} :=
  basePatch_closed.preimage forgetLift.continuous

private theorem circlePatch_image :
    circlePatch.{u} = chartA.{u}.symm '' Metric.closedBall (0 : Coord 1) 1 := by
  ext x
  constructor
  · rintro ⟨z, hz, he⟩
    refine ⟨z, hz, ?_⟩
    cases x
    exact congrArg ULift.up he
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, rfl⟩

private theorem north_mem_chartB : north.{u} ∈ chartB.{u}.source :=
  baseNorth_mem_chartB

private theorem liftChart_transition (e e' : OpenPartialHomeomorph BaseCircle (Coord 1)) :
    (liftChart.{u} e).symm ≫ₕ liftChart.{u} e' = e.symm ≫ₕ e' := by
  simp only [liftChart, Homeomorph.transOpenPartialHomeomorph_eq_trans,
    OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
    ← Homeomorph.symm_toOpenPartialHomeomorph, OpenPartialHomeomorph.trans_assoc]
  rw [← OpenPartialHomeomorph.trans_assoc (forgetLift.{u}.symm.toOpenPartialHomeomorph)
    (forgetLift.{u}.toOpenPartialHomeomorph),
    ← Homeomorph.trans_toOpenPartialHomeomorph, Homeomorph.symm_trans_self,
    Homeomorph.refl_toOpenPartialHomeomorph, OpenPartialHomeomorph.refl_trans]

private theorem charts_compatible {φ ψ : OpenPartialHomeomorph Circle.{u} (Coord 1)}
    (hφ : φ = chartA ∨ φ = chartB) (hψ : ψ = chartA ∨ ψ = chartB) :
    φ.symm ≫ₕ ψ ∈ circGroupoid := by
  have hmem : ∀ e : OpenPartialHomeomorph Circle.{u} (Coord 1),
      e = chartA ∨ e = chartB →
      ∃ f ∈ circGroupoid.maximalAtlas BaseCircle, e = liftChart f := by
    rintro _ (rfl | rfl)
    · exact ⟨baseChartA, baseChartA_max, rfl⟩
    · exact ⟨baseChartB, baseChartB_max, rfl⟩
  obtain ⟨e, he, rfl⟩ := hmem φ hφ
  obtain ⟨e', he', rfl⟩ := hmem ψ hψ
  rw [liftChart_transition]
  exact circGroupoid.compatible_of_mem_maximalAtlas he he'

private noncomputable def circleCharts : ChartedSpace (Coord 1) Circle.{u} where
  atlas := {φ | φ = chartA.{u} ∨ φ = chartB.{u}}
  chartAt x := if x = north.{u} then chartB.{u} else chartA.{u}
  mem_chart_source x := by
    by_cases h : x = north.{u}
    · simpa [h] using north_mem_chartB
    · simp [h, chartA_source]
  chart_mem_atlas x := by
    by_cases h : x = north.{u} <;> simp [h]

local instance (priority := high) : ChartedSpace (Coord 1) Circle.{u} := circleCharts

local instance : IsManifold (Model 1) ∞ Circle.{u} where
  compatible := charts_compatible

private theorem circle_chartAt (x : Circle.{u}) :
    chartAt (Coord 1) x = if x = north.{u} then chartB.{u} else chartA.{u} := rfl

private theorem chartA_ext {x : Circle.{u}} (hx : x ≠ north.{u}) :
    extChartAt (Model 1) x = chartA.{u}.toPartialEquiv := by
  simp [extChartAt, circle_chartAt, hx, OpenPartialHomeomorph.extend, Model,
    ModelWithCorners.toPartialEquiv]

private abbrev Point := PUnit.{v+1}

local instance : Unique (Coord 0) := ⟨⟨0⟩, fun x => Subsingleton.elim x 0⟩

local instance : ChartedSpace (Coord 0) Point.{v} := ChartedSpace.ofDiscreteTopology

local instance : IsManifold (Model 0) ∞ Point.{v} := IsManifold.of_discreteTopology _

private def embedPoint : Point.{v} → Circle.{u} := fun _ => origin.{u}

private theorem embedPoint_smooth : Manifold.IsSmoothEmbedding (Model 0) (Model 1) ∞ embedPoint.{u,v} := by
  refine ⟨?_, Topology.IsEmbedding.of_subsingleton _⟩
  refine ⟨Coord 1, inferInstance, inferInstance, ?_⟩
  intro z
  let e := ContinuousLinearEquiv.uniqueProd ℝ (Coord 1) (Coord 0)
  refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt continuousAt_const e
    (chartAt (Coord 0) z) chartA.{u} (mem_chart_source _ _) (chartA_symm_mem 0)
    (IsManifold.chart_mem_maximalAtlas _) ?_ ?_
  · exact IsManifold.subset_maximalAtlas (by exact Or.inl rfl)
  · intro t ht
    change chartA.{u} (chartA.{u}.symm 0) = 0
    exact chartA_symm_apply 0

private def scalarCoord : Coord 1 ≃ₗᵢ[ℝ] ℝ where
  toLinearEquiv := (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).toLinearEquiv
  norm_map' x := by
    change ‖x.ofLp default‖ = ‖x‖
    rw [PiLp.norm_eq_of_L2, Fintype.sum_unique, Real.sqrt_sq_eq_abs, Real.norm_eq_abs,
      abs_abs]

private theorem scalarCoord_integral (f : ℝ → ℝ) :
    (∫ z : Coord 1, f (scalarCoord z)) = ∫ t : ℝ, f t :=
  scalarCoord.measurePreserving.integral_comp
    scalarCoord.toHomeomorph.toMeasurableEquiv.measurableEmbedding f

private abbrev param : Coord 1 → Circle.{u} := chartA.{u}.symm

private theorem chartA_max_new :
    chartA.{u} ∈ IsManifold.maximalAtlas (Model 1) ∞ Circle.{u} :=
  IsManifold.subset_maximalAtlas (by exact Or.inl rfl)

private theorem param_smooth : ContMDiff (Model 1) (Model 1) ∞ param.{u} := by
  rw [← contMDiffOn_univ, ← chartA_target]
  exact contMDiffOn_symm_of_mem_maximalAtlas chartA_max_new

private theorem param_continuous : Continuous param.{u} := param_smooth.continuous

private def coeff (z : Coord 1) : ℝ := packetDensity (scalarCoord z)

private theorem coeff_measurable : Measurable coeff :=
  packetDensity_measurable.comp scalarCoord.continuous.measurable

private theorem coeff_norm_le (z : Coord 1) : ‖coeff z‖ ≤ 1 :=
  packetDensity_norm_le _

private theorem coeff_zero {z : Coord 1} (hz : z ∉ Metric.closedBall (0 : Coord 1) 1) :
    coeff z = 0 := by
  apply packetDensity_support
  rw [← Real.norm_eq_abs, scalarCoord.norm_map]
  simpa [Metric.mem_closedBall, dist_zero_right] using le_of_lt (not_le.mp
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hz : ¬ ‖z‖ ≤ 1))

private theorem memLp_compact_of_bound {f : Coord 1 → ℝ} (hf : Measurable f) (p : ENNReal)
    {s : Set (Coord 1)} (hs : IsCompact s) (hz : ∀ z ∉ s, f z = 0)
    (C : ℝ) (hb : ∀ z, ‖f z‖ ≤ C) : MemLp f p volume := by
  haveI : IsFiniteMeasure ((volume : Measure (Coord 1)).restrict s) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hs.measure_lt_top (μ := volume)⟩
  have h : MemLp f p (volume.restrict s) :=
    MemLp.of_bound hf.aestronglyMeasurable C (Eventually.of_forall hb)
  have he : s.indicator f = f := by
    ext z
    by_cases hz' : z ∈ s
    · simp [hz']
    · simp [hz', hz z hz']
  simpa only [he] using (memLp_indicator_iff_restrict hs.measurableSet).2 h

private theorem coeff_mul_memLp {f : Coord 1 → ℝ} (hf : Continuous f) (p : ENNReal) :
    MemLp (fun z => coeff z * f z) p volume := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Coord 1) 1).exists_bound_of_continuousOn
    hf.continuousOn
  refine memLp_compact_of_bound (coeff_measurable.mul hf.measurable) p
    (isCompact_closedBall (0 : Coord 1) 1) (fun z hz => by simp [coeff_zero hz]) (max C 0) ?_
  intro z
  by_cases hz : z ∈ Metric.closedBall (0 : Coord 1) 1
  · rw [Pi.mul_apply, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (coeff_norm_le z)).trans
      ((hC z hz).trans (le_max_left _ _))
  · simpa [coeff_zero hz] using le_max_right C 0

private theorem pairing_integrable (φ : Test 1 Circle.{u}) :
    Integrable (fun z => coeff z * φ (param.{u} z)) :=
  memLp_one_iff_integrable.mp
    (coeff_mul_memLp (φ.contMDiff.continuous.comp param_continuous) 1)

private def densityMap : Test 1 Circle.{u} →ₗ[ℝ] ℂ where
  toFun φ := ((∫ z, coeff z * φ (param.{u} z) : ℝ) : ℂ)
  map_add' φ ψ := by
    change (↑(∫ z, coeff z * (φ (param.{u} z) + ψ (param.{u} z))) : ℂ) = _
    simp only [mul_add, integral_add (pairing_integrable φ) (pairing_integrable ψ),
      Complex.ofReal_add]
  map_smul' c φ := by
    change (↑(∫ z, coeff z * (c * φ (param.{u} z))) : ℂ) = c • (↑(∫ z, coeff z * φ (param.{u} z)) : ℂ)
    simp only [mul_left_comm (coeff _) c, integral_const_mul, Complex.ofReal_mul,
      Complex.real_smul]

private theorem cutoff_north_zero (χ : ChartCutoff (n := 1) north.{u})
    {z : Coord 1} (hz : z ∈ Metric.closedBall (0 : Coord 1) 1) : χ.val (param.{u} z) = 0 := by
  apply Function.notMem_support.mp
  intro h
  have h' := χ.property (subset_tsupport _ h)
  rw [circle_chartAt, if_pos rfl, chartB_source] at h'
  exact h'.2 ⟨z, hz, rfl⟩

private theorem pairing_north (χ : ChartCutoff (n := 1) north.{u})
    {f : Coord 1 → ℝ} (hf : ContDiff ℝ ∞ f) :
    densityMap (chartTest north.{u} χ f hf) = 0 := by
  change (↑(∫ z, coeff z * (χ.val (param.{u} z) • f _)) : ℂ) = 0
  have he : (fun z => coeff z * (χ.val (param.{u} z) • f (extChartAt (Model 1) north.{u} (param.{u} z)))) =
      (0 : Coord 1 → ℝ) := by
    funext z
    by_cases hz : z ∈ Metric.closedBall (0 : Coord 1) 1
    · simp [cutoff_north_zero χ hz]
    · simp [coeff_zero hz]
  rw [he]
  simp

private def locCoeff {x : Circle.{u}} (χ : ChartCutoff (n := 1) x) (z : Coord 1) : ℝ :=
  coeff z * χ.val (param.{u} z)

private theorem pairing_chart {x : Circle.{u}} (hx : x ≠ north.{u})
    (χ : ChartCutoff (n := 1) x) {f : Coord 1 → ℝ} (hf : ContDiff ℝ ∞ f) :
    densityMap (chartTest x χ f hf) = ↑(∫ z, locCoeff χ z * f z) := by
  change (↑(∫ z, coeff z * (χ.val (param.{u} z) • f (extChartAt (Model 1) x (param.{u} z)))) : ℂ) = _
  congr 1
  apply integral_congr_ae
  filter_upwards [] with z
  rw [chartA_ext hx]
  change coeff z * (χ.val (param.{u} z) * f (chartA.{u} (chartA.{u}.symm z))) = _
  rw [chartA_symm_apply, locCoeff, mul_assoc]

private theorem sobolev_nonneg (m : ℕ) (f : SchwartzMap (Coord 1) ℝ) :
    0 ≤ sobolevTestNorm m f :=
  Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _)

private theorem density_dual (x : Circle.{u}) (χ : ChartCutoff (n := 1) x) :
    ChartDualBound densityMap x χ 0 := by
  by_cases h : x = north.{u}
  · subst x
    refine ⟨0, le_rfl, fun f => ?_⟩
    rw [pairing_north χ, norm_zero, zero_mul]
  let C := Real.sqrt (∫ z, ‖locCoeff χ z‖ ^ 2)
  refine ⟨C, Real.sqrt_nonneg _, fun f => ?_⟩
  have hχ : MemLp (locCoeff χ) 2 volume :=
    coeff_mul_memLp (χ.val.contMDiff.continuous.comp param_continuous) 2
  have hf : MemLp (f : Coord 1 → ℝ) 2 volume := f.memLp _
  have h2 : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have hh := integral_mul_norm_le_Lp_mul_Lq h2
    (by simpa using hχ : MemLp (locCoeff χ) (ENNReal.ofReal 2) volume)
    (by simpa using hf : MemLp (f : Coord 1 → ℝ) (ENNReal.ofReal 2) volume)
  rw [pairing_chart h, Complex.norm_real]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul, sobolevTestNorm, Nat.zero_add, Finset.sum_range_one,
    norm_iteratedFDeriv_zero, C]
  simpa only [← Real.sqrt_eq_rpow, Real.rpow_two] using hh

private def counterexample : DensityDistribution (n := 1) (X := Circle.{u}) where
  toLinearMap := densityMap
  locallyBounded x χ := ⟨0, density_dual x χ⟩


private theorem exists_cutoff {x : Circle.{u}} {U K : Set Circle.{u}} (hU : IsOpen U)
    (hK : IsClosed K) (hKU : K ⊆ U) (hUx : U ⊆ (chartAt (Coord 1) x).source) :
    ∃ χ : ChartCutoff (n := 1) x, tsupport (χ.val : Circle.{u} → ℝ) ⊆ U ∧ EqOn χ.val 1 K := by
  obtain ⟨f, hzero, hone, _⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed (Model 1) (n := ⊤)
      hU.isClosed_compl hK (by
        apply Set.disjoint_left.mpr
        exact fun _ hu hk => hu (hKU hk))
  have hsupport : tsupport (f : Circle.{u} → ℝ) ⊆ U := by
    intro y hy
    by_contra hn
    have hyzero : ∀ᶠ z in 𝓝 y, f z = 0 :=
      hzero.filter_mono (nhds_le_nhdsSet (show y ∈ Uᶜ from hn))
    exact (notMem_tsupport_iff_eventuallyEq.mpr hyzero) hy
  exact ⟨⟨f, hsupport.trans hUx⟩, hsupport, fun y hy =>
    (hone.filter_mono (nhds_le_nhdsSet hy)).self_of_nhds⟩

private theorem locCoeff_smooth {x : Circle.{u}} (χ : ChartCutoff (n := 1) x)
    (hχ : origin.{u} ∉ tsupport (χ.val : Circle.{u} → ℝ)) : ContDiff ℝ ∞ (locCoeff χ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z = 0
  · subst z
    have hzero : ∀ᶠ y in 𝓝 origin.{u}, χ.val y = 0 :=
      notMem_tsupport_iff_eventuallyEq.mp hχ
    have he : locCoeff χ =ᶠ[𝓝 (0 : Coord 1)] fun _ => (0 : ℝ) := by
      filter_upwards [param_continuous.continuousAt.tendsto.eventually hzero] with w hw
      simp [locCoeff, hw]
    exact contDiffAt_const.congr_of_eventuallyEq he
  have hs : scalarCoord z ≠ 0 := fun h => hz (scalarCoord.injective (h.trans scalarCoord.map_zero.symm))
  have h1 : ContDiffAt ℝ ∞ coeff z :=
    (packetDensity_contDiffAt hs).comp z scalarCoord.toContinuousLinearEquiv.contDiff.contDiffAt
  have h2 : ContDiff ℝ ∞ (fun z => χ.val (param.{u} z)) :=
    (χ.val.contMDiff.comp param_smooth).contDiff
  exact h1.mul h2.contDiffAt

private theorem locCoeff_compact {x : Circle.{u}} (χ : ChartCutoff (n := 1) x) :
    HasCompactSupport (fun z => (locCoeff χ z : ℂ)) := by
  apply (isCompact_closedBall (0 : Coord 1) 1).of_isClosed_subset isClosed_closure
  apply closure_minimal _ Metric.isClosed_closedBall
  intro z hz
  by_contra hn
  exact (Function.mem_support.mp hz) (by simp [locCoeff, coeff_zero hn])

private def freqScale : ℝ := 2 * Real.pi

private theorem freqScale_pos : 0 < freqScale := mul_pos (by norm_num) Real.pi_pos

private theorem localized_eq_fourier {x : Circle.{u}} (hx : x ≠ north.{u})
    (χ : ChartCutoff (n := 1) x) (η : Coord 1) :
    localizedFourier counterexample x χ η =
      𝓕 (fun z => (locCoeff χ z : ℂ)) (freqScale⁻¹ • η) := by
  rw [localizedFourier, show counterexample.toLinearMap = densityMap by rfl,
    pairing_chart hx, pairing_chart hx, Real.fourier_eq']
  have hc : Integrable (fun z => locCoeff χ z * Real.cos (inner ℝ η z)) := by
    simpa only [locCoeff, mul_assoc, Pi.mul_apply, Function.comp_apply, innerSL_apply_apply] using memLp_one_iff_integrable.mp (coeff_mul_memLp
      ((χ.val.contMDiff.continuous.comp param_continuous).mul
        (Real.continuous_cos.comp (innerSL ℝ η).continuous)) 1)
  have hs : Integrable (fun z => locCoeff χ z * Real.sin (inner ℝ η z)) := by
    simpa only [locCoeff, mul_assoc, Pi.mul_apply, Function.comp_apply, innerSL_apply_apply] using memLp_one_iff_integrable.mp (coeff_mul_memLp
      ((χ.val.contMDiff.continuous.comp param_continuous).mul
        (Real.continuous_sin.comp (innerSL ℝ η).continuous)) 1)
  have hc' : Integrable (fun z => (↑(locCoeff χ z * Real.cos (inner ℝ η z)) : ℂ)) := hc.ofReal
  have hs' : Integrable (fun z => (↑(locCoeff χ z * Real.sin (inner ℝ η z)) : ℂ)) := hs.ofReal
  rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_const_mul,
    ← integral_sub hc' (hs'.const_mul Complex.I)]
  apply integral_congr_ae
  filter_upwards [] with z
  have he : -2 * Real.pi * inner ℝ z (freqScale⁻¹ • η) = -inner ℝ η z := by
    rw [real_inner_smul_right, real_inner_comm z η, ← mul_assoc,
      show -2 * Real.pi = -freqScale by simp [freqScale], neg_mul,
      mul_inv_cancel₀ freqScale_pos.ne', neg_one_mul]
  rw [he, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, smul_eq_mul]
  push_cast
  ring

private theorem schwartz_scaled_bound (g : SchwartzMap (Coord 1) ℂ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η : Coord 1, (1 + ‖η‖) ^ N * ‖g (freqScale⁻¹ • η)‖ ≤ C := by
  let c0 := SchwartzMap.seminorm ℝ 0 0 g
  let cN := SchwartzMap.seminorm ℝ N 0 g
  have hb₀ : 0 ≤ (1 + freqScale) ^ N := pow_nonneg (by linarith [freqScale_pos]) _
  have hc0 : 0 ≤ c0 := apply_nonneg _ _
  have hcN : 0 ≤ cN := apply_nonneg _ _
  refine ⟨(1 + freqScale) ^ N * (c0 + cN), mul_nonneg hb₀ (add_nonneg hc0 hcN), fun η => ?_⟩
  let w : Coord 1 := freqScale⁻¹ • η
  have he : η = freqScale • w := by
    simp [w, smul_smul, freqScale_pos.ne']
  have hη : ‖η‖ = freqScale * ‖w‖ := by
    rw [congrArg norm he, norm_smul, Real.norm_of_nonneg freqScale_pos.le]
  have h0 : ‖g w‖ ≤ c0 := by simpa using g.norm_pow_mul_le_seminorm ℝ 0 w
  have hN : ‖w‖ ^ N * ‖g w‖ ≤ cN := g.norm_pow_mul_le_seminorm ℝ N w
  change (1 + ‖η‖) ^ N * ‖g w‖ ≤ _
  by_cases hw : ‖w‖ ≤ 1
  · have hb : 1 + ‖η‖ ≤ 1 + freqScale := by
      rw [hη]
      linarith [mul_le_of_le_one_right freqScale_pos.le hw]
    calc
      _ ≤ (1 + freqScale) ^ N * ‖g w‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb _) (norm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (h0.trans (le_add_of_nonneg_right hcN)) hb₀
  · have hb : 1 + ‖η‖ ≤ (1 + freqScale) * ‖w‖ := by
      rw [hη, add_mul, one_mul]
      exact add_le_add_left (le_of_lt (not_le.mp hw)) _
    calc
      _ ≤ ((1 + freqScale) * ‖w‖) ^ N * ‖g w‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb _) (norm_nonneg _)
      _ = (1 + freqScale) ^ N * (‖w‖ ^ N * ‖g w‖) := by rw [mul_pow, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hN.trans (le_add_of_nonneg_left hc0)) hb₀

private theorem no_wavefront_off_origin {x : Circle.{u}} (hx : x ≠ origin.{u}) (ξ : Coord 1) :
    ¬ InWaveFront counterexample x ξ := by
  intro hw
  apply hw.2
  let U := (chartAt (Coord 1) x).source ∩ ({origin.{u}}ᶜ : Set Circle.{u})
  have ho : IsOpen U := (chartAt (Coord 1) x).open_source.inter isClosed_singleton.isOpen_compl
  have hxU : ({x} : Set Circle.{u}) ⊆ U := Set.singleton_subset_iff.mpr
    ⟨mem_chart_source _ _, by simpa using hx⟩
  obtain ⟨χ, hχ, h1⟩ := exists_cutoff ho isClosed_singleton hxU (inter_subset_left)
  refine ⟨χ, univ, ?_, isOpen_univ, mem_univ _, fun _ _ _ _ => mem_univ _, ?_⟩
  · have h : χ.val x = 1 := h1 (mem_singleton x)
    rw [h]
    exact one_ne_zero
  intro N
  by_cases hn : x = north.{u}
  · subst x
    refine ⟨0, le_rfl, fun η _ => ?_⟩
    simp [localizedFourier, counterexample, pairing_north]
  have hχ₀ : origin.{u} ∉ tsupport (χ.val : Circle.{u} → ℝ) :=
    fun h => (hχ h).2 (mem_singleton _)
  let g := (locCoeff_compact χ).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (locCoeff_smooth χ hχ₀))
  obtain ⟨C, hC, hg⟩ := schwartz_scaled_bound (𝓕 g) N
  exact ⟨C, hC, fun η _ => by
    rw [localized_eq_fourier hn]
    exact hg η⟩

private theorem counterexample_wavefront (x : Circle.{u}) (ξ : Coord 1)
    (h : InWaveFront counterexample x ξ) : InConormalBundle (k := 0) embedPoint.{u,v} x ξ := by
  have hx : x = origin.{u} := by
    by_contra hn
    exact no_wavefront_off_origin hn ξ h
  subst x
  refine ⟨PUnit.unit, rfl, fun w => ?_⟩
  have hv : w = 0 := Subsingleton.elim (α := Coord 0) w 0
  rw [hv, map_zero]
  change inner ℝ ξ (0 : Coord 1) = 0
  exact inner_zero_right _

private def coordR (y : Circle.{u}) : ℝ := scalarCoord (chartA.{u} y)

private def paramR (t : ℝ) : Circle.{u} := param.{u} (scalarCoord.symm t)

private theorem paramR_smooth : ContMDiff 𝓘(ℝ) (Model 1) ∞ paramR.{u} :=
  param_smooth.comp scalarCoord.symm.toContinuousLinearEquiv.contDiff.contMDiff

private theorem coordR_smoothAt {y : Circle.{u}} (hy : y ∈ chartA.{u}.source) :
    ContMDiffAt (Model 1) 𝓘(ℝ) ∞ coordR y :=
  scalarCoord.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffAt.comp y
    (contMDiffAt_of_mem_maximalAtlas chartA_max_new hy)

private theorem paramR_coordR {y : Circle.{u}} (hy : y ∈ chartA.{u}.source) : paramR (coordR y) = y := by
  unfold paramR coordR
  rw [scalarCoord.symm_apply_apply]
  exact chartA.{u}.left_inv hy

private theorem coordR_paramR (t : ℝ) : coordR (paramR.{u} t) = t := by
  simp [paramR, coordR, chartA_symm_apply]

private theorem circlePatch_subset : circlePatch.{u} ⊆ chartA.{u}.source := by
  rw [circlePatch_image]
  rintro _ ⟨z, _, rfl⟩
  exact chartA_symm_mem z

private theorem chartA_origin : chartAt (Coord 1) origin.{u} = chartA.{u} := by
  rw [circle_chartAt, if_neg origin_ne]

private theorem exists_origin_cutoff :
    ∃ χ : ChartCutoff (n := 1) origin.{u}, EqOn χ.val 1 circlePatch.{u} := by
  obtain ⟨χ, _, hχ⟩ := exists_cutoff chartA.{u}.open_source circlePatch_closed circlePatch_subset
    (x := origin.{u}) (by rw [chartA_origin])
  exact ⟨χ, hχ⟩

private def paramR_deriv (t : ℝ) : ℝ →L[ℝ] Coord 1 :=
  mfderiv 𝓘(ℝ) (Model 1) paramR.{u} t

private def rawEuler (χ : ChartCutoff (n := 1) origin.{u}) (y : Circle.{u}) :
    TangentSpace (Model 1) y :=
  paramR_deriv.{u} (coordR y) (-χ.val y * coordR y)

private theorem rawEuler_smooth (χ : ChartCutoff (n := 1) origin.{u}) :
    ContMDiff (Model 1) (Model 1).tangent ∞
      (fun y => (⟨y, rawEuler χ y⟩ : TangentBundle (Model 1) Circle.{u})) := by
  let V : (t : ℝ) → TangentSpace 𝓘(ℝ) t := fun t => -χ.val (paramR t) * t
  have hs : ContMDiff 𝓘(ℝ) (𝓘(ℝ) : ModelWithCorners ℝ ℝ ℝ).tangent ∞
      (fun t => (⟨t, V t⟩ : TangentBundle 𝓘(ℝ) ℝ)) := by
    apply contMDiff_vectorSpace_iff_contDiff.mpr
    exact ((χ.val.contMDiff.comp paramR_smooth).contDiff.neg).mul contDiff_id
  have ht := (paramR_smooth.contMDiff_tangentMap (m := ∞) (by simp)).comp hs
  intro y
  by_cases hy : y ∈ chartA.{u}.source
  · refine (ht.contMDiffAt.comp y (coordR_smoothAt hy)).congr_of_eventuallyEq ?_
    filter_upwards [chartA.{u}.open_source.mem_nhds hy] with w hw
    have he := paramR_coordR hw
    change (⟨w, rawEuler χ w⟩ : TangentBundle (Model 1) Circle.{u}) =
      ⟨paramR (coordR w), mfderiv 𝓘(ℝ) (Model 1) paramR.{u} (coordR w)
        (-χ.val (paramR (coordR w)) * coordR w)⟩
    exact congrArg (fun x : Circle.{u} => (⟨x, mfderiv 𝓘(ℝ) (Model 1) paramR.{u}
      (coordR w) (-χ.val x * coordR w)⟩ : TangentBundle (Model 1) Circle.{u})) he.symm
  · have hts : y ∉ tsupport (χ.val : Circle.{u} → ℝ) := by
      intro h
      apply hy
      simpa only [← chartA_origin] using χ.property h
    have he : (fun w => (⟨w, rawEuler χ w⟩ : TangentBundle (Model 1) Circle.{u})) =ᶠ[𝓝 y]
        Bundle.zeroSection (Coord 1) (TangentSpace (Model 1)) := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hts] with w hw
      change χ.val w = 0 at hw
      simp only [rawEuler, hw, neg_zero, zero_mul, map_zero, Bundle.zeroSection] <;> rfl
    exact (Bundle.contMDiffAt_zeroSection (IB := Model 1) (n := ∞)
      ℝ (TangentSpace (Model 1))).congr_of_eventuallyEq he

private def eulerField (χ : ChartCutoff (n := 1) origin.{u}) :
    TangentField (n := 1) (k := 0) embedPoint.{u,v} where
  field := rawEuler χ
  smooth := rawEuler_smooth χ
  tangent y := by
    have hc : coordR origin.{u} = 0 := by simp [coordR, origin, chartA_symm_apply]
    have hz : rawEuler χ origin.{u} = 0 := by simp only [rawEuler, hc, mul_zero, map_zero] <;> rfl
    refine ⟨0, ?_⟩
    change (mfderiv (Model 0) (Model 1) embedPoint.{u,v} y) 0 = rawEuler χ origin.{u}
    exact (mfderiv (Model 0) (Model 1) embedPoint.{u,v} y).map_zero.trans hz.symm

private theorem paramR_mem_patch {t : ℝ} (ht : |t| ≤ 1) : paramR t ∈ circlePatch.{u} := by
  refine ⟨scalarCoord.symm t, ?_, rfl⟩
  simpa [Metric.mem_closedBall, dist_zero_right, scalarCoord.symm.norm_map,
    Real.norm_eq_abs] using ht

private theorem transpose_at_param (χ : ChartCutoff (n := 1) origin.{u})
    (hχ : EqOn χ.val 1 circlePatch.{u}) (φ : Test 1 Circle.{u}) {t : ℝ} (ht : |t| ≤ 1) :
    transposeField (n := 1) (k := 0) embedPoint.{u,v} (eulerField χ) φ (paramR t) =
      euler ((φ : Circle.{u} → ℝ) ∘ paramR) t := by
  have h1 : χ.val (paramR t) = 1 := hχ (paramR_mem_patch ht)
  change -(mfderiv (Model 1) 𝓘(ℝ) (φ : Circle.{u} → ℝ) (paramR t)
    (paramR_deriv.{u} (coordR (paramR t)) (-χ.val (paramR t) * coordR (paramR t)))) = _
  simp only [coordR_paramR, h1, neg_mul, one_mul]
  have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ)) (I' := Model 1) (I'' := 𝓘(ℝ)) t
    (φ.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
    (paramR_smooth.contMDiffAt.mdifferentiableAt (by simp)) (-t)
  change mfderiv 𝓘(ℝ) 𝓘(ℝ) ((φ : Circle.{u} → ℝ) ∘ paramR) t (-t) =
    mfderiv (Model 1) 𝓘(ℝ) (φ : Circle.{u} → ℝ) (paramR t) (paramR_deriv.{u} t (-t)) at hcomp
  rw [← hcomp, mfderiv_eq_fderiv]
  change -(fderiv ℝ ((φ : Circle.{u} → ℝ) ∘ paramR) t (-t)) =
    euler ((φ : Circle.{u} → ℝ) ∘ paramR) t
  rw [fderiv_eq_smul_deriv]
  simp [euler]

private def chartSchwartz (j k : ℕ) : SchwartzMap (Coord 1) ℝ := by
  let f := scalarTest j k ∘ scalarCoord
  have hcompact : HasCompactSupport f := by
    apply (isCompact_closedBall (0 : Coord 1) 1).of_isClosed_subset isClosed_closure
    apply closure_minimal _ Metric.isClosed_closedBall
    intro z hz
    have hb : scalarCoord z ∈ band j :=
      scalarTest_tsupport j k (subset_tsupport _ (Function.mem_support.mp hz))
    have ha := band_small hb
    rw [Metric.mem_closedBall, dist_zero_right, ← scalarCoord.norm_map z, Real.norm_eq_abs]
    exact ha.le
  exact hcompact.toSchwartzMap ((scalarTest_contDiff j k).comp
    scalarCoord.toContinuousLinearEquiv.contDiff)

private theorem sobolev_chartSchwartz (m j k : ℕ) :
    sobolevTestNorm m (chartSchwartz j k) = scalarSobolev m (scalarTest j k) := by
  unfold sobolevTestNorm scalarSobolev
  apply Finset.sum_congr rfl
  intro l _
  congr 1
  change (∫ z : Coord 1, ‖iteratedFDeriv ℝ l (scalarTest j k ∘ scalarCoord) z‖ ^ 2) = _
  simp_rw [scalarCoord.norm_iteratedFDeriv_comp_right, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact scalarCoord_integral (fun t => ‖iteratedDeriv l (scalarTest j k) t‖ ^ 2)

private theorem chartSchwartz_param (χ : ChartCutoff (n := 1) origin.{u})
    (hχ : EqOn χ.val 1 circlePatch.{u}) (j k : ℕ) {t : ℝ} (ht : |t| < 1) :
    chartTest origin.{u} χ (chartSchwartz j k) ((chartSchwartz j k).smooth ⊤) (paramR t) =
      scalarTest j k t := by
  have h1 : χ.val (paramR t) = 1 := hχ (paramR_mem_patch ht.le)
  change χ.val (paramR t) • scalarTest j k (scalarCoord
    (extChartAt (Model 1) origin.{u} (paramR t))) = _
  rw [h1, one_smul, chartA_ext origin_ne]
  exact congrArg (scalarTest j k) (coordR_paramR.{u} t)

private theorem eulerField_iter (χ : ChartCutoff (n := 1) origin.{u})
    (hχ : EqOn χ.val 1 circlePatch.{u}) (j k l : ℕ) {t : ℝ} (ht : |t| < 1) :
    ((transposeField (n := 1) (k := 0) embedPoint.{u,v} (eulerField χ))^[l]
      (chartTest origin.{u} χ (chartSchwartz j k) ((chartSchwartz j k).smooth ⊤))) (paramR t) =
      euler^[l] (scalarTest j k) t := by
  induction l generalizing t with
  | zero => exact chartSchwartz_param χ hχ j k ht
  | succ l ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      transpose_at_param χ hχ _ ht.le]
    unfold euler
    congr 1
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds ht] with w hw
    exact ih hw

private theorem pairing_iter (χ : ChartCutoff (n := 1) origin.{u})
    (hχ : EqOn χ.val 1 circlePatch.{u}) (j k : ℕ) :
    ‖densityMap ((transposeField (n := 1) (k := 0) embedPoint.{u,v} (eulerField χ))^[k]
      (chartTest origin.{u} χ (chartSchwartz j k) ((chartSchwartz j k).smooth ⊤)))‖ =
    ‖∫ t, packetDensity t * euler^[k] (scalarTest j k) t‖ := by
  let F := (transposeField (n := 1) (k := 0) embedPoint.{u,v} (eulerField χ))^[k]
    (chartTest origin.{u} χ (chartSchwartz j k) ((chartSchwartz j k).smooth ⊤))
  change ‖((∫ z, coeff z * F (param.{u} z) : ℝ) : ℂ)‖ = _
  rw [Complex.norm_real]
  congr 1
  have heq : (fun z => coeff z * F (param.{u} z)) =
      fun z => packetDensity (scalarCoord z) * euler^[k] (scalarTest j k) (scalarCoord z) := by
    funext z
    have hz : paramR (scalarCoord z) = param.{u} z := by simp [paramR]
    by_cases ht : |scalarCoord z| < 1
    · change packetDensity (scalarCoord z) * F (param.{u} z) = _
      rw [← hz, eulerField_iter χ hχ j k k ht]
    · change packetDensity (scalarCoord z) * F (param.{u} z) = _
      rw [packetDensity_support (not_lt.mp ht), zero_mul, zero_mul]
  rw [heq]
  exact scalarCoord_integral (fun t => packetDensity t * euler^[k] (scalarTest j k) t)

private theorem counterexample_not_conormal : ¬ IsConormal (k := 0) embedPoint.{u,v} counterexample := by
  rintro ⟨m, hm⟩
  obtain ⟨χ, hχ⟩ := exists_origin_cutoff
  let k := 2 * m + 3
  let g : Test 1 Circle.{u} ⊕ TangentField (n := 1) (k := 0) embedPoint.{u,v} := Sum.inr (eulerField χ)
  obtain ⟨C, hC, hbound⟩ := hm (List.replicate k g) origin.{u} χ
  obtain ⟨j, hj⟩ := scalar_crux m hC
  specialize hbound (chartSchwartz j k)
  rw [sobolev_chartSchwartz] at hbound
  have hfold (l : ℕ) (φ : Test 1 Circle.{u}) :
      (List.replicate l g).foldl (fun ψ h => transposeGenerator (k := 0) embedPoint.{u,v} h ψ) φ =
        (transposeField (n := 1) (k := 0) embedPoint.{u,v} (eulerField χ))^[l] φ := by
    induction l generalizing φ with
    | zero => rfl
    | succ l ih =>
      rw [List.replicate_succ, List.foldl_cons, ih, Function.iterate_succ_apply]
      rfl
  change ‖densityMap ((List.replicate k g).foldl
    (fun ψ g => transposeGenerator (k := 0) embedPoint.{u,v} g ψ)
    (chartTest origin.{u} χ (chartSchwartz j k) ((chartSchwartz j k).smooth ⊤)))‖ ≤ _ at hbound
  rw [hfold, pairing_iter χ hχ] at hbound
  exact (not_lt_of_ge hbound) hj

private theorem disproof_aux (h : type_of% @OMA.S_mo_427471.main.{u,v}) : False := by
  have hc := h 1 0 Circle.{u} Point.{v} embedPoint embedPoint_smooth
    counterexample counterexample_wavefront
  exact counterexample_not_conormal hc

end
end OMA.Mo427471

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_427471.main) :=
  OMA.Mo427471.disproof_aux
