import OMAStatements.S_mo_52123
import Mathlib

open OMA.S_mo_52123 MeasureTheory Set Filter
open scoped Topology

namespace OMA_Helpers

abbrev coord (i : Fin 2) : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i

private theorem pd_comp {F : ℝ → ℝ} {D z k c : ℝ} {i j : Fin 2} {x : Plane}
    (hz : z = k * x i + c) (h : HasDerivAt F D z) :
    partialDeriv j (fun y : Plane => F (k * y i + c)) x =
      if i = j then k * D else 0 := by
  subst z
  have H := h.comp_hasFDerivAt x (((coord i).hasFDerivAt (x := x)).const_mul k |>.add_const c)
  change HasFDerivAt (fun y : Plane => F (k * y i + c)) _ x at H
  rw [partialDeriv, H.fderiv]
  by_cases hij : i = j <;> simp [hij, coord, mul_comm]

noncomputable def posPow (n : ℕ) (x : ℝ) : ℝ := max x 0 ^ n

private theorem posPow_deriv (n : ℕ) (hn : 1 ≤ n) (x : ℝ) :
    HasDerivAt (posPow (n+1)) ((n+1 : ℕ) * posPow n x) x := by
  have hc (m : ℕ) : Continuous (posPow m) := (continuous_id.max continuous_const).pow _
  have aux (y : ℝ) (hy : y ≠ 0) :
      HasDerivAt (posPow (n+1)) ((n+1 : ℕ) * posPow n y) y := by
    rcases lt_or_gt_of_ne hy with hy | hy
    · have he : posPow (n+1) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hy] with a ha
        simp [posPow, max_eq_right (mem_Iio.mp ha).le]
      rw [he.hasDerivAt_iff]
      simpa [posPow, max_eq_right hy.le, zero_pow (by omega : n ≠ 0)] using
        (hasDerivAt_const y (0 : ℝ))
    · have he : posPow (n+1) =ᶠ[𝓝 y] fun x => x^(n+1) := by
        filter_upwards [Ioi_mem_nhds hy] with a ha
        simp [posPow, max_eq_left (mem_Ioi.mp ha).le]
      rw [he.hasDerivAt_iff]
      simpa [posPow, max_eq_left hy.le] using (hasDerivAt_pow (n+1) y)
  by_cases hx : x = 0
  · subst x
    exact hasDerivAt_of_hasDerivAt_of_ne aux ((hc _).continuousAt)
      ((continuous_const.mul (hc _)).continuousAt)
  · exact aux x hx

noncomputable def p (x : ℝ) : ℝ := posPow 3 (1-x^2)
noncomputable def p₁ (x : ℝ) : ℝ := -6*x * posPow 2 (1-x^2)
noncomputable def p₂ (x : ℝ) : ℝ := -6 * posPow 2 (1-x^2) + 24*x^2 * posPow 1 (1-x^2)

private theorem inner_deriv (x : ℝ) : HasDerivAt (fun x : ℝ => 1-x^2) (-2*x) x := by
  convert (hasDerivAt_pow 2 x).const_sub 1 using 1 <;> try rfl
  norm_num

private theorem dp (x : ℝ) : HasDerivAt p (p₁ x) x := by
  convert (posPow_deriv 2 (by decide) (1-x^2)).comp x (inner_deriv x) using 1
  all_goals first | rfl | (unfold p₁; ring)

private theorem dp₁ (x : ℝ) : HasDerivAt p₁ (p₂ x) x := by
  have H := ((hasDerivAt_id x).const_mul (-6)).mul
    ((posPow_deriv 1 (by decide) (1-x^2)).comp x (inner_deriv x))
  convert H using 1
  all_goals try rfl
  change p₂ x = -6 * 1 * posPow 2 (1-x^2) + -6*x * ((2 : ℝ) * posPow 1 (1-x^2) * (-2*x))
  unfold p₂
  ring

private theorem pC : ContDiff ℝ 2 p := by
  have e : deriv p = p₁ := funext fun x => (dp x).deriv
  have e₁ : deriv p₁ = p₂ := funext fun x => (dp₁ x).deriv
  rw [show (2 : WithTop ℕ∞) = 1+1 by rfl, contDiff_succ_iff_deriv, e,
    show (1 : WithTop ℕ∞) = 0+1 by rfl, contDiff_succ_iff_deriv, e₁]
  exact ⟨fun x => (dp x).differentiableAt, by simp, fun x => (dp₁ x).differentiableAt,
    by simp, contDiff_zero.mpr (by unfold p₂ posPow; fun_prop)⟩

private theorem p_zero {x : ℝ} (hx : 1 ≤ x^2) : p x = 0 ∧ p₂ x = 0 := by
  simp [p, p₂, posPow, max_eq_right (by linarith : 1-x^2 ≤ 0)]

private theorem p_bound (x : ℝ) : -p₂ x * p x ≤ 6 * p x ^ 2 := by
  by_cases hx : 1 ≤ x^2
  · simp [(p_zero hx).1]
  · have H : 0 ≤ 1 - x^2 := by linarith
    simp only [p₂, p, posPow, max_eq_left H, pow_one]
    have idem : 6 * ((1-x^2)^3)^2 - (-(-6*(1-x^2)^2+24*x^2*(1-x^2))*(1-x^2)^3)
        = 6 * x^2 * (3 + x^2) * (1-x^2)^4 := by ring
    exact sub_nonneg.mp (idem.symm ▸ (by positivity : 0 ≤ 6 * x^2 * (3+x^2) * (1-x^2)^4))

private theorem pdC {h : Plane → ℝ} {n : WithTop ℕ∞} (hc : ContDiff ℝ (n + 1) h)
    (i : Fin 2) : ContDiff ℝ n (partialDeriv i h) :=
  show ContDiff ℝ n ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)) ∘ fderiv ℝ h) from
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).contDiff.comp (hc.fderiv_right le_rfl)

private theorem form_le {Ω : Set Plane} {h : Plane → ℝ} {K b : ℝ}
    (hc : ContDiff ℝ 2 h) (hs : HasCompactSupport h) (hΩ : tsupport h ⊆ Ω)
    (hb : ∀ x, -laplacian h x * h x - K * h x ^ 2 ≤ b * h x ^ 2) :
    dirichletForm Ω (fun _ => K) h ≤ b * ∫ x in Ω, h x ^ 2 := by
  let G := fun i : Fin 2 => partialDeriv i h
  let D := fun i : Fin 2 => partialDeriv i (G i)
  have gc (i : Fin 2) : ContDiff ℝ 1 (G i) := pdC hc i
  have dc (i : Fin 2) : Continuous (D i) := (pdC (n := 0) (gc i) i).continuous
  have gs (i : Fin 2) : HasCompactSupport (G i) :=
    hs.fderiv_apply ℝ (EuclideanSpace.single i 1)
  have squareInt {k : Plane → ℝ} (kc : Continuous k) (ks : HasCompactSupport k) :
      Integrable (fun x => k x ^ 2) volume := by
    simp only [pow_two]
    exact (kc.mul kc).integrable_of_hasCompactSupport ks.mul_right
  have hInt := squareInt hc.continuous hs
  have gInt (i : Fin 2) := squareInt (gc i).continuous (gs i)
  have dInt (i : Fin 2) : Integrable (fun x => h x * D i x) volume :=
    (hc.continuous.mul (dc i)).integrable_of_hasCompactSupport hs.mul_right
  have parts (i : Fin 2) : ∫ x, G i x ^ 2 = -(∫ x, h x * D i x) := by
    have H := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := volume) (f := h) (g := G i) (v := EuclideanSpace.single i 1)
      (by change Integrable (fun x => G i x * G i x) volume; simpa only [← pow_two] using gInt i) (dInt i)
      ((hc.continuous.mul (gc i).continuous).integrable_of_hasCompactSupport hs.mul_right)
      (fun x _ => (hc.differentiable (by decide)) x) (fun x _ => ((gc i).differentiable (by decide)) x)
    change (∫ x, h x * D i x) = -(∫ x, G i x * G i x) at H
    simpa only [← pow_two, neg_neg] using congrArg Neg.neg H.symm
  have gz (i : Fin 2) (x : Plane) (hx : x ∉ Ω) : G i x = 0 := by
    exact notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hΩ (tsupport_fderiv_apply_subset ℝ _ h))) |>.eq_of_nhds
  have hz (x : Plane) (hx : x ∉ Ω) : h x = 0 :=
    notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hΩ h)) |>.eq_of_nhds
  have eqForm : dirichletForm Ω (fun _ => K) h = ∫ x, -laplacian h x * h x - K * h x ^ 2 := by
    unfold dirichletForm
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      change ∑ i, G i x ^ 2 - K * h x ^ 2 = 0
      simp [gz _ x hx, hz x hx])]
    change (∫ x, ∑ i, G i x ^ 2 - K * h x ^ 2) = ∫ x, -(∑ i, D i x) * h x - K * h x ^ 2
    have rewrite (x : Plane) : -(∑ i, D i x) * h x = -(∑ i, h x * D i x) := by
      rw [neg_mul, mul_comm, Finset.mul_sum]
    simp_rw [rewrite]
    have hi : Integrable (fun x => -(∑ i, h x * D i x)) volume :=
      (integrable_finsetSum _ (fun i _ => dInt i)).neg
    rw [integral_sub (integrable_finsetSum _ (fun i _ => gInt i)) (hInt.const_mul _),
      integral_sub hi (hInt.const_mul _),
      integral_neg, integral_finsetSum _ (fun i _ => gInt i),
      integral_finsetSum _ (fun i _ => dInt i), ← Finset.sum_neg_distrib]
    simp only [parts]
  rw [eqForm, setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hz x hx, zero_pow (by decide)])]
  rw [← integral_const_mul]
  apply integral_mono _ (hInt.const_mul b) hb
  simp_rw [laplacian, ← show ∀ x, (∑ i, D i x) = ∑ i, partialDeriv i (partialDeriv i h) x from fun _ => rfl]
  have hi : Integrable (fun x => ∑ i, h x * D i x) volume := integrable_finsetSum _ (fun i _ => dInt i)
  have he : (fun x => -(∑ i, D i x) * h x) = fun x => -(∑ i, h x * D i x) := by
    funext x
    rw [neg_mul, mul_comm, Finset.mul_sum]
  change Integrable (fun x => (fun x => -(∑ i, D i x) * h x) x - K * h x ^ 2) volume
  rw [he]
  exact hi.neg.sub (hInt.const_mul K)

noncomputable def L (t : ℝ) : Plane →L[ℝ] ℝ := ((8/9 : ℝ) * t) • coord 0
noncomputable def M : Plane →L[ℝ] ℝ := (1/10 : ℝ) • coord 1
noncomputable def q (t : ℝ) (x : Plane) := (L t x)^2 + (M x)^2
def region (t : ℝ) : Set Plane := {x | q t x < 1}

private theorem regConv (t : ℝ) : Convex ℝ (region t) := by
  have H := Even.convexOn_pow (𝕜 := ℝ) (n := 2) (by decide)
  have hL : ConvexOn ℝ univ (fun x : Plane => (L t x)^2) := by
    simpa [Function.comp_def] using H.comp_linearMap (L t).toLinearMap
  have hM : ConvexOn ℝ univ (fun x : Plane => (M x)^2) := by
    simpa [Function.comp_def] using H.comp_linearMap M.toLinearMap
  simpa [region, q, Pi.add_def] using (hL.add hM).convex_lt 1

private theorem box_mem {t : ℝ} {x : Plane} (hx : |t * x 0| ≤ 1) (hy : |x 1| ≤ 3) :
    x ∈ region t := by
  change ((8/9 * t) * x 0)^2 + ((1/10) * x 1)^2 < (1 : ℝ)
  rw [mul_assoc]
  have hx' : (t * x 0)^2 ≤ 1 := by simpa using (sq_le_sq.mpr (by simpa using hx) : (t * x 0)^2 ≤ (1 : ℝ)^2)
  have hy' : (x 1)^2 ≤ 9 := by
    have H : (x 1)^2 ≤ (3 : ℝ)^2 := sq_le_sq.mpr (by norm_num; exact hy)
    norm_num at H
    exact H
  rw [mul_pow, mul_pow]
  linarith

private theorem qC (t : ℝ) : ContDiff ℝ ⊤ (q t) :=
  ((L t).contDiff.pow 2).add (M.contDiff.pow 2)

private theorem regSmooth (t : ℝ) : HasSmoothBoundary (region t) := by
  intro x hx
  have hxq : q t x = 1 := frontier_lt_subset_eq (qC t).continuous continuous_const hx
  refine ⟨univ, fun x => q t x - 1, isOpen_univ, mem_univ _, ?_, by linarith, ?_, ?_⟩
  · exact ((qC t).sub contDiff_const).contDiffOn
  · have H := ((((L t).hasFDerivAt (x := x)).pow 2).add (M.hasFDerivAt (x := x) |>.pow 2)).sub_const 1
    change HasFDerivAt (fun y => q t y - 1) _ x at H
    intro hz
    rw [H.fderiv] at hz
    have hz' := congrArg (fun A : Plane →L[ℝ] ℝ => A x) hz
    simp only [add_apply, smul_apply,
      zero_apply, smul_eq_mul] at hz'
    unfold q at hxq
    norm_num at hz'
    nlinarith
  · intro y _
    change q t y < 1 ↔ q t y - 1 < 0
    exact sub_neg.symm

private theorem regBound {t : ℝ} (ht : 2 ≤ t) : Bornology.IsBounded (region t) := by
  apply Metric.isBounded_ball (x := (0 : Plane)) (r := 12) |>.subset
  intro x hx
  change ((8/9 * t) * x 0)^2 + ((1/10) * x 1)^2 < (1 : ℝ) at hx
  have h0 : |(8/9 * t) * x 0| < 1 := by
    apply abs_lt_of_sq_lt_sq _ (by norm_num)
    nlinarith [sq_nonneg ((1/10 : ℝ) * x 1)]
  have h1 : |(1/10 : ℝ) * x 1| < 1 := by
    apply abs_lt_of_sq_lt_sq _ (by norm_num)
    nlinarith [sq_nonneg ((8/9 : ℝ) * t * x 0)]
  rw [abs_mul, abs_of_nonneg (by positivity)] at h1
  rw [abs_mul, abs_of_nonneg (by linarith)] at h0
  have h0' : |x 0| < 1 := by nlinarith [abs_nonneg (x 0)]
  have h1' : |x 1| < 10 := by linarith
  have h0'' : (x 0)^2 < 1^2 := sq_lt_sq.mpr (by simpa using h0')
  have h1'' : (x 1)^2 < 10^2 := sq_lt_sq.mpr (by simpa using h1')
  rw [Metric.mem_ball, dist_zero_right]
  have eq := EuclideanSpace.real_norm_sq_eq x
  rw [Fin.sum_univ_two] at eq
  nlinarith

noncomputable def wave (k : ℝ) (x : Plane) : ℝ := Real.sin (k * x 0)

private theorem waveC (k : ℝ) : ContDiff ℝ ⊤ (wave k) := by
  have H : ContDiff ℝ ⊤ (fun x : Plane => x 0) := (coord 0).contDiff
  exact Real.contDiff_sin.comp (contDiff_const.mul H)

private theorem wave_eq (k : ℝ) (x : Plane) :
    laplacian (wave k) x + k^2 * wave k x = 0 := by
  have h₀ : partialDeriv 0 (wave k) = fun x => k * Real.cos (k*x 0) := by
    funext y
    unfold wave
    simpa using pd_comp (i := 0) (j := 0) (x := y) (k := k) (c := 0) rfl
      (Real.hasDerivAt_sin (k * y 0 + 0))
  have h₁ : partialDeriv 1 (wave k) = 0 := by
    funext y
    have H := pd_comp (i := 0) (j := 1) (x := y) (k := k) (c := 0) rfl
      (Real.hasDerivAt_sin (k * y 0 + 0))
    norm_num at H
    exact H
  have h₂ : partialDeriv 0 (fun y : Plane => k * Real.cos (k*y 0)) x =
      k * (k * (-Real.sin (k*x 0))) := by
    simpa using pd_comp (i := 0) (j := 0) (x := x) (k := k) (c := 0) rfl
      ((Real.hasDerivAt_cos (k * x 0 + 0)).const_mul k)
  rw [laplacian, Fin.sum_univ_two, h₀, h₁, h₂]
  simp [partialDeriv, wave]
  ring

private theorem wave_sign {t : ℝ} (ht : 0 < t) {x : Plane} (hx : x ∈ region t) :
    (0 < wave (8/3*t) x ↔ 0 < x 0) ∧ (wave (8/3*t) x < 0 ↔ x 0 < 0) := by
  change ((8/9 * t) * x 0)^2 + ((1/10) * x 1)^2 < (1 : ℝ) at hx
  have HA : |(8/9 * t) * x 0| < 1 := by
    apply abs_lt_of_sq_lt_sq _ (by norm_num)
    nlinarith [sq_nonneg ((1/10 : ℝ) * x 1)]
  have hk : 0 < (8/3 : ℝ) * t := by positivity
  have H : |(8/3*t)*x 0| < Real.pi := by
    rw [show (8/3*t)*x 0 = 3*((8/9*t)*x 0) by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<3)]
    linarith [Real.pi_gt_three]
  rcases lt_trichotomy (x 0) 0 with hn | hz | hp
  · have h := Real.sin_neg_of_neg_of_neg_pi_lt (mul_neg_of_pos_of_neg hk hn) (abs_lt.mp H).1
    change Real.sin ((8/3*t)*x 0) < 0 at h
    simp [wave, h, h.not_gt, hn, hn.not_gt]
  · simp [wave, hz]
  · have h := Real.sin_pos_of_pos_of_lt_pi (mul_pos hk hp) (abs_lt.mp H).2
    simp [wave, h, h.not_gt, hp, hp.not_gt]

private theorem pd_prod {f g f' g' : ℝ → ℝ}
    (df : ∀ z, HasDerivAt f (f' z) z) (dg : ∀ z, HasDerivAt g (g' z) z)
    (i : Fin 2) (x : Plane) :
    partialDeriv i (fun y : Plane => f (y 0) * g (y 1)) x =
      if i = 0 then f' (x 0) * g (x 1) else f (x 0) * g' (x 1) := by
  have H := ((df (x 0)).comp_hasFDerivAt x (coord 0).hasFDerivAt).mul
    ((dg (x 1)).comp_hasFDerivAt x (coord 1).hasFDerivAt)
  change HasFDerivAt (fun y : Plane => f (y 0) * g (y 1)) _ x at H
  rw [partialDeriv, H.fderiv]
  fin_cases i <;> simp [coord, mul_comm]

private theorem lap_prod {f g f' g' f'' g'' : ℝ → ℝ}
    (df : ∀ z, HasDerivAt f (f' z) z) (dg : ∀ z, HasDerivAt g (g' z) z)
    (ddf : ∀ z, HasDerivAt f' (f'' z) z) (ddg : ∀ z, HasDerivAt g' (g'' z) z) (x : Plane) :
    laplacian (fun y : Plane => f (y 0) * g (y 1)) x =
      f'' (x 0) * g (x 1) + f (x 0) * g'' (x 1) := by
  have e₀ : partialDeriv 0 (fun y : Plane => f (y 0) * g (y 1)) =
      fun y => f' (y 0) * g (y 1) := funext fun y => by simpa using pd_prod df dg 0 y
  have e₁ : partialDeriv 1 (fun y : Plane => f (y 0) * g (y 1)) =
      fun y => f (y 0) * g' (y 1) := funext fun y => by simpa using pd_prod df dg 1 y
  rw [laplacian, Fin.sum_univ_two, e₀, e₁, pd_prod ddf dg, pd_prod df ddg]
  simp

noncomputable def test (t s : ℝ) (x : Plane) := p (t * x 0) * p (x 1 - s)

private theorem testC (t s : ℝ) : ContDiff ℝ 2 (test t s) := by
  have h (i : Fin 2) : ContDiff ℝ 2 (fun x : Plane => x i) := (coord i).contDiff
  exact (pC.comp (contDiff_const.mul (h 0))).mul (pC.comp ((h 1).sub contDiff_const))

private theorem testSupp {t s : ℝ} (hs : |s| ≤ 2) : tsupport (test t s) ⊆ region t := by
  let B : Set Plane := {x | |t * x 0| ≤ 1} ∩ {x | |x 1| ≤ 3}
  have c (i : Fin 2) : Continuous (fun x : Plane => x i) := (coord i).continuous
  have hB : IsClosed B := (isClosed_le ((continuous_const.mul (c 0)).abs) continuous_const).inter
    (isClosed_le (c 1).abs continuous_const)
  refine (closure_minimal ?_ hB).trans ?_
  · intro x hx
    by_contra hn
    change test t s x ≠ 0 at hx
    apply hx
    change ¬ (|t * x 0| ≤ 1 ∧ |x 1| ≤ 3) at hn
    by_cases h : |t * x 0| ≤ 1
    · have h' : 3 < |x 1| := lt_of_not_ge (fun h' => hn ⟨h, h'⟩)
      have hi := abs_sub_abs_le_abs_sub (x 1) s
      have hh : 1 ≤ (x 1 - s)^2 := by
        have ha : |(1 : ℝ)| ≤ |x 1 - s| := by rw [abs_one]; linarith
        simpa using sq_le_sq.mpr ha
      simp [test, (p_zero hh).1]
    · have hh : 1 ≤ (t*x 0)^2 := by
        have ha : |(1 : ℝ)| ≤ |t * x 0| := by simpa using (le_of_lt (lt_of_not_ge h))
        simpa using sq_le_sq.mpr ha
      simp [test, (p_zero hh).1]
  · exact fun _ hx => box_mem hx.1 hx.2

private theorem y_bound (a c z : ℝ) :
    -(a*p₂ (z-2) + c*p₂ (z-(-2))) * (a*p (z-2) + c*p (z-(-2))) ≤
      6 * (a*p (z-2) + c*p (z-(-2)))^2 := by
  rcases le_or_gt z 0 with hz | hz
  · have H : 1 ≤ (z-2)^2 := by nlinarith [sq_nonneg z]
    obtain ⟨h, h'⟩ := p_zero H
    simp only [h, h', mul_zero, zero_add]
    have hi := mul_le_mul_of_nonneg_right (p_bound (z-(-2))) (sq_nonneg c)
    ring_nf at hi ⊢
    exact hi
  · have H : 1 ≤ (z-(-2))^2 := by nlinarith [sq_nonneg z]
    obtain ⟨h, h'⟩ := p_zero H
    simp only [h, h', mul_zero, add_zero]
    have hi := mul_le_mul_of_nonneg_right (p_bound (z-2)) (sq_nonneg a)
    ring_nf at hi ⊢
    exact hi

private theorem testEstimate (t a c b : ℝ) (hb : 6*t^2+6-(8/3*t)^2 ≤ b) (x : Plane) :
    let h := fun x => a * test t 2 x + c * test t (-2) x;
    -laplacian h x * h x - (8/3*t)^2 * h x ^ 2 ≤ b * h x ^ 2 := by
  let A := fun z : ℝ => p (t * z)
  let A₁ := fun z : ℝ => t * p₁ (t * z)
  let A₂ := fun z : ℝ => t^2 * p₂ (t * z)
  let B := fun z : ℝ => a*p (z-2) + c*p (z-(-2))
  let B₁ := fun z : ℝ => a*p₁ (z-2) + c*p₁ (z-(-2))
  let B₂ := fun z : ℝ => a*p₂ (z-2) + c*p₂ (z-(-2))
  have scale {f : ℝ → ℝ} {d z : ℝ} (hd : HasDerivAt f d (t*z)) :
      HasDerivAt (fun z => f (t*z)) (t*d) z := by
    have H := hd.comp z ((hasDerivAt_id z).const_mul t)
    convert H using 1 <;> try rfl
    simp [mul_comm]
  have da (z : ℝ) : HasDerivAt A (A₁ z) z := scale (dp _)
  have da₁ (z : ℝ) : HasDerivAt A₁ (A₂ z) z := by
    have H := (scale (dp₁ (t*z))).const_mul t
    convert H using 1 <;> try rfl
    change t^2 * p₂ (t*z) = t * (t * p₂ (t*z))
    ring
  have shift {f : ℝ → ℝ} {d z s : ℝ} (hd : HasDerivAt f d (z-s)) :
      HasDerivAt (fun z => f (z-s)) d z := by
    have H := hd.comp z ((hasDerivAt_id z).sub_const s)
    convert H using 1 <;> try rfl
    simp
  have db (z : ℝ) : HasDerivAt B (B₁ z) z := by
    exact ((shift (s := 2) (dp (z-2))).const_mul a).add
      ((shift (s := -2) (dp (z-(-2)))).const_mul c)
  have db₁ (z : ℝ) : HasDerivAt B₁ (B₂ z) z := by
    exact ((shift (s := 2) (dp₁ (z-2))).const_mul a).add
      ((shift (s := -2) (dp₁ (z-(-2)))).const_mul c)
  have eh : (fun x => a * test t 2 x + c * test t (-2) x) =
      fun x : Plane => A (x 0) * B (x 1) := by
    funext y
    unfold A B test
    ring
  dsimp only
  rw [eh, lap_prod da db da₁ db₁]
  simp only [show ∀ y, a * test t 2 y + c * test t (-2) y = A (y 0) * B (y 1) from congrFun eh]
  have H := mul_le_mul_of_nonneg_right (p_bound (t*x 0)) (show 0 ≤ t^2 * B (x 1)^2 by positivity)
  have J := mul_le_mul_of_nonneg_right (y_bound a c (x 1)) (sq_nonneg (A (x 0)))
  have K := mul_le_mul_of_nonneg_right hb (sq_nonneg (A (x 0) * B (x 1)))
  change -B₂ (x 1) * B (x 1) * A (x 0)^2 ≤ 6 * B (x 1)^2 * A (x 0)^2 at J
  change -p₂ (t*x 0) * A (x 0) * (t^2 * B (x 1)^2) ≤ 6 * A (x 0)^2 * (t^2 * B (x 1)^2) at H
  dsimp only [A₂]
  ring_nf at H J K ⊢
  linarith only [H, J, K]

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_52123.main := by
  intro b
  let t := 10 + |b|
  have ht : 2 ≤ t := by dsimp [t]; linarith [abs_nonneg b]
  have ht' : 0 < t := by linarith
  have hb : 6*t^2+6-(8/3*t)^2 ≤ b := by
    dsimp [t]
    nlinarith [neg_abs_le b, abs_nonneg b, sq_nonneg |b|]
  have ho : IsOpen (region t) := isOpen_lt (qC t).continuous continuous_const
  have hbounded := regBound ht
  have hconn : IsConnected (region t) :=
    (regConv t).isConnected ⟨0, box_mem (by simp) (by simp)⟩
  have axis (r : ℝ) (hr : |t*r| ≤ 1) : EuclideanSpace.single (0 : Fin 2) r ∈ region t := by
    apply box_mem
    · simpa using hr
    · simp
  have pos_eq :
      {x ∈ region t | 0 < wave (8/3*t) x} = region t ∩ {x : Plane | 0 < x 0} := by
    ext x
    exact and_congr_right (fun hx => (wave_sign ht' hx).1)
  have neg_eq :
      {x ∈ region t | wave (8/3*t) x < 0} = region t ∩ {x : Plane | x 0 < 0} := by
    ext x
    exact and_congr_right (fun hx => (wave_sign ht' hx).2)
  have hpos : IsConnected {x ∈ region t | 0 < wave (8/3*t) x} := by
    rw [pos_eq]
    refine ((regConv t).inter (convex_halfSpace_gt (coord 0).isLinear 0)).isConnected ?_
    refine ⟨EuclideanSpace.single 0 (1/t), axis _ ?_, ?_⟩
    · rw [mul_one_div_cancel (ne_of_gt ht')]
      norm_num
    · change 0 < (EuclideanSpace.single (0 : Fin 2) (1/t) : Plane) 0
      simpa using (one_div_pos.mpr ht')
  have hneg : IsConnected {x ∈ region t | wave (8/3*t) x < 0} := by
    rw [neg_eq]
    refine ((regConv t).inter (convex_halfSpace_lt (coord 0).isLinear 0)).isConnected ?_
    refine ⟨EuclideanSpace.single 0 (-(1/t)), axis _ ?_, ?_⟩
    · rw [mul_neg, mul_one_div_cancel (ne_of_gt ht')]
      norm_num
    · change (EuclideanSpace.single (0 : Fin 2) (-(1/t)) : Plane) 0 < 0
      simpa using (neg_neg_of_pos (one_div_pos.mpr ht'))
  refine ⟨region t, fun _ => (8/3*t)^2, wave (8/3*t), ho, hconn, hbounded, regSmooth t,
    contDiff_const, fun _ _ => sq_nonneg _, (waveC _).contDiffOn,
    fun x _ => wave_eq _ x, hpos, hneg, ?_⟩
  let f := test t 2
  let g := test t (-2)
  have sf : tsupport f ⊆ region t := testSupp (by norm_num)
  have sg : tsupport g ⊆ region t := testSupp (by norm_num)
  have compact {h : Plane → ℝ} (hh : tsupport h ⊆ region t) : HasCompactSupport h :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport h) (hbounded.subset hh)
  refine ⟨f, g, (testC _ _).of_le (by decide), (testC _ _).of_le (by decide),
    compact sf, compact sg, sf, sg, ?_, ?_⟩
  · intro a c h
    constructor
    · have H := h (EuclideanSpace.single 1 2)
      norm_num [f, g, test, p, posPow] at H
      exact H
    · have H := h (EuclideanSpace.single 1 (-2))
      norm_num [f, g, test, p, posPow] at H
      exact H
  · intro a c
    let h := fun x => a * f x + c * g x
    have hc : ContDiff ℝ 2 h := (contDiff_const.mul (testC t 2)).add
      (contDiff_const.mul (testC t (-2)))
    have hh : tsupport h ⊆ region t := by
      refine (closure_minimal ?_ ((isClosed_tsupport f).union (isClosed_tsupport g))).trans
        (union_subset sf sg)
      intro x hx
      by_contra hn
      have hf : f x = 0 := notMem_tsupport_iff_eventuallyEq.mp (fun h => hn (Or.inl h)) |>.eq_of_nhds
      have hg : g x = 0 := notMem_tsupport_iff_eventuallyEq.mp (fun h => hn (Or.inr h)) |>.eq_of_nhds
      change h x ≠ 0 at hx
      exact hx (by simp [h, hf, hg])
    exact form_le hc (compact hh) hh (testEstimate t a c b hb)
