import OMAStatements.S_mo_243515
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Source: https://mathoverflow.net/questions/243515
Credit: @Midvoy

Subtracting the additive driver leaves a differentiable fast coordinate.
An integrating factor solves its equation for every continuous path, including
Brownian paths. The same integrating factor puts the logistic slow solution
between zero and one. A quarter-Lipschitz estimate controls the error after
averaging the sigmoid against the frozen Gaussian.

For the actual small-time-constant limit, every slow path has speed at most
one. On a window of length `δ`, the fast input therefore oscillates by at most
`|g| * δ` plus the oscillation of the driving path scaled by `|σ|`. The initial
fast value enters with weight `exp (-δ / τ)`. Uniform continuity on a compact
interval and Grönwall's inequality give uniform convergence of the slow paths.
-/

open Set Filter MeasureTheory ProbabilityTheory Real
open scoped Topology Interval

namespace OMA.S_mo_243515

private lemma exp_scale (τ t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ exp (s / τ)) (exp (t / τ) / τ) t := by
  exact ((hasDerivAt_id t).div_const τ).exp.congr_deriv (by simp [div_eq_mul_inv])

private lemma primitive_deriv {b : ℝ → ℝ} (hb : Continuous b) (t : ℝ) :
    HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..r, b s) (b t) t :=
  (hb.integral_hasStrictDerivAt 0 t).hasDerivAt

private lemma response_deriv (τ x₀ : ℝ) {b : ℝ → ℝ} (hb : Continuous b) (t : ℝ) :
    HasDerivAt (response τ x₀ b) ((b t - response τ x₀ b t) / τ) t := by
  have hc : Continuous (fun s ↦ exp (s / τ) * b s / τ) := by fun_prop
  have hm : HasDerivAt (fun s : ℝ ↦ exp (-(s / τ))) (exp (-(t / τ)) * -(1 / τ)) t := by
    simpa using ((hasDerivAt_id t).div_const τ).neg.exp
  apply (hm.mul ((primitive_deriv hc t).const_add x₀)).congr_deriv
  dsimp only [response]
  have hcancel : exp (-(t / τ)) * exp (t / τ) = 1 := by simp [exp_neg]
  linear_combination (b t / τ) * hcancel

private lemma response_cont (τ x₀ : ℝ) {b : ℝ → ℝ} (hb : Continuous b) :
    Continuous (response τ x₀ b) :=
  continuous_iff_continuousAt.mpr fun t ↦ (response_deriv τ x₀ hb t).continuousAt

private lemma response_unique (τ x₀ : ℝ) {b x : ℝ → ℝ}
    (hb : Continuous b) (hx : Continuous x) (h₀ : x 0 = x₀)
    (hd : ∀ t : ℝ, 0 < t → HasDerivAt x ((b t - x t) / τ) t)
    {t : ℝ} (ht : 0 ≤ t) : x t = response τ x₀ b t := by
  have hc : Continuous (fun s ↦ exp (s / τ) * b s / τ) := by fun_prop
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun s ↦ exp (s / τ) * x s) (f' := fun s ↦ exp (s / τ) * b s / τ) ht
    (by fun_prop) (fun s hs ↦ ((exp_scale τ s).mul (hd s hs.1)).congr_deriv (by ring))
    (hc.intervalIntegrable 0 t)
  simp only [zero_div, exp_zero, one_mul, h₀] at key
  rw [response, exp_neg]
  field_simp [Real.exp_ne_zero]
  linarith only [key]

private lemma fast_cont (τ g σ a₀ : ℝ) {w u : ℝ → ℝ}
    (hw : Continuous w) (hu : Continuous u) : Continuous (fast τ g σ a₀ w u) :=
  (continuous_const.mul hw).add (response_cont τ a₀ (by fun_prop))

private lemma coupled_iff (τ g σ u₀ a₀ : ℝ) (f w u a : ℝ → ℝ)
    (hw : Continuous w) (hw₀ : w 0 = 0) (hu : Continuous u) (ha : Continuous a) :
    Coupled τ g σ u₀ a₀ f w u a ↔
    Reduced τ g σ u₀ a₀ f w u ∧ ∀ t : ℝ, 0 ≤ t → a t = fast τ g σ a₀ w u t := by
  let b := fun s ↦ g * u s - σ * w s
  have hb : Continuous b := by dsimp [b]; fun_prop
  constructor
  · rintro ⟨hu₀, ha₀, hd⟩
    have hfast (t : ℝ) (ht : 0 ≤ t) : a t = fast τ g σ a₀ w u t := by
      have h := response_unique τ a₀ (b := b) (x := fun s ↦ a s - σ * w s) hb
        (by fun_prop) (by simp [ha₀, hw₀]) (fun s hs ↦ by
          apply (hd s hs).2.congr_deriv
          dsimp [b]
          ring) ht
      change a t = σ * w t + response τ a₀ b t
      linarith only [h]
    exact ⟨⟨hu₀, fun t ht ↦ by rw [← hfast t ht.le]; exact (hd t ht).1⟩, hfast⟩
  · rintro ⟨⟨hu₀, hu'⟩, he⟩
    refine ⟨hu₀, by simpa [fast, response, hw₀] using he 0 le_rfl, ?_⟩
    intro t ht
    refine ⟨by rw [he t ht.le]; exact hu' t ht, ?_⟩
    have hloc : (fun s ↦ a s - σ * w s) =ᶠ[𝓝 t] response τ a₀ b := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      rw [he s (le_of_lt hs)]
      simp [fast, b]
    have h := (response_deriv τ a₀ hb t).congr_of_eventuallyEq hloc
    apply h.congr_deriv
    rw [he t ht.le]
    dsimp [fast, b]
    ring

private lemma slow_range {u₀ : ℝ} {b u : ℝ → ℝ} (hb : Continuous b) (hu : Continuous u)
    (h₀ : u₀ ∈ Icc (0 : ℝ) 1) (hu₀ : u 0 = u₀) (hbnd : ∀ s, b s ∈ Icc (0 : ℝ) 1)
    (hd : ∀ s : ℝ, 0 < s → HasDerivAt u (-u s + b s) s)
    {t : ℝ} (ht : 0 ≤ t) : u t ∈ Icc (0 : ℝ) 1 := by
  have h := response_unique 1 u₀ hb hu hu₀ (fun s hs ↦ by
    simpa [sub_eq_neg_add] using hd s hs) ht
  have hc : Continuous (fun s ↦ exp s * b s) := continuous_exp.mul hb
  have lower : 0 ≤ ∫ s in (0 : ℝ)..t, exp s * b s :=
    intervalIntegral.integral_nonneg ht fun s _ ↦ mul_nonneg (exp_pos _).le (hbnd s).1
  have upper : (∫ s in (0 : ℝ)..t, exp s * b s) ≤ ∫ s in (0 : ℝ)..t, exp s :=
    intervalIntegral.integral_mono_on ht (hc.intervalIntegrable _ _) (continuous_exp.intervalIntegrable _ _)
      fun s _ ↦ mul_le_of_le_one_right (exp_pos _).le (hbnd s).2
  rw [integral_exp, exp_zero] at upper
  rw [h]
  simp only [response, div_one, exp_neg]
  refine ⟨mul_nonneg (inv_nonneg.mpr (exp_pos t).le) (add_nonneg h₀.1 lower), ?_⟩
  calc
    _ ≤ (exp t)⁻¹ * exp t := mul_le_mul_of_nonneg_left (by linarith [h₀.2]) (inv_nonneg.mpr (exp_pos t).le)
    _ = 1 := inv_mul_cancel₀ (exp_ne_zero _)

private lemma logistic_range (τ g σ u₀ a₀ : ℝ) (w u : ℝ → ℝ)
    (hw : Continuous w) (hu : Continuous u) (h₀ : u₀ ∈ Icc (0 : ℝ) 1)
    (hr : Reduced τ g σ u₀ a₀ sigmoid w u) {t : ℝ} (ht : 0 ≤ t) : u t ∈ Icc (0 : ℝ) 1 :=
  slow_range (continuous_sigmoid.comp (fast_cont τ g σ a₀ hw hu)) hu h₀ hr.1
    (fun _ ↦ ⟨sigmoid_nonneg _, sigmoid_le_one _⟩) hr.2 ht

private lemma sigmoid_lip (x y : ℝ) : |sigmoid x - sigmoid y| ≤ (1 / 4 : ℝ) * |x - y| := by
  apply Convex.norm_image_sub_le_of_norm_deriv_le (s := univ) (𝕜 := ℝ)
    (fun z _ ↦ differentiable_sigmoid z) _ convex_univ (mem_univ y) (mem_univ x)
  intro z _
  rw [deriv_sigmoid, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sigmoid_nonneg z) (sub_nonneg.mpr (sigmoid_le_one z)))]
  nlinarith [sq_nonneg (sigmoid z - 1 / 2)]

private lemma gaussian_abs_le_one :
    (∫ z : ℝ, |z| ∂gaussianReal 0 1) ≤ 1 := by
  let μ := gaussianReal 0 1
  have hid : Integrable (fun z : ℝ ↦ z) μ :=
    memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
  have hsq : Integrable (fun z : ℝ ↦ z ^ 2) μ :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  have hmoment : (∫ z : ℝ, z ^ 2 ∂μ) = 1 := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable] at h
    simpa [μ] using h
  have ha := integral_mono (μ := μ) hid.abs (((integrable_const 1).add hsq).div_const 2)
    (f := fun z : ℝ ↦ |z|) (g := fun z : ℝ ↦ (1 + z ^ 2) / 2) (fun z ↦ by
      nlinarith [sq_nonneg (|z| - 1), sq_abs z])
  simpa [integral_div, integral_add (integrable_const 1) hsq, hmoment, μ] using ha

private lemma frozen_bounds (τ σ m : ℝ) :
    frozenLogistic τ σ m ∈ Icc (0 : ℝ) 1 ∧
      |frozenLogistic τ σ m - sigmoid m| ≤ |σ| * sqrt (τ / 2) / 4 := by
  let μ := gaussianReal 0 1
  let c := σ * sqrt (τ / 2)
  let f := fun z : ℝ ↦ sigmoid (m + c * z)
  have hc : Continuous f := continuous_sigmoid.comp (by fun_prop)
  have hf : Integrable f μ := (integrable_const (1 : ℝ)).mono' hc.aestronglyMeasurable
    (ae_of_all _ fun z ↦ by simpa [f, Real.norm_eq_abs, abs_of_nonneg (sigmoid_nonneg _)] using sigmoid_le_one (m + c * z))
  have hid : Integrable (fun z : ℝ ↦ z) μ :=
    memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
  change (∫ z, f z ∂μ) ∈ Icc (0 : ℝ) 1 ∧ |(∫ z, f z ∂μ) - sigmoid m| ≤ _
  constructor
  · exact ⟨integral_nonneg fun z ↦ sigmoid_nonneg _, by
      simpa [μ] using integral_mono hf (integrable_const (1 : ℝ)) (fun z ↦ sigmoid_le_one (m + c * z))⟩
  · have hconst : ∫ _ : ℝ, sigmoid m ∂μ = sigmoid m := by simp [μ]
    rw [← hconst, ← integral_sub hf (integrable_const _)]
    calc
      _ ≤ ∫ z, |f z - sigmoid m| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ z : ℝ, (|c| / 4) * |z| ∂μ := integral_mono (hf.sub (integrable_const _)).abs
        (hid.abs.const_mul _) (fun z ↦ by
          have h := sigmoid_lip (m + c * z) m
          simp only [add_sub_cancel_left, abs_mul] at h
          dsimp [f]
          linarith)
      _ = (|c| / 4) * ∫ z : ℝ, |z| ∂μ := integral_const_mul _ _
      _ ≤ (|c| / 4) * 1 := mul_le_mul_of_nonneg_left gaussian_abs_le_one (by positivity)
      _ = _ := by
        have hcabs : |c| = |σ| * sqrt (τ / 2) := by
          change |σ * sqrt (τ / 2)| = _
          rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
        rw [hcabs, mul_one]

/-- An interval on which the fast input stays within `e` of a constant
forgets its starting value at the exponential relaxation rate. -/
private lemma tracking {τ s t m e : ℝ} {x b : ℝ → ℝ} (hτ : 0 < τ)
    (hst : s ≤ t) (he : 0 ≤ e) (hx : Continuous x) (hb : Continuous b)
    (hd : ∀ r ∈ Ioo s t, HasDerivAt x ((b r - x r) / τ) r)
    (hband : ∀ r ∈ Icc s t, |b r - m| ≤ e) :
    |x t - m| ≤ exp ((s - t) / τ) * |x s - m| + e := by
  let w := fun r : ℝ ↦ exp (r / τ) / τ
  have hw : Continuous w := by dsimp [w]; fun_prop
  have hwpos (r : ℝ) : 0 ≤ w r := div_nonneg (exp_pos _).le hτ.le
  have hc : Continuous (fun r ↦ w r * (b r - m)) := hw.mul (hb.sub continuous_const)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun r ↦ exp (r / τ) * (x r - m)) (f' := fun r ↦ w r * (b r - m)) hst
    (by fun_prop) (fun r hr ↦ ((exp_scale τ r).mul ((hd r hr).sub_const m)).congr_deriv (by dsimp [w]; ring))
    (hc.intervalIntegrable s t)
  have mass : (∫ r in s..t, w r) = exp (t / τ) - exp (s / τ) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ exp_scale τ r) (hw.intervalIntegrable _ _)
  have hiBound : |∫ r in s..t, w r * (b r - m)| ≤ (exp (t / τ) - exp (s / τ)) * e := by
    calc
      _ ≤ ∫ r in s..t, |w r * (b r - m)| := intervalIntegral.abs_integral_le_integral_abs hst
      _ ≤ ∫ r in s..t, w r * e := intervalIntegral.integral_mono_on hst
        (hc.abs.intervalIntegrable _ _) ((hw.mul continuous_const).intervalIntegrable _ _) (fun r hr ↦ by
          rw [abs_mul, abs_of_nonneg (hwpos r)]
          exact mul_le_mul_of_nonneg_left (hband r hr) (hwpos r))
      _ = _ := by rw [intervalIntegral.integral_mul_const, mass]
  have eq : exp (t / τ) * (x t - m) =
      exp (s / τ) * (x s - m) + ∫ r in s..t, w r * (b r - m) := by linarith only [hi]
  have key := abs_add_le (exp (s / τ) * (x s - m)) (∫ r in s..t, w r * (b r - m))
  rw [← eq] at key
  simp only [abs_mul, abs_of_pos (exp_pos _)] at key
  have id : exp (t / τ) * exp ((s - t) / τ) = exp (s / τ) := by
    rw [← exp_add]; congr 1; ring
  apply le_of_mul_le_mul_left (a := exp (t / τ)) _ (exp_pos _)
  rw [mul_add, ← mul_assoc, id]
  nlinarith only [key, hiBound, mul_nonneg (exp_pos (s / τ)).le he]

private lemma slow_lip {z b : ℝ → ℝ} (hz : Continuous z) (hb : Continuous b)
    (hzrange : ∀ t : ℝ, 0 ≤ t → z t ∈ Icc (0 : ℝ) 1)
    (hbrange : ∀ t : ℝ, 0 ≤ t → b t ∈ Icc (0 : ℝ) 1)
    (hd : ∀ t : ℝ, 0 < t → HasDerivAt z (-z t + b t) t)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : |z t - z s| ≤ t - s := by
  have hc : Continuous (fun r ↦ -z r + b r) := hz.neg.add hb
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := z)
    (f' := fun r ↦ -z r + b r) hst hz.continuousOn
    (fun r hr ↦ hd r (hs.trans_lt hr.1)) (hc.intervalIntegrable s t)
  rw [← key]
  have bd : ∀ r ∈ Ι s t, ‖-z r + b r‖ ≤ (1 : ℝ) := by
    intro r hr
    rw [uIoc_of_le hst] at hr
    have hn := hs.trans hr.1.le
    rcases hzrange r hn with ⟨hz₁, hz₂⟩
    rcases hbrange r hn with ⟨hb₁, hb₂⟩
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst)] using
    intervalIntegral.norm_integral_le_of_norm_le_const bd

private lemma fast_error {τ g σ u₀ a₀ T δ M ω : ℝ} {w u a : ℝ → ℝ}
    (hτ : 0 < τ) (hδ : 0 < δ) (hM : 0 ≤ M) (hω : 0 ≤ ω)
    (hw : Continuous w) (hw₀ : w 0 = 0) (hu : Continuous u) (ha : Continuous a)
    (hcoup : Coupled τ g σ u₀ a₀ sigmoid w u a)
    (hu₁ : ∀ t : ℝ, 0 ≤ t → u t ∈ Icc (0 : ℝ) 1)
    (huLip : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → |u t - u s| ≤ t - s)
    (hwb : ∀ r ∈ Icc 0 T, |w r| ≤ M)
    (hmod : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, |s - t| ≤ δ → |w s - w t| ≤ ω)
    {r : ℝ} (hr : r ∈ Icc δ T) :
    |a r - g * u r| ≤ exp (-δ / τ) * (|a₀| + 2 * (|g| + |σ| * M)) + (|g| * δ + |σ| * ω) := by
  let b := fun s ↦ g * u s - σ * w s
  let x := fun s ↦ a s - σ * w s
  let B := |g| + |σ| * M
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hb : Continuous b := by dsimp [b]; fun_prop
  have hx : Continuous x := by dsimp [x]; fun_prop
  have hd {s : ℝ} (hs : 0 < s) : HasDerivAt x ((b s - x s) / τ) s := by
    apply (hcoup.2.2 s hs).2.congr_deriv
    dsimp [b, x]; ring
  have hbnd {s : ℝ} (hs : s ∈ Icc 0 T) : |b s| ≤ B := by
    calc
      _ ≤ |g * u s| + |σ * w s| := abs_sub _ _
      _ ≤ B := by
        simp only [abs_mul, B]
        have hU : |u s| ≤ 1 := (abs_of_nonneg (hu₁ s hs.1).1).trans_le (hu₁ s hs.1).2
        exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hU)
          (mul_le_mul_of_nonneg_left (hwb s hs) (abs_nonneg _))
  have hxnd {s : ℝ} (hs : s ∈ Icc 0 T) : |x s| ≤ |a₀| + B := by
    have h := tracking (s := 0) (t := s) (m := 0) hτ hs.1 hB hx hb (fun v hv ↦ hd hv.1)
      (fun v hv ↦ by simpa using hbnd ⟨hv.1, hv.2.trans hs.2⟩)
    have hx₀ : x 0 = a₀ := by simp [x, hw₀, hcoup.2.1]
    simp only [sub_zero, hx₀, zero_sub] at h
    exact h.trans (add_le_add (mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.1) hτ.le))) le_rfl)
  have hrs : 0 ≤ r - δ := sub_nonneg.mpr hr.1
  have hsr : r - δ ≤ r := sub_le_self _ hδ.le
  have hrt : r ∈ Icc 0 T := ⟨hδ.le.trans hr.1, hr.2⟩
  have htrack := tracking (x := x) (b := b) (s := r - δ) (t := r) (m := b r)
    (e := |g| * δ + |σ| * ω) hτ hsr (by positivity) hx hb (fun v hv ↦ hd (hrs.trans_lt hv.1))
    (fun v hv ↦ by
      have hvT : v ∈ Icc 0 T := ⟨hrs.trans hv.1, hv.2.trans hr.2⟩
      have hnear : |v - r| ≤ δ := by rw [abs_of_nonpos (sub_nonpos.mpr hv.2)]; linarith [hv.1]
      have hU : |u v - u r| ≤ δ := by
        rw [abs_sub_comm]
        exact (huLip hvT.1 hv.2).trans (by linarith [hv.1])
      calc
        |b v - b r| = |g * (u v - u r) - σ * (w v - w r)| := by congr 1; dsimp [b]; ring
        _ ≤ _ := abs_sub _ _
        _ ≤ _ := by
          simp only [abs_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left hU (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (hmod v hvT r hrt hnear) (abs_nonneg _)))
  have hstart : |x (r - δ) - b r| ≤ |a₀| + 2 * B := by
    have h := abs_sub (x (r - δ)) (b r)
    linarith [hxnd ⟨hrs, hsr.trans hr.2⟩, hbnd hrt]
  rw [show r - δ - r = -δ by ring] at htrack
  rw [show a r - g * u r = x r - b r by dsimp [x, b]; ring]
  exact htrack.trans (add_le_add (mul_le_mul_of_nonneg_left hstart (exp_pos _).le) le_rfl)

private lemma slow_error {g u₀ T δ E : ℝ} {u a v : ℝ → ℝ}
    (hδ : 0 < δ) (hE : 0 ≤ E) (hu : Continuous u) (hv : Continuous v)
    (hu₀ : u 0 = u₀) (hv₀ : v 0 = u₀)
    (hu' : ∀ t : ℝ, 0 < t → HasDerivAt u (-u t + sigmoid (a t)) t)
    (hv' : ∀ t : ℝ, 0 < t → HasDerivAt v (-v t + sigmoid (g * v t)) t)
    (huLip : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → |u t - u s| ≤ t - s)
    (hvLip : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → |v t - v s| ≤ t - s)
    (htrack : ∀ r ∈ Icc δ T, |a r - g * u r| ≤ E)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    |u t - v t| ≤ exp ((1 + |g|) * T) * (2 * δ + E) := by
  let K := 1 + |g|
  let D := fun r ↦ -u r + sigmoid (a r) - (-v r + sigmoid (g * v r))
  have hK : 1 ≤ K := by dsimp [K]; linarith [abs_nonneg g]
  have hKp : 0 < K := by linarith
  have hbound (r : ℝ) (hr : 0 ≤ r) : |u r - v r| ≤ 2 * r := by
    have h := abs_sub_le (u r) u₀ (v r)
    rw [abs_sub_comm u₀ (v r)] at h
    have h₁ := huLip le_rfl hr
    have h₂ := hvLip le_rfl hr
    rw [hu₀, sub_zero] at h₁
    rw [hv₀, sub_zero] at h₂
    linarith
  have h1 : 1 ≤ exp (K * T) := one_le_exp_iff.mpr (mul_nonneg hKp.le (ht.1.trans ht.2))
  by_cases hsmall : t ≤ δ
  · calc
      _ ≤ 2 * t := hbound t ht.1
      _ ≤ 2 * δ + E := by linarith
      _ ≤ _ := le_mul_of_one_le_left (by positivity) h1
  have hδt := le_of_lt (lt_of_not_ge hsmall)
  have hD (r : ℝ) (hr : r ∈ Ico δ t) : |D r| ≤ K * |u r - v r| + E := by
    have H := htrack r ⟨hr.1, hr.2.le.trans ht.2⟩
    have Hl : |sigmoid (a r) - sigmoid (g * v r)| ≤ |a r - g * v r| :=
      (sigmoid_lip _ _).trans (mul_le_of_le_one_left (abs_nonneg _) (by norm_num))
    have Hg : |g * u r - g * v r| = |g| * |u r - v r| := by rw [← mul_sub, abs_mul]
    have Hs := abs_sub_le (a r) (g * u r) (g * v r)
    rw [Hg] at Hs
    have heq : D r = -(u r - v r) + (sigmoid (a r) - sigmoid (g * v r)) := by dsimp [D]; ring
    rw [heq]
    have Hz := abs_add_le (-(u r - v r)) (sigmoid (a r) - sigmoid (g * v r))
    rw [abs_neg] at Hz
    dsimp [K]
    linarith only [Hz, Hl, Hs, H]
  have hd (r : ℝ) (hr : r ∈ Ico δ t) :
      HasDerivWithinAt (fun s ↦ u s - v s) (D r) (Ici r) r :=
    ((hu' r (hδ.trans_le hr.1)).sub (hv' r (hδ.trans_le hr.1))).hasDerivWithinAt
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le (K := K)
    (hu.sub hv).continuousOn hd (hbound δ hδ.le) hD t (right_mem_Icc.mpr hδt)
  rw [gronwallBound_of_K_ne_0 hKp.ne'] at hgr
  have hex : exp (K * (t - δ)) ≤ exp (K * T) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((sub_le_self t hδ.le).trans ht.2) hKp.le)
  have hEK : E / K ≤ E := div_le_self hE hK
  have hge : 0 ≤ exp (K * (t - δ)) - 1 := sub_nonneg.mpr
    (one_le_exp_iff.mpr (mul_nonneg hKp.le (sub_nonneg.mpr hδt)))
  change |u t - v t| ≤ _ at hgr
  calc
    _ ≤ _ := hgr
    _ ≤ (2 * δ) * exp (K * T) + E * exp (K * T) := add_le_add
      (mul_le_mul_of_nonneg_left hex (by positivity))
      (mul_le_mul hEK ((sub_le_self _ zero_le_one).trans hex) hge hE)
    _ = _ := by ring


private theorem adiabatic_limit : AdiabaticLimit := by
  intro g σ u₀ a₀ w v hw hw₀ hv hu₀ hv₀ hv' T hT ε hε
  obtain ⟨p, _, hp⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT.le) hw.abs.continuousOn
  let M := |w p|
  let B := |a₀| + 2 * (|g| + |σ| * M)
  let C := exp ((1 + |g|) * T)
  let ρ := ε / (4 * C)
  let ω := ρ / (1 + |σ|)
  have hM : 0 ≤ M := abs_nonneg _
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hC : 0 < C := exp_pos _
  have hρ : 0 < ρ := div_pos hε (by positivity)
  have hω : 0 < ω := div_pos hρ (by positivity)
  have hscale : C * (4 * ρ) = ε := by dsimp [ρ]; field_simp
  have hσ : |σ| * ω ≤ ρ := by
    have H : (1 + |σ|) * ω = ρ := by dsimp [ω]; field_simp
    nlinarith only [H, hω]
  obtain ⟨r, hr, hrmod⟩ := Metric.uniformContinuousOn_iff_le.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (0 : ℝ) T) hw.continuousOn) ω hω
  let δ := min r (ρ / (2 + |g|))
  have hδ : 0 < δ := lt_min hr (div_pos hρ (by positivity))
  have hδscale : (2 + |g|) * δ ≤ ρ := by
    have H := (le_div_iff₀ (by positivity : 0 < 2 + |g|)).mp (min_le_right r (ρ / (2 + |g|)))
    simpa [δ, mul_comm] using H
  have hmod (s : ℝ) (hs : s ∈ Icc 0 T) (t : ℝ) (ht : t ∈ Icc 0 T) (hst : |s - t| ≤ δ) :
      |w s - w t| ≤ ω := by
    exact hrmod s hs t ht (hst.trans (min_le_left _ _))
  have hwb (s : ℝ) (hs : s ∈ Icc 0 T) : |w s| ≤ M := hp hs
  have hBp : 0 < 1 + B := by linarith
  refine ⟨δ * ρ / (1 + B), div_pos (mul_pos hδ hρ) hBp, ?_⟩
  intro τ hτ u a hu ha hc t ht
  have htail : exp (-δ / τ) * B ≤ ρ := by
    have he : exp (-δ / τ) ≤ τ / δ := by
      rw [neg_div, exp_neg, inv_eq_one_div, div_le_div_iff₀ (exp_pos _) hδ]
      have hrx : δ / τ ≤ exp (δ / τ) := by linarith only [add_one_le_exp (δ / τ)]
      have H := (div_le_iff₀ hτ.1).mp hrx
      linarith only [H]
    have H := (lt_div_iff₀ hBp).mp hτ.2
    calc
      _ ≤ (τ / δ) * B := mul_le_mul_of_nonneg_right he hB
      _ = τ * B / δ := by ring
      _ ≤ ρ := (div_le_iff₀ hδ).mpr (by nlinarith only [H, hτ.1])
  have hsig (x : ℝ) : sigmoid x ∈ Icc (0 : ℝ) 1 := ⟨sigmoid_nonneg x, sigmoid_le_one x⟩
  have hcu : Continuous (fun s ↦ sigmoid (a s)) := continuous_sigmoid.comp ha
  have hcv : Continuous (fun s ↦ sigmoid (g * v s)) := continuous_sigmoid.comp (continuous_const.mul hv)
  have hu' (s : ℝ) (hs : 0 < s) := (hc.2.2 s hs).1
  have hur (s : ℝ) (hs : 0 ≤ s) := slow_range hcu hu hu₀ hc.1 (fun x ↦ hsig _) hu' hs
  have hvr (s : ℝ) (hs : 0 ≤ s) := slow_range hcv hv hu₀ hv₀ (fun x ↦ hsig _) hv' hs
  have huL {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :=
    slow_lip hu hcu hur (fun x _ ↦ hsig _) hu' hs hst
  have hvL {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :=
    slow_lip hv hcv hvr (fun x _ ↦ hsig _) hv' hs hst
  let E := exp (-δ / τ) * B + (|g| * δ + |σ| * ω)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have htr (s : ℝ) (hs : s ∈ Icc δ T) : |a s - g * u s| ≤ E :=
    fast_error hτ.1 hδ hM hω.le hw hw₀ hu ha hc hur huL hwb hmod hs
  have hsl := slow_error hδ hE hu hv hc.1 hv₀ hu' hv' huL hvL htr ht
  have hsmall : 2 * δ + E < 4 * ρ := by
    dsimp [E]
    linarith only [htail, hδscale, hσ, hρ]
  exact hsl.trans_lt ((mul_lt_mul_of_pos_left hsmall hC).trans_eq hscale)

end OMA.S_mo_243515

open OMA.S_mo_243515 in
theorem OMA.solution : type_of% @OMA.S_mo_243515.main := by
  refine ⟨fun τ g σ u₀ a₀ f w u a _ ↦ coupled_iff τ g σ u₀ a₀ f w u a, ?_,
    fun τ g σ u₀ a₀ w u _ hw hu h₀ hr t ht ↦ logistic_range τ g σ u₀ a₀ w u hw hu h₀ hr ht,
    fun τ σ m _ ↦ frozen_bounds τ σ m, adiabatic_limit⟩
  intro τ g σ u₀ a₀ f w u _ hw hw₀ hu
  constructor
  · intro hr
    exact ⟨fast τ g σ a₀ w u, fast_cont τ g σ a₀ hw hu,
      (coupled_iff τ g σ u₀ a₀ f w u _ hw hw₀ hu (fast_cont τ g σ a₀ hw hu)).2 ⟨hr, fun _ _ ↦ rfl⟩⟩
  · rintro ⟨a, ha, hc⟩
    exact ((coupled_iff τ g σ u₀ a₀ f w u a hw hw₀ hu ha).1 hc).1
