import OMAStatements.S_mo_401407
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LSeries.Dirichlet

-- Problem: Short proof of the error bound in PNT assuming a zero-free strip?
-- Upstream: formal-conjectures statements/mo-401407.lean:0 (declaration OMA.S_mo_401407.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Filter Asymptotics MeasureTheory Topology Set

namespace OMA.Sol401407

/-- Chebyshev-type linear bound: `ψ x ≤ 7 x` for `x ≥ 1`. -/
lemma psi_le_seven_mul {x : ℝ} (hx : 1 ≤ x) : Chebyshev.psi x ≤ 7 * x := by
  have hx0 : 0 < x := by linarith
  have h1 := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hx
  have h2 := Chebyshev.theta_le_log4_mul_x hx0.le
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hlogs : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hs
  have hlogx : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [Real.log_sqrt hx0.le]; ring
  have hlog : Real.log x ≤ 2 * Real.sqrt x := by linarith
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
  have h3 : 2 * Real.sqrt x * Real.log x ≤ 4 * x := by
    have := mul_le_mul_of_nonneg_left hlog (by positivity : (0:ℝ) ≤ 2 * Real.sqrt x)
    nlinarith
  have h4 : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
    linarith
  have h5 : Chebyshev.psi x ≤ Chebyshev.theta x + 4 * x := by
    have := (abs_le.mp h1).2
    linarith
  nlinarith

/-- The easy range `1 ≤ a`: the trivial bound `ψ x = O(x)` suffices. -/
lemma case_one_le (a : ℝ) (ha : 1 ≤ a) (ε : ℝ) (hε : 0 < ε) :
    IsBigO atTop (fun x : ℝ => Chebyshev.psi x - x) (fun x : ℝ => x ^ (a + ε)) := by
  refine IsBigO.of_bound 8 ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := by linarith
  have hp := psi_le_seven_mul hx
  have hn := Chebyshev.psi_nonneg x
  have hxr : x ≤ x ^ (a + ε) := by
    have := Real.rpow_le_rpow_of_exponent_le hx (by linarith : (1:ℝ) ≤ a + ε)
    simpa using this
  have hpos : 0 < x ^ (a + ε) := Real.rpow_pos_of_pos hx0 _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos, abs_le]
  constructor <;> nlinarith

/-- Borel-Caratheodory inequality on a disk via Schwarz lemma. -/
lemma borel_caratheodory {h : ℂ → ℂ} {c : ℂ} {R M : ℝ}
    (hR : 0 < R) (hM : 0 < M)
    (hh : DifferentiableOn ℂ h (Metric.ball c R))
    (hc : h c = 0)
    (hre : ∀ z ∈ Metric.ball c R, (h z).re < M)
    {z : ℂ} (hz : z ∈ Metric.ball c R) :
    ‖h z‖ ≤ 2 * ‖z - c‖ / (R - ‖z - c‖) * M := by
  let φ : ℂ → ℂ := fun w => h w / ((2 * M : ℂ) - h w)
  have hden_ne : ∀ w ∈ Metric.ball c R, (2 * M : ℂ) - h w ≠ 0 := by
    intro w hw h0
    have h1 := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.ofReal_re,
      Complex.im_ofNat, Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at h1
    linarith [hre w hw]
  have hφ_lt : ∀ w ∈ Metric.ball c R, ‖φ w‖ < 1 := by
    intro w hw
    have hd : 0 < ‖(2 * M : ℂ) - h w‖ := norm_pos_iff.mpr (hden_ne w hw)
    dsimp only [φ]
    rw [norm_div, div_lt_one hd]
    have hsq : ‖h w‖ ^ 2 < ‖(2 * M : ℂ) - h w‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im]
      nlinarith [hre w hw]
    nlinarith [norm_nonneg (h w), norm_nonneg ((2 * M : ℂ) - h w)]
  have hφ_diff : DifferentiableOn ℂ φ (Metric.ball c R) :=
    hh.div ((differentiableOn_const _).sub hh) hden_ne
  have hφ_c : φ c = 0 := by simp [φ, hc]
  have hφ_maps : Set.MapsTo φ (Metric.ball c R) (Metric.closedBall (φ c) 1) := by
    intro w hw
    rw [hφ_c, Metric.mem_closedBall, dist_zero_right]
    exact (hφ_lt w hw).le
  have hschwarz : ‖φ z‖ ≤ 1 / R * ‖z - c‖ := by
    have := Complex.dist_le_div_mul_dist_of_mapsTo_ball hφ_diff hφ_maps hz
    simpa [hφ_c, dist_eq_norm] using this
  have hzR : ‖z - c‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  have hdenz : (2 * M : ℂ) - h z ≠ 0 := hden_ne z hz
  have hmul : h z * (1 + φ z) = (2 * M : ℂ) * φ z := by
    dsimp only [φ]
    field_simp [hdenz]
    ring
  have h1 : 1 - ‖φ z‖ ≤ ‖1 + φ z‖ := by
    have := norm_sub_le (1 + φ z) (φ z)
    simp only [add_sub_cancel_right, norm_one] at this
    linarith
  have h2 : (R - ‖z - c‖) / R ≤ ‖1 + φ z‖ := by
    have : 1 - 1 / R * ‖z - c‖ = (R - ‖z - c‖) / R := by field_simp [hR.ne']
    linarith
  have h3 : ‖h z‖ * ((R - ‖z - c‖) / R) ≤ ‖h z‖ * ‖1 + φ z‖ :=
    mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
  have h4 : ‖h z‖ * ‖1 + φ z‖ = 2 * M * ‖φ z‖ := by
    rw [← norm_mul, hmul, norm_mul, norm_mul]
    simp [abs_of_pos hM]
  have h5 : ‖h z‖ * ((R - ‖z - c‖) / R) ≤ 2 * M * (1 / R * ‖z - c‖) := by
    have : 2 * M * ‖φ z‖ ≤ 2 * M * (1 / R * ‖z - c‖) :=
      mul_le_mul_of_nonneg_left hschwarz (by positivity)
    linarith
  have hRm : 0 < R - ‖z - c‖ := by linarith
  have hdiv : 0 < (R - ‖z - c‖) / R := div_pos hRm hR
  rw [div_mul_eq_mul_div, le_div_iff₀ hRm]
  have h5' : ‖h z‖ * (R - ‖z - c‖) / R ≤ 2 * ‖z - c‖ * M / R := by
    convert h5 using 1 <;> ring
  exact (div_le_div_iff_of_pos_right hR).mp h5'

/-- Holomorphic logarithm on a ball: if `f` is holomorphic and nonvanishing on `ball c R`,
there is `h` holomorphic on `ball c R` with `h c = 0`, `deriv h = deriv f / f`, and
`f z = f c * exp (h z)`. -/
lemma exists_holomorphic_log_on_ball {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball c R))
    (hf0 : ∀ z ∈ Metric.ball c R, f z ≠ 0) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (Metric.ball c R) ∧ h c = 0 ∧
      (∀ z ∈ Metric.ball c R, deriv h z = deriv f z / f z) ∧
      (∀ z ∈ Metric.ball c R, f z = f c * Complex.exp (h z)) := by
  let φ : ℂ → ℂ := fun w => deriv f w / f w
  have hφ : DifferentiableOn ℂ φ (Metric.ball c R) :=
    (hf.deriv Metric.isOpen_ball).div hf hf0
  have hφ' : DifferentiableOn ℂ (deriv φ) (Metric.ball c R) :=
    hφ.deriv Metric.isOpen_ball
  let h : ℂ → ℂ := fun z => ∫ u in (0 : ℝ)..1, (z - c) * φ (c + (u : ℂ) * (z - c))
  have hc : h c = 0 := by simp [h]
  have hderiv : ∀ z ∈ Metric.ball c R, HasDerivAt h (φ z) z := by
    intro z hz
    have hzR : ‖z - c‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    set r := ‖z - c‖
    set δ := (R - r) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    set ρ := (R + r) / 2
    have hρR : ρ < R := by dsimp [ρ]; linarith
    have hcb_sub : Metric.closedBall c ρ ⊆ Metric.ball c R :=
      Metric.closedBall_subset_ball hρR
    have hcb_comp : IsCompact (Metric.closedBall c ρ) := isCompact_closedBall c ρ
    have hmem_cb : ∀ w ∈ Metric.ball z δ, ∀ u ∈ Set.Icc (0 : ℝ) 1,
        c + (u : ℂ) * (w - c) ∈ Metric.closedBall c ρ := by
      intro w hw u hu
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu.1]
      have hwz : ‖w - z‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      have hwc : ‖w - c‖ ≤ ‖w - z‖ + ‖z - c‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (w - z) (z - c)
      have hwc' : ‖w - c‖ ≤ ρ := by dsimp [ρ, δ, r] at *; linarith
      nlinarith [hu.2, norm_nonneg (w - c)]
    obtain ⟨B1, hB1⟩ := hcb_comp.exists_bound_of_continuousOn
      (hφ.continuousOn.mono hcb_sub)
    obtain ⟨B2, hB2⟩ := hcb_comp.exists_bound_of_continuousOn
      (hφ'.continuousOn.mono hcb_sub)
    set B := max (max B1 0) (max B2 0)
    have hB0 : 0 ≤ B := le_trans (le_max_right _ _) (le_max_left _ _)
    let F : ℂ → ℝ → ℂ := fun w u => (w - c) * φ (c + (u : ℂ) * (w - c))
    let F' : ℂ → ℝ → ℂ := fun w u =>
      φ (c + (u : ℂ) * (w - c)) + (w - c) * (deriv φ (c + (u : ℂ) * (w - c)) * (u : ℂ))
    have hF_deriv : ∀ w ∈ Metric.ball z δ, ∀ u ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun w' => F w' u) (F' w u) w := by
      intro w hw u hu
      have hpt : c + (u : ℂ) * (w - c) ∈ Metric.ball c R := hcb_sub (hmem_cb w hw u hu)
      have hφ_at : HasDerivAt φ (deriv φ (c + (u : ℂ) * (w - c))) (c + (u : ℂ) * (w - c)) :=
        (hφ.differentiableAt (Metric.isOpen_ball.mem_nhds hpt)).hasDerivAt
      have hlin : HasDerivAt (fun w' : ℂ => c + (u : ℂ) * (w' - c)) (u : ℂ) w := by
        have h1 : HasDerivAt (fun w' : ℂ => w' - c) 1 w := (hasDerivAt_id w).sub_const c
        simpa using (h1.const_mul (u : ℂ)).const_add c
      have hcomp : HasDerivAt (fun w' : ℂ => φ (c + (u : ℂ) * (w' - c)))
          (deriv φ (c + (u : ℂ) * (w - c)) * (u : ℂ)) w := by
        simpa [Function.comp_def] using hφ_at.comp w hlin
      have hsub : HasDerivAt (fun w' : ℂ => w' - c) 1 w := (hasDerivAt_id w).sub_const c
      have hmul : HasDerivAt (fun w' : ℂ => (w' - c) * φ (c + (u : ℂ) * (w' - c)))
          (1 * φ (c + (u : ℂ) * (w - c)) + (w - c) * (deriv φ (c + (u : ℂ) * (w - c)) * (u : ℂ))) w :=
        hsub.mul hcomp
      simpa [F, F', one_mul] using hmul
    have hbound : ∀ w ∈ Metric.ball z δ, ∀ u ∈ Set.Icc (0 : ℝ) 1,
        ‖F' w u‖ ≤ B + ρ * B := by
      intro w hw u hu
      have hpt := hmem_cb w hw u hu
      have h1 : ‖φ (c + (u : ℂ) * (w - c))‖ ≤ B :=
        (hB1 _ hpt).trans ((le_max_left _ _).trans (le_max_left _ _))
      have h2 : ‖deriv φ (c + (u : ℂ) * (w - c))‖ ≤ B :=
        (hB2 _ hpt).trans ((le_max_left _ _).trans (le_max_right _ _))
      have hwz : ‖w - z‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      have hwc : ‖w - c‖ ≤ ρ := by
        have := norm_add_le (w - z) (z - c)
        rw [sub_add_sub_cancel] at this
        dsimp [ρ, δ, r] at *; linarith
      have hu_norm : ‖(u : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu.1]; exact hu.2
      have hρ0 : 0 ≤ ρ := by dsimp [ρ, r]; linarith [norm_nonneg (z - c)]
      calc ‖F' w u‖
          ≤ ‖φ (c + (u : ℂ) * (w - c))‖ +
              ‖w - c‖ * (‖deriv φ (c + (u : ℂ) * (w - c))‖ * ‖(u : ℂ)‖) := by
            simpa [F', norm_mul] using
              norm_add_le (φ (c + (u : ℂ) * (w - c)))
                ((w - c) * (deriv φ (c + (u : ℂ) * (w - c)) * (u : ℂ)))
        _ ≤ B + ρ * (B * 1) := by
            gcongr
        _ = B + ρ * B := by ring
    have hF_meas : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable (F w) (volume.restrict (Set.uIoc (0 : ℝ) 1)) := by
      filter_upwards [Metric.ball_mem_nhds z hδ] with w hw
      have hcont : ContinuousOn (F w) (Set.Icc 0 1) := by
        refine continuousOn_const.mul (hφ.continuousOn.comp ?_ ?_)
        · fun_prop
        · intro u hu; exact hcb_sub (hmem_cb w hw u hu)
      exact (hcont.mono (by rw [Set.uIoc_of_le (by norm_num)]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_uIoc
    have hF_int : IntervalIntegrable (F z) volume 0 1 := by
      have hcont : ContinuousOn (F z) (Set.Icc 0 1) := by
        refine continuousOn_const.mul (hφ.continuousOn.comp ?_ ?_)
        · fun_prop
        · intro u hu; exact hcb_sub (hmem_cb z (Metric.mem_ball_self hδ) u hu)
      exact hcont.intervalIntegrable_of_Icc (by norm_num)
    have hF'_meas : AEStronglyMeasurable (F' z) (volume.restrict (Set.uIoc (0 : ℝ) 1)) := by
      have hcont : ContinuousOn (F' z) (Set.Icc 0 1) := by
        have hmap : Set.MapsTo (fun u : ℝ => c + (u : ℂ) * (z - c)) (Set.Icc 0 1) (Metric.ball c R) :=
          fun u hu => hcb_sub (hmem_cb z (Metric.mem_ball_self hδ) u hu)
        refine (hφ.continuousOn.comp (by fun_prop) hmap).add ?_
        exact continuousOn_const.mul ((hφ'.continuousOn.comp (by fun_prop) hmap).mul (by fun_prop))
      exact (hcont.mono (by rw [Set.uIoc_of_le (by norm_num)]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_uIoc
    have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds z hδ) hF_meas hF_int hF'_meas
      (bound := fun _ => B + ρ * B)
      (by
        filter_upwards with u hu w hw
        have hu' : u ∈ Set.Icc (0 : ℝ) 1 := by
          rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
          exact ⟨hu.1.le, hu.2⟩
        exact hbound w hw u hu')
      intervalIntegrable_const
      (by
        filter_upwards with u hu w hw
        have hu' : u ∈ Set.Icc (0 : ℝ) 1 := by
          rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
          exact ⟨hu.1.le, hu.2⟩
        exact hF_deriv w hw u hu')
    have hint_eq : ∫ u in (0 : ℝ)..1, F' z u = φ z := by
      let G : ℝ → ℂ := fun u => (u : ℂ) * φ (c + (u : ℂ) * (z - c))
      have hG_deriv : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt G (F' z u) u := by
        intro u hu
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
        have hpt : c + (u : ℂ) * (z - c) ∈ Metric.ball c R :=
          hcb_sub (hmem_cb z (Metric.mem_ball_self hδ) u hu)
        have hφ_at : HasDerivAt φ (deriv φ (c + (u : ℂ) * (z - c))) (c + (u : ℂ) * (z - c)) :=
          (hφ.differentiableAt (Metric.isOpen_ball.mem_nhds hpt)).hasDerivAt
        have hlin_c : HasDerivAt (fun w : ℂ => c + w * (z - c)) (z - c) (u : ℂ) := by
          simpa using ((hasDerivAt_id (u : ℂ)).mul_const (z - c)).const_add c
        have hcomp_c : HasDerivAt (fun w : ℂ => φ (c + w * (z - c)))
            (deriv φ (c + (u : ℂ) * (z - c)) * (z - c)) (u : ℂ) := by
          simpa [Function.comp_def] using hφ_at.comp (u : ℂ) hlin_c
        have hcomp : HasDerivAt (fun u' : ℝ => φ (c + (u' : ℂ) * (z - c)))
            (deriv φ (c + (u : ℂ) * (z - c)) * (z - c)) u :=
          hcomp_c.comp_ofReal
        have hu1 : HasDerivAt (fun u' : ℝ => (u' : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
        have hmul : HasDerivAt (fun u' : ℝ => (u' : ℂ) * φ (c + (u' : ℂ) * (z - c)))
            (1 * φ (c + (u : ℂ) * (z - c)) +
              (u : ℂ) * (deriv φ (c + (u : ℂ) * (z - c)) * (z - c))) u :=
          hu1.mul hcomp
        exact hmul.congr_deriv (by dsimp [F']; ring)
      have hF'_int : IntervalIntegrable (F' z) volume 0 1 := by
        have hcont : ContinuousOn (F' z) (Set.Icc 0 1) := by
          have hmap : Set.MapsTo (fun u : ℝ => c + (u : ℂ) * (z - c)) (Set.Icc 0 1) (Metric.ball c R) :=
            fun u hu => hcb_sub (hmem_cb z (Metric.mem_ball_self hδ) u hu)
          refine (hφ.continuousOn.comp (by fun_prop) hmap).add ?_
          exact continuousOn_const.mul ((hφ'.continuousOn.comp (by fun_prop) hmap).mul (by fun_prop))
        exact hcont.intervalIntegrable_of_Icc (by norm_num)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hF'_int]
      simp [G]
    simpa [h, F, hint_eq] using hmain.2
  refine ⟨h, fun z hz => (hderiv z hz).differentiableAt.differentiableWithinAt, hc,
    fun z hz => (hderiv z hz).deriv, ?_⟩
  intro z hz
  let g : ℝ → ℂ := fun t => f (c + (t : ℂ) * (z - c)) * Complex.exp (-h (c + (t : ℂ) * (z - c)))
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g 0 t := by
    intro t ht
    have hpt : c + (t : ℂ) * (z - c) ∈ Metric.ball c R := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      have hzR : ‖z - c‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      nlinarith [ht.2, norm_nonneg (z - c)]
    have hlin_c : HasDerivAt (fun w : ℂ => c + w * (z - c)) (z - c) (t : ℂ) := by
      simpa using ((hasDerivAt_id (t : ℂ)).mul_const (z - c)).const_add c
    have hf_at : HasDerivAt f (deriv f (c + (t : ℂ) * (z - c))) (c + (t : ℂ) * (z - c)) :=
      (hf.differentiableAt (Metric.isOpen_ball.mem_nhds hpt)).hasDerivAt
    have hh_at : HasDerivAt h (φ (c + (t : ℂ) * (z - c))) (c + (t : ℂ) * (z - c)) :=
      hderiv _ hpt
    have hf_comp_c : HasDerivAt (fun w : ℂ => f (c + w * (z - c)))
        (deriv f (c + (t : ℂ) * (z - c)) * (z - c)) (t : ℂ) := by
      simpa [Function.comp_def] using hf_at.comp (t : ℂ) hlin_c
    have hf_comp : HasDerivAt (fun t' : ℝ => f (c + (t' : ℂ) * (z - c)))
        (deriv f (c + (t : ℂ) * (z - c)) * (z - c)) t :=
      hf_comp_c.comp_ofReal
    have hh_comp_c : HasDerivAt (fun w : ℂ => -h (c + w * (z - c)))
        (-(φ (c + (t : ℂ) * (z - c)) * (z - c))) (t : ℂ) := by
      have h1 : HasDerivAt (fun w : ℂ => h (c + w * (z - c)))
          (φ (c + (t : ℂ) * (z - c)) * (z - c)) (t : ℂ) := by
        simpa [Function.comp_def] using hh_at.comp (t : ℂ) hlin_c
      exact h1.neg
    have hexp_c : HasDerivAt (fun w : ℂ => Complex.exp (-h (c + w * (z - c))))
        (Complex.exp (-h (c + (t : ℂ) * (z - c))) * (-(φ (c + (t : ℂ) * (z - c)) * (z - c)))) (t : ℂ) := by
      simpa [Function.comp_def] using (Complex.hasDerivAt_exp _).comp (t : ℂ) hh_comp_c
    have hexp : HasDerivAt (fun t' : ℝ => Complex.exp (-h (c + (t' : ℂ) * (z - c))))
        (Complex.exp (-h (c + (t : ℂ) * (z - c))) * (-(φ (c + (t : ℂ) * (z - c)) * (z - c)))) t :=
      hexp_c.comp_ofReal
    have hmul : HasDerivAt g
        ((deriv f (c + (t : ℂ) * (z - c)) * (z - c)) * Complex.exp (-h (c + (t : ℂ) * (z - c))) +
          f (c + (t : ℂ) * (z - c)) *
            (Complex.exp (-h (c + (t : ℂ) * (z - c))) * (-(φ (c + (t : ℂ) * (z - c)) * (z - c))))) t :=
      hf_comp.mul hexp
    refine hmul.congr_deriv ?_
    have hne := hf0 _ hpt
    dsimp [φ]
    field_simp [hne]
    ring
  have hconst : g 1 = g 0 := by
    have h0 : ∫ t in (0 : ℝ)..1, (0 : ℂ) = g 1 - g 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hg_deriv t (by rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht))
        intervalIntegrable_const
    simp only [intervalIntegral.integral_zero] at h0
    exact sub_eq_zero.mp h0.symm
  simp only [g, Complex.ofReal_one, one_mul, add_sub_cancel, Complex.ofReal_zero,
    zero_mul, add_zero, hc, neg_zero, Complex.exp_zero, mul_one] at hconst
  calc f z = f z * Complex.exp (-h z) * Complex.exp (h z) := by
        rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    _ = f c * Complex.exp (h z) := by rw [hconst]

/-- Euler-Maclaurin fractional-part integral for analytic continuation of `riemannZeta`
to `Re s > 0`. -/
noncomputable def zetaFracInt (s : ℂ) : ℂ :=
  ∫ v in Set.Ioi (1 : ℝ), ((Int.fract v : ℝ) : ℂ) * (v : ℂ) ^ (-(s + 1))

/-- Holomorphic continuation of `(s - 1) * riemannZeta s` to `Re s > 0`. -/
noncomputable def zetaMulSubOne (s : ℂ) : ℂ :=
  s - s * (s - 1) * zetaFracInt s

lemma measurable_int_fract : Measurable (Int.fract : ℝ → ℝ) := by
  have hfloor : Measurable (fun v : ℝ => (⌊v⌋ : ℝ)) :=
    (measurable_from_top.comp Int.floor_mono.measurable)
  exact measurable_id.sub hfloor

lemma aestronglyMeasurable_ofReal_cpow_Ioi (w : ℂ) :
    AEStronglyMeasurable (fun v : ℝ => (v : ℂ) ^ w) (volume.restrict (Set.Ioi (1 : ℝ))) := by
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
  intro v hv
  have hv0 : (0 : ℝ) < v := by linarith [Set.mem_Ioi.mp hv]
  exact (Complex.continuousAt_ofReal_cpow_const v w (Or.inr hv0.ne')).continuousWithinAt

lemma norm_zetaFracInt_le {s : ℂ} (hs : 0 < s.re) :
    ‖zetaFracInt s‖ ≤ 1 / s.re := by
  have hbound : ∀ v ∈ Set.Ioi (1 : ℝ),
      ‖((Int.fract v : ℝ) : ℂ) * (v : ℂ) ^ (-(s + 1))‖ ≤ v ^ (-s.re - 1) := by
    intro v hv
    have hv0 : (0 : ℝ) < v := by linarith [Set.mem_Ioi.mp hv]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg v),
      Complex.norm_cpow_eq_rpow_re_of_pos hv0]
    have hre : (-(s + 1)).re = -s.re - 1 := by simp; ring
    rw [hre]
    have hpow : 0 ≤ v ^ (-s.re - 1) := Real.rpow_nonneg hv0.le _
    nlinarith [(Int.fract_lt_one v).le]
  have hint : IntegrableOn (fun v : ℝ => v ^ (-s.re - 1)) (Set.Ioi 1) volume :=
    integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num)
  have hf_meas : AEStronglyMeasurable
      (fun v : ℝ => ((Int.fract v : ℝ) : ℂ) * (v : ℂ) ^ (-(s + 1)))
      (volume.restrict (Set.Ioi (1 : ℝ))) :=
    (Complex.continuous_ofReal.measurable.comp measurable_int_fract).aestronglyMeasurable.mul
      (aestronglyMeasurable_ofReal_cpow_Ioi _)
  calc ‖zetaFracInt s‖
      ≤ ∫ v in Set.Ioi (1 : ℝ), ‖((Int.fract v : ℝ) : ℂ) * (v : ℂ) ^ (-(s + 1))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ v in Set.Ioi (1 : ℝ), v ^ (-s.re - 1) := by
        refine setIntegral_mono_on ?_ hint measurableSet_Ioi hbound
        refine hint.mono' hf_meas.norm ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
        simpa using hbound v hv
    _ = 1 / s.re := by
        rw [integral_Ioi_rpow_of_lt (by linarith) (by norm_num)]
        simp [Real.one_rpow]

lemma differentiableOn_zetaFracInt :
    DifferentiableOn ℂ zetaFracInt {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  have hs₀' : 0 < s₀.re := hs₀
  set δ := s₀.re / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let F : ℂ → ℝ → ℂ := fun s v => ((Int.fract v : ℝ) : ℂ) * (v : ℂ) ^ (-(s + 1))
  let F' : ℂ → ℝ → ℂ := fun s v =>
    ((Int.fract v : ℝ) : ℂ) * ((v : ℂ) ^ (-(s + 1)) * (-Complex.log (v : ℂ)))
  let bound : ℝ → ℝ := fun v => (2 / δ) * v ^ (-δ / 2 - 1)
  have hbound_int : IntegrableOn bound (Set.Ioi 1) volume :=
    (integrableOn_Ioi_rpow_of_lt (by dsimp [δ]; linarith) (by norm_num)).const_mul (2 / δ)
  have hmeas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (F s) (volume.restrict (Set.Ioi 1)) := by
    filter_upwards with s
    exact (Complex.continuous_ofReal.measurable.comp measurable_int_fract).aestronglyMeasurable.mul
      (aestronglyMeasurable_ofReal_cpow_Ioi _)
  have hint : IntegrableOn (F s₀) (Set.Ioi 1) volume := by
    refine (integrableOn_Ioi_rpow_of_lt (by linarith : -s₀.re - 1 < -1) (by norm_num)).mono'
      (hmeas.self_of_nhds) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv0 : (0 : ℝ) < v := by linarith [Set.mem_Ioi.mp hv]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg v),
      Complex.norm_cpow_eq_rpow_re_of_pos hv0]
    have hre : (-(s₀ + 1)).re = -s₀.re - 1 := by simp; ring
    rw [hre]
    nlinarith [(Int.fract_lt_one v).le, Real.rpow_nonneg hv0.le (-s₀.re - 1)]
  have hmeas' : AEStronglyMeasurable (F' s₀) (volume.restrict (Set.Ioi 1)) := by
    exact (Complex.continuous_ofReal.measurable.comp measurable_int_fract).aestronglyMeasurable.mul
      ((aestronglyMeasurable_ofReal_cpow_Ioi _).mul
        (Complex.measurable_log.comp Complex.continuous_ofReal.measurable).neg.aestronglyMeasurable)
  have hderiv : ∀ᵐ v ∂(volume.restrict (Set.Ioi (1 : ℝ))),
      ∀ s ∈ Metric.ball s₀ δ, HasDerivAt (fun s' => F s' v) (F' s v) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv s _
    have hv0 : (0 : ℝ) < v := by linarith [Set.mem_Ioi.mp hv]
    have hvc : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv0.ne'
    have h1 : HasDerivAt (fun s' : ℂ => -(s' + 1)) (-1) s :=
      ((hasDerivAt_id s).add_const 1).neg
    have h2 : HasDerivAt (fun s' : ℂ => (v : ℂ) ^ (-(s' + 1)))
        ((v : ℂ) ^ (-(s + 1)) * Complex.log (v : ℂ) * (-1)) s :=
      h1.const_cpow (Or.inl hvc)
    simpa [F, F', mul_neg, mul_one] using h2.const_mul ((Int.fract v : ℝ) : ℂ)
  have hdom : ∀ᵐ v ∂(volume.restrict (Set.Ioi (1 : ℝ))),
      ∀ s ∈ Metric.ball s₀ δ, ‖F' s v‖ ≤ bound v := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv s hs
    have hv1 : 1 < v := Set.mem_Ioi.mp hv
    have hv0 : 0 < v := by linarith
    have hsre : δ < s.re := by
      have hdist : ‖s - s₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hs
      have := (Complex.abs_re_le_norm (s - s₀)).trans_lt hdist
      rw [Complex.sub_re, abs_lt] at this
      dsimp [δ] at *; linarith
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Int.fract_nonneg v), Complex.norm_cpow_eq_rpow_re_of_pos hv0,
      ← Complex.ofReal_log hv0.le, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg hv1.le)]
    have hre : (-(s + 1)).re = -s.re - 1 := by simp; ring
    rw [hre]
    have hlog : Real.log v ≤ (2 / δ) * v ^ (δ / 2) := by
      have hpos : 0 < v ^ (δ / 2) := Real.rpow_pos_of_pos hv0 _
      have hle := Real.log_le_sub_one_of_pos hpos
      rw [Real.log_rpow hv0] at hle
      have hδ2 : 0 < δ / 2 := by positivity
      have : (δ / 2) * Real.log v ≤ v ^ (δ / 2) := by linarith
      calc Real.log v = (2 / δ) * ((δ / 2) * Real.log v) := by field_simp [hδ.ne']
        _ ≤ (2 / δ) * v ^ (δ / 2) := mul_le_mul_of_nonneg_left this (by positivity)
    have hpow_le : v ^ (-s.re - 1) ≤ v ^ (-δ - 1) :=
      Real.rpow_le_rpow_of_exponent_le hv1.le (by linarith)
    have hpow_mul : v ^ (-δ - 1) * v ^ (δ / 2) = v ^ (-δ / 2 - 1) := by
      rw [← Real.rpow_add hv0]; congr 1; ring
    have hlog0 : 0 ≤ Real.log v := Real.log_nonneg hv1.le
    have hpow0 : 0 ≤ v ^ (-s.re - 1) := Real.rpow_nonneg hv0.le _
    have hfr1 : Int.fract v ≤ 1 := (Int.fract_lt_one v).le
    calc Int.fract v * (v ^ (-s.re - 1) * Real.log v)
        ≤ 1 * (v ^ (-δ - 1) * ((2 / δ) * v ^ (δ / 2))) := by
          refine mul_le_mul hfr1 (mul_le_mul hpow_le hlog hlog0 (Real.rpow_nonneg hv0.le _))
            (mul_nonneg hpow0 hlog0) (by norm_num)
      _ = (2 / δ) * (v ^ (-δ - 1) * v ^ (δ / 2)) := by ring
      _ = bound v := by dsimp [bound]; rw [hpow_mul]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds s₀ hδ) hmeas hint hmeas' hdom hbound_int hderiv).2.differentiableAt.differentiableWithinAt

lemma differentiableOn_zetaMulSubOne :
    DifferentiableOn ℂ zetaMulSubOne {s : ℂ | 0 < s.re} := by
  unfold zetaMulSubOne
  refine differentiableOn_id.sub ((differentiableOn_id.mul (differentiableOn_id.sub (differentiableOn_const 1))).mul
    differentiableOn_zetaFracInt)

lemma zetaMulSubOne_eq_mul_riemannZeta_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    zetaMulSubOne s = (s - 1) * riemannZeta s := by
  have hs0 : s ≠ 0 := by
    intro h; rw [h] at hs; simp at hs; linarith
  have hs1 : s ≠ 1 := by
    intro h; rw [h] at hs; simp at hs
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  let F : ℝ → ℂ := fun v => ((Int.fract v : ℝ) : ℂ) * (v : ℂ) ^ (-(s + 1))
  have hF_int : IntegrableOn F (Set.Ioi 1) volume := by
    refine (integrableOn_Ioi_rpow_of_lt (by linarith : -s.re - 1 < -1) (by norm_num)).mono'
      ((Complex.continuous_ofReal.measurable.comp measurable_int_fract).aestronglyMeasurable.mul
        (aestronglyMeasurable_ofReal_cpow_Ioi _)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv0 : (0 : ℝ) < v := by linarith [Set.mem_Ioi.mp hv]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg v),
      Complex.norm_cpow_eq_rpow_re_of_pos hv0]
    have hre : (-(s + 1)).re = -s.re - 1 := by simp; ring
    rw [hre]
    nlinarith [(Int.fract_lt_one v).le, Real.rpow_nonneg hv0.le (-s.re - 1)]
  have hpiece : ∀ n : ℕ,
      s * ∫ v in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), F v =
        (((n + 2 : ℕ) : ℂ) ^ (1 - s) - ((n + 1 : ℕ) : ℂ) ^ (1 - s)) / (1 - s) -
          ((n + 2 : ℕ) : ℂ) ^ (-s) := by
    intro n
    have hcongr : ∫ v in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), F v =
        ∫ v in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ),
          ((v : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) * (v : ℂ) ^ (-(s + 1))) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hlt : ((n + 1 : ℕ) : ℝ) < ((n + 2 : ℕ) : ℝ) := by push_cast; linarith
      have hae : ∀ᵐ v ∂volume, v ≠ ((n + 2 : ℕ) : ℝ) := by
        rw [ae_iff]; simp
      filter_upwards [hae] with v hv hmem
      rw [Set.uIoc_of_le hlt.le] at hmem
      have hv_lt : v < ((n + 2 : ℕ) : ℝ) := lt_of_le_of_ne hmem.2 hv
      have hfloor : ⌊v⌋ = (n + 1 : ℤ) := by
        rw [Int.floor_eq_iff]
        have h1 : ((n : ℝ) + 1) ≤ v := by exact_mod_cast hmem.1.le
        have h2 : v < ((n : ℝ) + 2) := by exact_mod_cast hv_lt
        push_cast
        constructor <;> linarith
      have hfract : Int.fract v = v - ((n + 1 : ℕ) : ℝ) := by
        rw [Int.fract, hfloor]; push_cast; ring
      have hv0 : (0 : ℝ) < v := by
        have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        linarith [hmem.1]
      have hvc : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv0.ne'
      dsimp only [F]
      rw [hfract]
      push_cast
      have hpow : (v : ℂ) * (v : ℂ) ^ (-(s + 1)) = (v : ℂ) ^ (-s) := by
        calc (v : ℂ) * (v : ℂ) ^ (-(s + 1))
            = (v : ℂ) ^ (1 : ℂ) * (v : ℂ) ^ (-(s + 1)) := by rw [Complex.cpow_one]
          _ = (v : ℂ) ^ ((1 : ℂ) + -(s + 1)) := (Complex.cpow_add _ _ hvc).symm
          _ = (v : ℂ) ^ (-s) := by congr 1; ring
      linear_combination hpow
    rw [hcongr]
    let G : ℝ → ℂ := fun v => (v : ℂ) ^ (1 - s) / (1 - s) + ((n + 1 : ℕ) : ℂ) * (v : ℂ) ^ (-s) / s
    have hG_deriv : ∀ v ∈ Set.uIcc (((n + 1 : ℕ) : ℝ)) (((n + 2 : ℕ) : ℝ)),
        HasDerivAt G ((v : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) * (v : ℂ) ^ (-(s + 1))) v := by
      intro v hv
      have hle : ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by push_cast; linarith
      rw [Set.uIcc_of_le hle] at hv
      have hv0 : 0 < v := by
        have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        linarith [hv.1]
      have hslit : (v : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hv0
      have hcpow_deriv : ∀ c : ℂ, HasDerivAt (fun v' : ℝ => (v' : ℂ) ^ c)
          (c * (v : ℂ) ^ (c - 1)) v := by
        intro c
        have h0 : HasDerivAt (fun w : ℂ => w ^ c) (c * (v : ℂ) ^ (c - 1) * 1) (v : ℂ) :=
          (hasDerivAt_id (v : ℂ)).cpow_const hslit
        simpa [mul_one] using h0.comp_ofReal
      have h1 := hcpow_deriv (1 - s)
      have h2 := hcpow_deriv (-s)
      have h3 := (h1.div_const (1 - s)).add ((h2.const_mul ((n + 1 : ℕ) : ℂ)).div_const s)
      refine h3.congr_deriv ?_
      have hsub1 : (1 - s) - 1 = -s := by ring
      have hsub2 : -s - 1 = -(s + 1) := by ring
      rw [hsub1, hsub2]
      field_simp [hs0, h1s]
      ring
    have hint_rhs : IntervalIntegrable
        (fun v : ℝ => (v : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) * (v : ℂ) ^ (-(s + 1)))
        volume ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ) := by
      have hle : ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by push_cast; linarith
      refine ContinuousOn.intervalIntegrable_of_Icc hle ?_
      intro v hv
      have hv0 : 0 < v := by
        have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        linarith [hv.1]
      have hslit : (v : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hv0
      exact ((Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hv0.ne')).sub
        (continuousAt_const.mul (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hv0.ne')))).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hint_rhs]
    dsimp only [G]
    have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hn2 : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (n + 1))
    have hpow1 : ((n + 1 : ℕ) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s) = ((n + 1 : ℕ) : ℂ) ^ (1 - s) := by
      calc ((n + 1 : ℕ) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s)
          = ((n + 1 : ℕ) : ℂ) ^ (1 : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s) := by rw [Complex.cpow_one]
        _ = ((n + 1 : ℕ) : ℂ) ^ ((1 : ℂ) + -s) := (Complex.cpow_add _ _ hn1).symm
        _ = ((n + 1 : ℕ) : ℂ) ^ (1 - s) := by rw [sub_eq_add_neg]
    have hpow2 : ((n + 1 : ℕ) : ℂ) * ((n + 2 : ℕ) : ℂ) ^ (-s) =
        ((n + 2 : ℕ) : ℂ) ^ (1 - s) - ((n + 2 : ℕ) : ℂ) ^ (-s) := by
      have hsplit : ((n + 1 : ℕ) : ℂ) = ((n + 2 : ℕ) : ℂ) - 1 := by push_cast; ring
      rw [hsplit, sub_mul, one_mul]
      congr 1
      calc ((n + 2 : ℕ) : ℂ) * ((n + 2 : ℕ) : ℂ) ^ (-s)
          = ((n + 2 : ℕ) : ℂ) ^ (1 : ℂ) * ((n + 2 : ℕ) : ℂ) ^ (-s) := by rw [Complex.cpow_one]
        _ = ((n + 2 : ℕ) : ℂ) ^ ((1 : ℂ) + -s) := (Complex.cpow_add _ _ hn2).symm
        _ = ((n + 2 : ℕ) : ℂ) ^ (1 - s) := by rw [sub_eq_add_neg]
    field_simp [hs0, h1s]
    linear_combination (1 - s) * hpow2 - (1 - s) * hpow1
  have hsum : ∀ N : ℕ,
      s * ∫ v in (1 : ℝ)..((N + 1 : ℕ) : ℝ), F v =
        (((N + 1 : ℕ) : ℂ) ^ (1 - s) - 1) / (1 - s) -
          ∑ n ∈ Finset.range N, ((n + 2 : ℕ) : ℂ) ^ (-s) := by
    intro N
    have hadj : ∑ n ∈ Finset.range N, ∫ v in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), F v =
        ∫ v in (1 : ℝ)..((N + 1 : ℕ) : ℝ), F v := by
      have h := intervalIntegral.sum_integral_adjacent_intervals (a := fun n : ℕ => ((n + 1 : ℕ) : ℝ))
        (f := F) (μ := volume) (n := N) (by
          intro k _
          have hle : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 + 1 : ℕ) : ℝ) := by push_cast; linarith
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
          refine hF_int.mono_set ?_
          intro v hv
          have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
          exact Set.mem_Ioi.mpr (lt_of_le_of_lt this hv.1))
      simpa [add_assoc, show (1 : ℕ) + 1 = 2 by rfl] using h
    rw [← hadj, Finset.mul_sum]
    simp_rw [hpiece]
    rw [Finset.sum_sub_distrib, ← Finset.sum_div]
    congr 1
    congr 1
    have htele := Finset.sum_range_sub (fun k : ℕ => ((k + 1 : ℕ) : ℂ) ^ (1 - s)) N
    simpa [Nat.cast_add, Nat.cast_one, add_assoc, show (1 : ℂ) + 1 = 2 by norm_num] using htele
  have hlim_lhs : Tendsto (fun N : ℕ => s * ∫ v in (1 : ℝ)..((N + 1 : ℕ) : ℝ), F v)
      atTop (𝓝 (s * zetaFracInt s)) := by
    have h1 : Tendsto (fun x : ℝ => ∫ v in (1 : ℝ)..x, F v) atTop (𝓝 (zetaFracInt s)) :=
      intervalIntegral_tendsto_integral_Ioi 1 hF_int tendsto_id
    have h2 : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    exact (h1.comp h2).const_mul s
  have hlim_pow : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℂ) ^ (1 - s)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun N : ℕ => ‖((N + 1 : ℕ) : ℂ) ^ (1 - s)‖) =
        fun N : ℕ => ((N + 1 : ℕ) : ℝ) ^ (1 - s.re) := by
      ext N
      have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      have hcast : (((N + 1 : ℕ) : ℝ) : ℂ) = ((N + 1 : ℕ) : ℂ) := by push_cast; rfl
      rw [← hcast, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
      simp
    rw [hnorm]
    have ht := (tendsto_rpow_neg_atTop (by linarith : 0 < s.re - 1)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa [Function.comp_def, Nat.cast_add, Nat.cast_one,
      show -(s.re - 1) = 1 - s.re by ring] using ht
  have hlim_sum : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, ((n + 2 : ℕ) : ℂ) ^ (-s))
      atTop (𝓝 (riemannZeta s - 1)) := by
    have hzeta := zeta_eq_tsum_one_div_nat_add_one_cpow hs
    have hsumm : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ s) := by
      have h1 := (Complex.summable_one_div_nat_cpow.mpr hs).comp_injective Nat.succ_injective
      simpa [Function.comp_def, Nat.cast_succ] using h1
    have htsum : HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℂ) ^ (-s)) (riemannZeta s) := by
      rw [hzeta]
      convert hsumm.hasSum using 1
      ext n
      rw [Complex.cpow_neg, one_div]
      push_cast; rfl
    have hshift : HasSum (fun n : ℕ => ((n + 2 : ℕ) : ℂ) ^ (-s)) (riemannZeta s - 1) := by
      have h0 : ((0 + 1 : ℕ) : ℂ) ^ (-s) = 1 := by simp
      have := (hasSum_nat_add_iff' 1).mpr htsum
      simpa [Finset.sum_range_one, h0, add_assoc] using this
    exact hshift.tendsto_sum_nat
  have hlim_rhs : Tendsto
      (fun N : ℕ => (((N + 1 : ℕ) : ℂ) ^ (1 - s) - 1) / (1 - s) -
        ∑ n ∈ Finset.range N, ((n + 2 : ℕ) : ℂ) ^ (-s))
      atTop (𝓝 ((0 - 1) / (1 - s) - (riemannZeta s - 1))) :=
    ((hlim_pow.sub tendsto_const_nhds).div_const (1 - s)).sub hlim_sum
  have heq : s * zetaFracInt s = (0 - 1) / (1 - s) - (riemannZeta s - 1) :=
    tendsto_nhds_unique hlim_lhs (hlim_rhs.congr fun N => (hsum N).symm)
  unfold zetaMulSubOne
  have h1 : s * (s - 1) * zetaFracInt s = (s - 1) * (s * zetaFracInt s) := by ring
  rw [h1, heq]
  field_simp [h1s]
  ring

lemma isPreconnected_re_pos_ne_one :
    IsPreconnected {s : ℂ | 0 < s.re ∧ s ≠ 1} := by
  let U : Set ℂ := {s : ℂ | 0 < s.re ∧ s ≠ 1}
  have hseg : ∀ a b : ℂ, segment ℝ a b ⊆ U → IsPreconnected (segment ℝ a b) :=
    fun a b _ => (convex_segment a b).isPreconnected
  have h2 : (2 : ℂ) ∈ U := by
    refine ⟨by norm_num, by norm_num⟩
  have hconn : ∀ z ∈ U, z ∈ connectedComponentIn U (2 : ℂ) := by
    intro z hz
    by_cases him : z.im ≠ 0
    · let w : ℂ := ⟨2, z.im⟩
      have hseg1 : segment ℝ z w ⊆ U := by
        rintro x ⟨a, b, ha, hb, hab, rfl⟩
        refine ⟨?_, ?_⟩
        · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, w]
          rcases eq_or_lt_of_le ha with rfl | ha'
          · have hb1 : b = 1 := by linarith
            subst hb1; norm_num
          · nlinarith [hz.1]
        · intro h1
          have := congrArg Complex.im h1
          simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero, Complex.one_im, w] at this
          have : (a + b) * z.im = 0 := by linarith
          rw [hab, one_mul] at this
          exact him this
      have hseg2 : segment ℝ w 2 ⊆ U := by
        rintro x ⟨a, b, ha, hb, hab, rfl⟩
        refine ⟨?_, ?_⟩
        · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, Complex.re_ofNat, w]
          linarith
        · intro h1
          have := congrArg Complex.re h1
          simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, Complex.re_ofNat, Complex.one_re, w] at this
          linarith
      have hw : w ∈ connectedComponentIn U 2 := by
        have hsub : segment ℝ w 2 ⊆ connectedComponentIn U 2 :=
          (convex_segment w 2).isPreconnected.subset_connectedComponentIn (right_mem_segment ℝ w 2) hseg2
        exact hsub (left_mem_segment ℝ w 2)
      have hsub1 : segment ℝ z w ⊆ connectedComponentIn U w :=
        (convex_segment z w).isPreconnected.subset_connectedComponentIn (right_mem_segment ℝ z w) hseg1
      rw [← connectedComponentIn_eq hw] at hsub1
      exact hsub1 (left_mem_segment ℝ z w)
    · push_neg at him
      let w1 : ℂ := ⟨z.re, 1⟩
      let w2 : ℂ := ⟨2, 1⟩
      have hseg1 : segment ℝ z w1 ⊆ U := by
        rintro x ⟨a, b, ha, hb, hab, rfl⟩
        refine ⟨?_, ?_⟩
        · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, w1]
          nlinarith [hz.1]
        · intro h1
          have hre := congrArg Complex.re h1
          have him' := congrArg Complex.im h1
          simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
            Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
            add_zero, Complex.one_re, Complex.one_im, w1, him] at hre him'
          have hb0 : b = 0 := by linarith
          have ha1 : a = 1 := by linarith
          have hzre : z.re = 1 := by nlinarith
          exact hz.2 (Complex.ext hzre him)
      have hseg2 : segment ℝ w1 w2 ⊆ U := by
        rintro x ⟨a, b, ha, hb, hab, rfl⟩
        refine ⟨?_, ?_⟩
        · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, w1, w2]
          rcases eq_or_lt_of_le ha with rfl | ha'
          · have hb1 : b = 1 := by linarith
            subst hb1; norm_num
          · nlinarith [hz.1]
        · intro h1
          have him' := congrArg Complex.im h1
          simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero, Complex.one_im, w1, w2] at him'
          linarith
      have hseg3 : segment ℝ w2 2 ⊆ U := by
        rintro x ⟨a, b, ha, hb, hab, rfl⟩
        refine ⟨?_, ?_⟩
        · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, Complex.re_ofNat, w2]
          linarith
        · intro h1
          have hre := congrArg Complex.re h1
          simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, Complex.re_ofNat, Complex.one_re, w2] at hre
          linarith
      have hw2 : w2 ∈ connectedComponentIn U 2 :=
        ((convex_segment w2 2).isPreconnected.subset_connectedComponentIn (right_mem_segment ℝ w2 2) hseg3)
          (left_mem_segment ℝ w2 2)
      have hw1 : w1 ∈ connectedComponentIn U 2 := by
        have hsub := (convex_segment w1 w2).isPreconnected.subset_connectedComponentIn
          (right_mem_segment ℝ w1 w2) hseg2
        rw [← connectedComponentIn_eq hw2] at hsub
        exact hsub (left_mem_segment ℝ w1 w2)
      have hsub := (convex_segment z w1).isPreconnected.subset_connectedComponentIn
        (right_mem_segment ℝ z w1) hseg1
      rw [← connectedComponentIn_eq hw1] at hsub
      exact hsub (left_mem_segment ℝ z w1)
  have heq : U = connectedComponentIn U 2 :=
    Set.Subset.antisymm hconn (connectedComponentIn_subset U 2)
  change IsPreconnected U
  rw [heq]
  exact isPreconnected_connectedComponentIn

lemma zetaMulSubOne_eq_mul_riemannZeta {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    zetaMulSubOne s = (s - 1) * riemannZeta s := by
  let U : Set ℂ := {z : ℂ | 0 < z.re ∧ z ≠ 1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
  have h1 : AnalyticOnNhd ℂ zetaMulSubOne U :=
    (differentiableOn_zetaMulSubOne.mono (fun _ hz => hz.1)).analyticOnNhd hU_open
  have h2 : AnalyticOnNhd ℂ (fun z => (z - 1) * riemannZeta z) U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hU_open
    exact ((differentiableAt_id.sub (differentiableAt_const 1)).mul
      (differentiableAt_riemannZeta hz.2)).differentiableWithinAt
  have hev : zetaMulSubOne =ᶠ[𝓝 (2 : ℂ)] fun z => (z - 1) * riemannZeta z := by
    have hmem : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hmem] with z hz
    exact zetaMulSubOne_eq_mul_riemannZeta_of_one_lt_re hz
  have h2U : (2 : ℂ) ∈ U := ⟨by norm_num, by norm_num⟩
  exact h1.eqOn_of_preconnected_of_eventuallyEq h2 isPreconnected_re_pos_ne_one h2U hev ⟨hs, hs1⟩

lemma norm_zetaMulSubOne_le {s : ℂ} (hs : 0 < s.re) :
    ‖zetaMulSubOne s‖ ≤ ‖s‖ + ‖s‖ * ‖s - 1‖ / s.re := by
  unfold zetaMulSubOne
  calc ‖s - s * (s - 1) * zetaFracInt s‖
      ≤ ‖s‖ + ‖s * (s - 1) * zetaFracInt s‖ := norm_sub_le _ _
    _ = ‖s‖ + ‖s‖ * ‖s - 1‖ * ‖zetaFracInt s‖ := by rw [norm_mul, norm_mul]
    _ ≤ ‖s‖ + ‖s‖ * ‖s - 1‖ * (1 / s.re) := by
        gcongr
        exact norm_zetaFracInt_le hs
    _ = ‖s‖ + ‖s‖ * ‖s - 1‖ / s.re := by ring

/-- Entire completed zeta function `ξ(s) = s(s - 1) Λ(s) = s(s - 1) Λ₀(s) + 1`. -/
noncomputable def xiFun (s : ℂ) : ℂ :=
  s * (s - 1) * completedRiemannZeta₀ s + 1

lemma differentiable_xiFun : Differentiable ℂ xiFun := by
  unfold xiFun
  exact ((differentiable_id.mul (differentiable_id.sub (differentiable_const 1))).mul
    differentiable_completedZeta₀).add (differentiable_const 1)

lemma xiFun_eq_mul_completed {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    xiFun s = s * (s - 1) * completedRiemannZeta s := by
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  rw [completedRiemannZeta_eq, xiFun]
  field_simp [hs0, h1s]
  ring

lemma xiFun_one_sub (s : ℂ) : xiFun (1 - s) = xiFun s := by
  by_cases hs0 : s = 0
  · subst hs0; simp [xiFun]
  by_cases hs1 : s = 1
  · subst hs1; simp [xiFun]
  have h1s0 : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  have h1s1 : 1 - s ≠ 1 := by intro h; apply hs0; linear_combination -h
  rw [xiFun_eq_mul_completed h1s0 h1s1, xiFun_eq_mul_completed hs0 hs1,
    completedRiemannZeta_one_sub]
  ring

lemma xiFun_eq_mul_zetaMulSubOne {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    xiFun s = s * Complex.Gammaℝ s * zetaMulSubOne s := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs
  rw [xiFun_eq_mul_completed hs0 hs1, zetaMulSubOne_eq_mul_riemannZeta hs hs1]
  have hdef := riemannZeta_def_of_ne_zero hs0
  have hGne : Complex.Gammaℝ s ≠ 0 := by
    rw [Complex.Gammaℝ_def]
    refine mul_ne_zero ?_ (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')]
    exact Complex.exp_ne_zero _
  rw [hdef]
  field_simp [hGne]

lemma norm_Gamma_le_of_quarter_le_re {w : ℂ} (hw : (1 / 4 : ℝ) ≤ w.re) :
    ‖Complex.Gamma w‖ ≤ Real.Gamma (1 / 4) + (Nat.factorial (Nat.ceil w.re) : ℝ) := by
  have hw0 : 0 < w.re := by linarith
  have hnorm_le : ‖Complex.Gamma w‖ ≤ Real.Gamma w.re := by
    rw [Complex.Gamma_eq_integral hw0, Real.Gamma_eq_integral hw0]
    unfold Complex.GammaIntegral
    calc ‖∫ t in Set.Ioi (0 : ℝ), (Real.exp (-t) : ℂ) * (t : ℂ) ^ (w - 1)‖
        ≤ ∫ t in Set.Ioi (0 : ℝ), ‖(Real.exp (-t) : ℂ) * (t : ℂ) ^ (w - 1)‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ (w.re - 1) := by
          refine setIntegral_congr_fun measurableSet_Ioi ?_
          intro t ht
          have ht0 : 0 < t := Set.mem_Ioi.mp ht
          dsimp only
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
            Complex.norm_cpow_eq_rpow_re_of_pos ht0]
          simp
  set n : ℕ := Nat.ceil w.re
  have hn_ge : w.re ≤ (n : ℝ) := Nat.le_ceil w.re
  have hreal_le : Real.Gamma w.re ≤ Real.Gamma (1 / 4) + Real.Gamma ((n : ℝ) + 1) := by
    rw [Real.Gamma_eq_integral hw0, Real.Gamma_eq_integral (by norm_num : (0 : ℝ) < 1 / 4),
      Real.Gamma_eq_integral (by positivity : (0 : ℝ) < (n : ℝ) + 1),
      ← integral_add (Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 1 / 4))
        (Real.GammaIntegral_convergent (by positivity : (0 : ℝ) < (n : ℝ) + 1))]
    refine setIntegral_mono_on (Real.GammaIntegral_convergent hw0)
      ((Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 1 / 4)).add
        (Real.GammaIntegral_convergent (by positivity : (0 : ℝ) < (n : ℝ) + 1)))
      measurableSet_Ioi ?_
    intro t ht
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    have hexp : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
    by_cases ht1 : t ≤ 1
    · have h1 : t ^ (w.re - 1) ≤ t ^ ((1 / 4 : ℝ) - 1) :=
        Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by linarith)
      have h2 : 0 ≤ Real.exp (-t) * t ^ (((n : ℝ) + 1) - 1) := by positivity
      nlinarith
    · push_neg at ht1
      have h1 : t ^ (w.re - 1) ≤ t ^ (((n : ℝ) + 1) - 1) :=
        Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
      have h2 : 0 ≤ Real.exp (-t) * t ^ ((1 / 4 : ℝ) - 1) := by positivity
      nlinarith
  rw [Real.Gamma_nat_eq_factorial] at hreal_le
  linarith

lemma xiFun_growth_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, ‖xiFun s‖ ≤ Real.exp (C * (‖s‖ + 3) * Real.log (‖s‖ + 3)) := by
  have hhalf : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re →
      ‖xiFun s‖ ≤ Real.exp (C₁ * (‖s‖ + 2) * Real.log (‖s‖ + 2)) := by
    set G0 := max (Real.Gamma (1 / 4)) 1
    have hG0 : 1 ≤ G0 := le_max_right _ _
    refine ⟨G0 + 10, by positivity, ?_⟩
    intro s hs
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log (‖s‖ + 2) := by
      have h2 : (2 : ℝ) ≤ ‖s‖ + 2 := by linarith [norm_nonneg s]
      have := Real.log_le_log (by norm_num) h2
      have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have h := Real.log_two_gt_d9
        linarith
      linarith
    by_cases hs1 : s = 1
    · subst hs1
      simp only [xiFun, sub_self, mul_zero, zero_mul, zero_add, norm_one]
      exact Real.one_le_exp (by positivity)
    · rw [xiFun_eq_mul_zetaMulSubOne (by linarith) hs1, norm_mul, norm_mul,
        Complex.Gammaℝ_def, norm_mul]
      have hpi_le : ‖(Real.pi : ℂ) ^ (-s / 2)‖ ≤ 1 := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
        have hre : (-s / 2).re ≤ 0 := by simp; linarith
        exact (Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) hre).trans
          (by simp)
      have hG_le : ‖Complex.Gamma (s / 2)‖ ≤ Real.exp ((G0 + 1) * (‖s‖ + 2) * Real.log (‖s‖ + 2)) := by
        have hw : (1 / 4 : ℝ) ≤ (s / 2).re := by simp; linarith
        have h1 := norm_Gamma_le_of_quarter_le_re hw
        set n : ℕ := Nat.ceil (s / 2).re
        have hfac : (Nat.factorial n : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
        have hn_le : (n : ℝ) ≤ ‖s‖ + 2 := by
          have hre : (s / 2).re ≤ ‖s‖ := by
            have := Complex.re_le_norm s
            simp; linarith [norm_nonneg s]
          have hceil : (n : ℝ) < (s / 2).re + 1 := Nat.ceil_lt_add_one (by linarith)
          linarith
        have hpow_le : (n : ℝ) ^ n ≤ Real.exp ((‖s‖ + 2) * Real.log (‖s‖ + 2)) := by
          rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
          · rw [hn0]; simp
            exact mul_nonneg (by linarith [norm_nonneg s]) (by linarith)
          · have hpos : (0 : ℝ) < (n : ℝ) := by positivity
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos hpos]
            apply Real.exp_le_exp.mpr
            have hlog_le : Real.log (n : ℝ) ≤ Real.log (‖s‖ + 2) :=
              Real.log_le_log hpos hn_le
            nlinarith [Real.log_nonneg (by exact_mod_cast hn_pos : (1 : ℝ) ≤ (n : ℝ))]
        have hsum_le : Real.Gamma (1 / 4) + (Nat.factorial n : ℝ) ≤
            (G0 + 1) * Real.exp ((‖s‖ + 2) * Real.log (‖s‖ + 2)) := by
          have hexp1 : 1 ≤ Real.exp ((‖s‖ + 2) * Real.log (‖s‖ + 2)) :=
            Real.one_le_exp (by positivity)
          have hG0' : Real.Gamma (1 / 4) ≤ G0 := le_max_left _ _
          nlinarith
        have hG1_exp : G0 + 1 ≤ Real.exp (G0 * (‖s‖ + 2) * Real.log (‖s‖ + 2)) := by
          calc G0 + 1 ≤ Real.exp G0 := by linarith [Real.add_one_le_exp G0]
            _ ≤ Real.exp (G0 * (‖s‖ + 2) * Real.log (‖s‖ + 2)) := by
                apply Real.exp_le_exp.mpr
                have h2 : (2 : ℝ) ≤ ‖s‖ + 2 := by linarith [norm_nonneg s]
                have hprod : 1 ≤ (‖s‖ + 2) * Real.log (‖s‖ + 2) := by nlinarith
                have hG0pos : 0 ≤ G0 := by linarith
                nlinarith
        calc ‖Complex.Gamma (s / 2)‖
            ≤ (G0 + 1) * Real.exp ((‖s‖ + 2) * Real.log (‖s‖ + 2)) := h1.trans hsum_le
          _ ≤ Real.exp (G0 * (‖s‖ + 2) * Real.log (‖s‖ + 2)) *
                Real.exp ((‖s‖ + 2) * Real.log (‖s‖ + 2)) := by
              gcongr
          _ = Real.exp ((G0 + 1) * (‖s‖ + 2) * Real.log (‖s‖ + 2)) := by
              rw [← Real.exp_add]; congr 1; ring
      have hzeta_le : ‖zetaMulSubOne s‖ ≤ 4 * (‖s‖ + 2) ^ 2 := by
        have h1 := norm_zetaMulSubOne_le (by linarith : 0 < s.re)
        have hsm1 : ‖s - 1‖ ≤ ‖s‖ + 1 := by
          simpa [norm_one] using norm_sub_le s 1
        have hdiv : ‖s‖ * ‖s - 1‖ / s.re ≤ 2 * (‖s‖ * (‖s‖ + 1)) := by
          have : ‖s‖ * ‖s - 1‖ / s.re ≤ ‖s‖ * ‖s - 1‖ / (1 / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) hs
          nlinarith [norm_nonneg s]
        nlinarith [norm_nonneg s]
      have hpoly_le : ‖s‖ * (4 * (‖s‖ + 2) ^ 2) ≤ Real.exp (9 * (‖s‖ + 2) * Real.log (‖s‖ + 2)) := by
        have h1 : ‖s‖ * (4 * (‖s‖ + 2) ^ 2) ≤ 4 * (‖s‖ + 2) ^ 3 := by
          nlinarith [norm_nonneg s]
        have hpos : (0 : ℝ) < ‖s‖ + 2 := by linarith [norm_nonneg s]
        have hpow3 : (‖s‖ + 2) ^ 3 = Real.exp (3 * Real.log (‖s‖ + 2)) := by
          rw [show (3 : ℝ) * Real.log (‖s‖ + 2) = Real.log ((‖s‖ + 2) ^ 3) by
            rw [Real.log_pow]; norm_num, Real.exp_log (by positivity)]
        have h4 : (4 : ℝ) ≤ Real.exp 2 := by
          have := Real.add_one_le_exp (1 : ℝ)
          have hsq : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := by nlinarith
          rw [← Real.exp_nat_mul] at hsq
          norm_num at hsq ⊢
          linarith
        calc ‖s‖ * (4 * (‖s‖ + 2) ^ 2)
            ≤ Real.exp 2 * Real.exp (3 * Real.log (‖s‖ + 2)) := by
              rw [← hpow3]; nlinarith [pow_nonneg hpos.le 3]
          _ = Real.exp (2 + 3 * Real.log (‖s‖ + 2)) := (Real.exp_add _ _).symm
          _ ≤ Real.exp (9 * (‖s‖ + 2) * Real.log (‖s‖ + 2)) := by
              apply Real.exp_le_exp.mpr
              have h2 : (2 : ℝ) ≤ ‖s‖ + 2 := by linarith [norm_nonneg s]
              nlinarith
      calc ‖s‖ * (‖(Real.pi : ℂ) ^ (-s / 2)‖ * ‖Complex.Gamma (s / 2)‖) * ‖zetaMulSubOne s‖
          ≤ ‖s‖ * (1 * Real.exp ((G0 + 1) * (‖s‖ + 2) * Real.log (‖s‖ + 2))) *
              (4 * (‖s‖ + 2) ^ 2) := by
            gcongr
        _ = (‖s‖ * (4 * (‖s‖ + 2) ^ 2)) *
              Real.exp ((G0 + 1) * (‖s‖ + 2) * Real.log (‖s‖ + 2)) := by ring
        _ ≤ Real.exp (9 * (‖s‖ + 2) * Real.log (‖s‖ + 2)) *
              Real.exp ((G0 + 1) * (‖s‖ + 2) * Real.log (‖s‖ + 2)) := by gcongr
        _ = Real.exp ((G0 + 10) * (‖s‖ + 2) * Real.log (‖s‖ + 2)) := by
            rw [← Real.exp_add]; congr 1; ring
  obtain ⟨C₁, hC₁, hbound⟩ := hhalf
  refine ⟨C₁, hC₁, ?_⟩
  intro s
  by_cases hs : (1 / 2 : ℝ) ≤ s.re
  · calc ‖xiFun s‖ ≤ Real.exp (C₁ * (‖s‖ + 2) * Real.log (‖s‖ + 2)) := hbound s hs
      _ ≤ Real.exp (C₁ * (‖s‖ + 3) * Real.log (‖s‖ + 3)) := by
          apply Real.exp_le_exp.mpr
          have hlog : Real.log (‖s‖ + 2) ≤ Real.log (‖s‖ + 3) :=
            Real.log_le_log (by linarith [norm_nonneg s]) (by linarith)
          have hlog0 : 0 ≤ Real.log (‖s‖ + 2) :=
            Real.log_nonneg (by linarith [norm_nonneg s])
          gcongr
          linarith
  · rw [← xiFun_one_sub s]
    have h1s : (1 / 2 : ℝ) ≤ (1 - s).re := by simp; linarith
    have hnorm : ‖1 - s‖ ≤ ‖s‖ + 1 := by
      have hsub := norm_sub_le (1 : ℂ) s
      rw [norm_one] at hsub
      linarith
    calc ‖xiFun (1 - s)‖ ≤ Real.exp (C₁ * (‖1 - s‖ + 2) * Real.log (‖1 - s‖ + 2)) :=
          hbound (1 - s) h1s
      _ ≤ Real.exp (C₁ * (‖s‖ + 3) * Real.log (‖s‖ + 3)) := by
          apply Real.exp_le_exp.mpr
          have hlog : Real.log (‖1 - s‖ + 2) ≤ Real.log (‖s‖ + 3) :=
            Real.log_le_log (by linarith [norm_nonneg (1 - s)]) (by linarith)
          have hlog0 : 0 ≤ Real.log (‖1 - s‖ + 2) :=
            Real.log_nonneg (by linarith [norm_nonneg (1 - s)])
          have hle1 : ‖1 - s‖ + 2 ≤ ‖s‖ + 3 := by linarith
          exact mul_le_mul (mul_le_mul_of_nonneg_left hle1 hC₁.le) hlog hlog0 (by positivity)

lemma xiFun_four_ne_one : xiFun 4 ≠ xiFun 1 := by
  have h1 : xiFun 1 = 1 := by simp [xiFun]
  have h4 : xiFun 4 = (2 : ℂ) * (Real.pi : ℂ) ^ 2 / 15 := by
    rw [xiFun_eq_mul_zetaMulSubOne (by norm_num) (by norm_num),
      zetaMulSubOne_eq_mul_riemannZeta (by norm_num) (by norm_num),
      riemannZeta_four, Complex.Gammaℝ_def]
    have hdiv : (4 : ℂ) / 2 = (1 : ℕ) + 1 := by norm_num
    have hG : Complex.Gamma ((4 : ℂ) / 2) = 1 := by
      rw [hdiv, Complex.Gamma_nat_eq_factorial]; simp
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hpow : (Real.pi : ℂ) ^ (-(4 : ℂ) / 2) = ((Real.pi : ℂ) ^ 2)⁻¹ := by
      have : -(4 : ℂ) / 2 = (-2 : ℤ) := by norm_num
      rw [this, Complex.cpow_intCast, zpow_neg, zpow_two, sq]
    rw [hG, hpow]
    field_simp [hpi]
    ring
  intro heq
  rw [h1, h4] at heq
  have hre := congrArg Complex.re heq
  have hre4 : ((2 : ℂ) * (Real.pi : ℂ) ^ 2 / 15).re = 2 * Real.pi ^ 2 / 15 := by
    norm_cast
  rw [hre4, Complex.one_re] at hre
  have hpi := Real.pi_gt_three
  nlinarith

/-- Existence of a zeta zero with real part at least `1/2`. Proved by showing that otherwise
the entire function `ξ(s) = s(s-1)Λ(s)` would have no zeros and order at most 1, forcing
`ξ'/ξ` to be constant and hence `0` by `ξ(1-s) = ξ(s)`, contradicting `ξ(4) ≠ ξ(1)`. -/
lemma exists_zero_re_ge_half :
    ∃ z : ℂ, z ≠ 1 ∧ (1 / 2 : ℝ) ≤ z.re ∧ riemannZeta z = 0 := by
  by_contra hno
  push_neg at hno
  have hxi_ne : ∀ s : ℂ, xiFun s ≠ 0 := by
    have hhalf : ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → xiFun s ≠ 0 := by
      intro s hs
      by_cases hs1 : s = 1
      · subst hs1; simp [xiFun]
      · rw [xiFun_eq_mul_zetaMulSubOne (by linarith) hs1,
          zetaMulSubOne_eq_mul_riemannZeta (by linarith) hs1]
        have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs; linarith
        have hGne : Complex.Gammaℝ s ≠ 0 := by
          rw [Complex.Gammaℝ_def]
          refine mul_ne_zero ?_ (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))
          rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')]
          exact Complex.exp_ne_zero _
        exact mul_ne_zero (mul_ne_zero hs0 hGne)
          (mul_ne_zero (sub_ne_zero.mpr hs1) (hno s hs1 hs))
    intro s
    by_cases hs : (1 / 2 : ℝ) ≤ s.re
    · exact hhalf s hs
    · rw [← xiFun_one_sub s]
      exact hhalf (1 - s) (by simp; linarith)
  obtain ⟨C, hC, hgrowth⟩ := xiFun_growth_bound
  let L : ℂ → ℂ := fun z => deriv xiFun z / xiFun z
  have hL_diff : Differentiable ℂ L :=
    (differentiable_xiFun.deriv).div differentiable_xiFun hxi_ne
  have hL_deriv_zero : ∀ z₀ : ℂ, deriv L z₀ = 0 := by
    intro z₀
    rw [← norm_eq_zero]
    apply le_antisymm _ (norm_nonneg _)
    by_contra hpos
    push_neg at hpos
    set R : ℝ := max (8 * (‖z₀‖ + 1)) (max 10 ((512 * (C + 1) / ‖deriv L z₀‖) ^ 2))
    have hR1 : 8 * (‖z₀‖ + 1) ≤ R := le_max_left _ _
    have hR10 : 10 ≤ R := le_trans (le_max_left _ _) (le_max_right _ _)
    have hRbig : (512 * (C + 1) / ‖deriv L z₀‖) ^ 2 ≤ R :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    have hR0 : 0 < R := by linarith
    obtain ⟨h, hh_diff, hh0, hh_deriv, hh_exp⟩ :=
      exists_holomorphic_log_on_ball differentiable_xiFun.differentiableOn
        (fun z _ => hxi_ne z) (c := 0) (R := R)
    set M : ℝ := C * (R + 3) * Real.log (R + 3) + 1
    have hM0 : 0 < M := by
      have : 0 ≤ Real.log (R + 3) := Real.log_nonneg (by linarith)
      dsimp [M]; positivity
    have hh_re : ∀ z ∈ Metric.ball (0 : ℂ) R, (h z).re < M := by
      intro z hz
      have hnormz : ‖z‖ < R := by simpa [Metric.mem_ball] using hz
      have hexp := hh_exp z hz
      have hxi0 : xiFun 0 = 1 := by simp [xiFun]
      rw [hxi0, one_mul] at hexp
      have hnorm_eq : ‖xiFun z‖ = Real.exp (h z).re := by
        rw [hexp, Complex.norm_exp]
      have hre_le : (h z).re ≤ C * (‖z‖ + 3) * Real.log (‖z‖ + 3) := by
        rw [← Real.exp_le_exp, ← hnorm_eq]
        exact hgrowth z
      have hlog_le : Real.log (‖z‖ + 3) ≤ Real.log (R + 3) :=
        Real.log_le_log (by linarith [norm_nonneg z]) (by linarith)
      have hlog0 : 0 ≤ Real.log (‖z‖ + 3) := Real.log_nonneg (by linarith [norm_nonneg z])
      have hstep : C * (‖z‖ + 3) * Real.log (‖z‖ + 3) ≤ C * (R + 3) * Real.log (R + 3) := by
        gcongr
      dsimp [M]; linarith
    have hh_half : ∀ z ∈ Metric.closedBall (0 : ℂ) (R / 2), ‖h z‖ ≤ 2 * M := by
      intro z hz
      have hz_norm : ‖z‖ ≤ R / 2 := by simpa [Metric.mem_closedBall] using hz
      have hz_ball : z ∈ Metric.ball (0 : ℂ) R := by
        rw [Metric.mem_ball, dist_zero_right]; linarith
      have hbc := borel_caratheodory hR0 hM0 hh_diff hh0 hh_re hz_ball
      simp only [sub_zero] at hbc
      have hfrac : 2 * ‖z‖ / (R - ‖z‖) ≤ 2 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      nlinarith
    have hL_quarter : ∀ w ∈ Metric.closedBall (0 : ℂ) (R / 4), ‖L w‖ ≤ 8 * M / R := by
      intro w hw
      have hw_norm : ‖w‖ ≤ R / 4 := by simpa [Metric.mem_closedBall] using hw
      have hw_ball : w ∈ Metric.ball (0 : ℂ) R := by
        rw [Metric.mem_ball, dist_zero_right]; linarith
      dsimp only [L]
      rw [← hh_deriv w hw_ball]
      have hsub : Metric.closedBall w (R / 4) ⊆ Metric.closedBall (0 : ℂ) (R / 2) := by
        intro u hu
        rw [Metric.mem_closedBall, dist_zero_right]
        rw [Metric.mem_closedBall, dist_eq_norm] at hu
        have := norm_add_le (u - w) w
        rw [sub_add_cancel] at this
        linarith
      have hdiff_cb : DiffContOnCl ℂ h (Metric.ball w (R / 4)) := by
        have hsub' : Metric.closedBall w (R / 4) ⊆ Metric.ball (0 : ℂ) R :=
          hsub.trans (Metric.closedBall_subset_ball (by linarith))
        refine ⟨hh_diff.mono (Metric.ball_subset_closedBall.trans hsub'), ?_⟩
        rw [closure_ball w (by linarith : (R / 4 : ℝ) ≠ 0)]
        exact hh_diff.continuousOn.mono hsub'
      have hbd := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith : 0 < R / 4)
        hdiff_cb (fun u hu => hh_half u (hsub (Metric.sphere_subset_closedBall hu)))
      have : (2 * M) / (R / 4) = 8 * M / R := by ring
      linarith
    have hderiv_le : ‖deriv L z₀‖ ≤ 64 * M / R ^ 2 := by
      have hz0_norm : ‖z₀‖ ≤ R / 8 := by linarith
      have hsub : Metric.closedBall z₀ (R / 8) ⊆ Metric.closedBall (0 : ℂ) (R / 4) := by
        intro u hu
        rw [Metric.mem_closedBall, dist_zero_right]
        rw [Metric.mem_closedBall, dist_eq_norm] at hu
        have := norm_add_le (u - z₀) z₀
        rw [sub_add_cancel] at this
        linarith
      have hbd := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith : 0 < R / 8)
        hL_diff.diffContOnCl (fun u hu => hL_quarter u (hsub (Metric.sphere_subset_closedBall hu)))
      have : (8 * M / R) / (R / 8) = 64 * M / R ^ 2 := by ring
      linarith
    have hlog_sqrt : Real.log (R + 3) ≤ 2 * Real.sqrt R := by
      have h1 : Real.log (Real.sqrt (R + 3)) ≤ Real.sqrt (R + 3) - 1 :=
        Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith))
      have h2 : Real.log (R + 3) = 2 * Real.log (Real.sqrt (R + 3)) := by
        rw [Real.log_sqrt (by linarith)]; ring
      have h3 : Real.sqrt (R + 3) ≤ Real.sqrt R + 1 := by
        have hsq1 : 1 ≤ Real.sqrt R := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
        nlinarith [Real.sq_sqrt (by linarith : 0 ≤ R + 3), Real.sq_sqrt hR0.le,
          Real.sqrt_nonneg (R + 3), Real.sqrt_nonneg R]
      linarith
    have hM_le : M ≤ 4 * (C + 1) * R * Real.sqrt R := by
      have hsq : 1 ≤ Real.sqrt R := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
      have hR3 : R + 3 ≤ 2 * R := by linarith
      have hlog0 : 0 ≤ Real.log (R + 3) := Real.log_nonneg (by linarith)
      have hstep : C * (R + 3) * Real.log (R + 3) ≤ C * (2 * R) * (2 * Real.sqrt R) := by
        gcongr
      have hstep2 : 1 ≤ 4 * R * Real.sqrt R := by nlinarith
      dsimp [M]
      linarith
    have h64 : 64 * M / R ^ 2 ≤ 256 * (C + 1) / Real.sqrt R := by
      have hsr : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR0
      have hsq : Real.sqrt R * Real.sqrt R = R := Real.mul_self_sqrt hR0.le
      rw [div_le_div_iff₀ (by positivity) hsr]
      calc 64 * M * Real.sqrt R
          ≤ 64 * (4 * (C + 1) * R * Real.sqrt R) * Real.sqrt R := by gcongr
        _ = 256 * (C + 1) * R ^ 2 := by nlinarith
    have hsqrt_big : 512 * (C + 1) / ‖deriv L z₀‖ ≤ Real.sqrt R := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 512 * (C + 1) / ‖deriv L z₀‖)]
      exact Real.sqrt_le_sqrt hRbig
    have h64_lt : 256 * (C + 1) / Real.sqrt R ≤ ‖deriv L z₀‖ / 2 := by
      have hsr : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR0
      rw [div_le_div_iff₀ hsr (by norm_num)]
      have hmul : 512 * (C + 1) ≤ Real.sqrt R * ‖deriv L z₀‖ := by
        rwa [div_le_iff₀ hpos] at hsqrt_big
      linarith
    linarith
  have hL_const : ∀ z : ℂ, L z = L (1 / 2) :=
    fun z => is_const_of_deriv_eq_zero hL_diff hL_deriv_zero z (1 / 2)
  have hL_sym : ∀ s : ℂ, L (1 - s) = -L s := by
    intro s
    have hcomp : HasDerivAt (fun w : ℂ => xiFun (1 - w)) (-deriv xiFun (1 - s)) s := by
      have h1 : HasDerivAt (fun w : ℂ => (1 : ℂ) - w) (-1) s :=
        (hasDerivAt_id s).const_sub 1
      have h2 := (differentiable_xiFun (1 - s)).hasDerivAt.comp s h1
      exact h2.congr_deriv (by ring)
    have heq_fn : (fun w : ℂ => xiFun (1 - w)) = xiFun := funext xiFun_one_sub
    rw [heq_fn] at hcomp
    have hderiv_eq : deriv xiFun s = -deriv xiFun (1 - s) := hcomp.deriv
    dsimp [L]
    rw [xiFun_one_sub, hderiv_eq]
    ring
  have hL_half : L (1 / 2) = 0 := by
    have h := hL_sym (1 / 2)
    have h12 : (1 : ℂ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h12] at h
    linear_combination h / 2
  have hxi_deriv_zero : ∀ z : ℂ, deriv xiFun z = 0 := by
    intro z
    have hLz : L z = 0 := by rw [hL_const z, hL_half]
    dsimp [L] at hLz
    exact (div_eq_zero_iff.mp hLz).resolve_right (hxi_ne z)
  have hxi_const : xiFun 4 = xiFun 1 :=
    is_const_of_deriv_eq_zero differentiable_xiFun hxi_deriv_zero 4 1
  exact xiFun_four_ne_one hxi_const

/-- Regularized negative logarithmic derivative `-ζ'/ζ - 1/(s-1) = -(d/ds)((s-1)ζ)/((s-1)ζ)`. -/
noncomputable def negLogDerivZetaSubPole (s : ℂ) : ℂ :=
  -(deriv zetaMulSubOne s / zetaMulSubOne s)

lemma zetaMulSubOne_one : zetaMulSubOne 1 = 1 := by
  simp [zetaMulSubOne]

lemma zetaMulSubOne_ne_zero_of_zero_free {a : ℝ} (ha : 0 < a)
    (h : ∀ z : ℂ, z ≠ 1 → a < z.re → riemannZeta z ≠ 0) {s : ℂ} (hs : a < s.re) :
    zetaMulSubOne s ≠ 0 := by
  by_cases hs1 : s = 1
  · subst hs1; rw [zetaMulSubOne_one]; exact one_ne_zero
  · rw [zetaMulSubOne_eq_mul_riemannZeta (by linarith) hs1]
    exact mul_ne_zero (sub_ne_zero.mpr hs1) (h s hs1 hs)

lemma differentiableOn_negLogDerivZetaSubPole {a : ℝ} (ha : 0 < a)
    (h : ∀ z : ℂ, z ≠ 1 → a < z.re → riemannZeta z ≠ 0) :
    DifferentiableOn ℂ negLogDerivZetaSubPole {s : ℂ | a < s.re} := by
  have hopen : IsOpen {s : ℂ | a < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hz : DifferentiableOn ℂ zetaMulSubOne {s : ℂ | a < s.re} :=
    differentiableOn_zetaMulSubOne.mono (fun _ hs => by dsimp at hs ⊢; linarith)
  exact ((hz.deriv hopen).div hz (fun s hs => zetaMulSubOne_ne_zero_of_zero_free ha h hs)).neg

lemma negLogDerivZetaSubPole_eq_of_ne_one {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1)
    (hz : riemannZeta s ≠ 0) :
    negLogDerivZetaSubPole s = -deriv riemannZeta s / riemannZeta s - 1 / (s - 1) := by
  have hev : zetaMulSubOne =ᶠ[𝓝 s] fun w => (w - 1) * riemannZeta w := by
    have hopen : IsOpen {w : ℂ | 0 < w.re ∧ w ≠ 1} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
    filter_upwards [hopen.mem_nhds ⟨hs, hs1⟩] with w hw
    exact zetaMulSubOne_eq_mul_riemannZeta hw.1 hw.2
  have hderiv_eq : deriv zetaMulSubOne s =
      1 * riemannZeta s + (s - 1) * deriv riemannZeta s := by
    rw [hev.deriv_eq]
    have h1 : HasDerivAt (fun w : ℂ => w - 1) 1 s := (hasDerivAt_id s).sub_const 1
    have h2 : HasDerivAt riemannZeta (deriv riemannZeta s) s :=
      (differentiableAt_riemannZeta hs1).hasDerivAt
    exact (h1.mul h2).deriv
  have hsm1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  unfold negLogDerivZetaSubPole
  rw [hderiv_eq, zetaMulSubOne_eq_mul_riemannZeta hs hs1]
  field_simp [hsm1, hz]
  ring

lemma negLogDerivZetaSubPole_add_pole_eq_LSeries {s : ℂ} (hs : 1 < s.re) :
    negLogDerivZetaSubPole s + 1 / (s - 1) =
      LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s := by
  have hs1 : s ≠ 1 := by intro h; rw [h] at hs; simp at hs
  have hz : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs.le
  rw [negLogDerivZetaSubPole_eq_of_ne_one (by linarith) hs1 hz, sub_add_cancel]
  exact (ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs).symm

/-- Elementary lower bound `‖ζ(2 + it)‖ ≥ 1/4` for all `t : ℝ`. -/
lemma quarter_le_norm_riemannZeta_two_add (t : ℝ) :
    (1 / 4 : ℝ) ≤ ‖riemannZeta ((2 : ℂ) + (t : ℂ) * Complex.I)‖ := by
  set c : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I
  have hcre : c.re = 2 := by simp [c]
  have hc1 : 1 < c.re := by linarith
  have hzeta := zeta_eq_tsum_one_div_nat_add_one_cpow hc1
  have hsumm_c : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ c) := by
    have h1 := (Complex.summable_one_div_nat_cpow.mpr hc1).comp_injective Nat.succ_injective
    simpa [Function.comp_def, Nat.cast_succ] using h1
  have hsplit : riemannZeta c = 1 + ∑' n : ℕ, 1 / ((n + 1 : ℕ) + 1 : ℂ) ^ c := by
    rw [hzeta, hsumm_c.tsum_eq_zero_add]
    simp [Nat.cast_add]
  have hsumm_tail_c : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) + 1 : ℂ) ^ c) := by
    simpa [Function.comp_def, Nat.cast_succ, Nat.cast_add] using
      hsumm_c.comp_injective Nat.succ_injective
  have hnorm_term : ∀ n : ℕ,
      ‖1 / ((n + 1 : ℕ) + 1 : ℂ) ^ c‖ = 1 / ((n + 2 : ℕ) : ℝ) ^ (2 : ℕ) := by
    intro n
    have hpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    have hcast : (((n + 2 : ℕ) : ℝ) : ℂ) = ((n + 1 : ℕ) + 1 : ℂ) := by push_cast; ring
    rw [norm_div, norm_one, ← hcast, Complex.norm_cpow_eq_rpow_re_of_pos hpos, hcre]
    simp [Real.rpow_two]
  have hsumm_r : Summable (fun n : ℕ => 1 / ((n + 2 : ℕ) : ℝ) ^ (2 : ℕ)) := by
    have := hsumm_tail_c.norm
    simpa only [hnorm_term] using this
  have htail_le : ∑' n : ℕ, 1 / ((n + 2 : ℕ) : ℝ) ^ (2 : ℕ) ≤ 3 / 4 := by
    rw [hsumm_r.tsum_eq_zero_add]
    have h0 : 1 / ((0 + 2 : ℕ) : ℝ) ^ (2 : ℕ) = 1 / 4 := by norm_num
    rw [h0]
    have htele : HasSum (fun k : ℕ => (1 : ℝ) / (k + 2 : ℝ) - 1 / (k + 3 : ℝ)) (1 / 2) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg]
      · have hpart : ∀ N : ℕ,
            ∑ k ∈ Finset.range N, ((1 : ℝ) / (k + 2 : ℝ) - 1 / (k + 3 : ℝ)) =
              1 / 2 - 1 / (N + 2 : ℝ) := by
          intro N
          have h := Finset.sum_range_sub' (fun k : ℕ => (1 : ℝ) / (k + 2 : ℝ)) N
          simpa [Nat.cast_add, add_assoc, show (1 : ℝ) + 2 = 3 by norm_num] using h
        simp_rw [hpart]
        have hlim : Tendsto (fun N : ℕ => (1 : ℝ) / (N + 2 : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.sub hlim
      · intro k
        have h1 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        have h2 : (0 : ℝ) < (k : ℝ) + 3 := by positivity
        rw [sub_nonneg]
        exact one_div_le_one_div_of_le h1 (by linarith)
    have hle_each : ∀ k : ℕ,
        1 / ((k + 1 + 2 : ℕ) : ℝ) ^ (2 : ℕ) ≤ (1 : ℝ) / (k + 2 : ℝ) - 1 / (k + 3 : ℝ) := by
      intro k
      have h1 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have h2 : (0 : ℝ) < (k : ℝ) + 3 := by positivity
      have hcast : ((k + 1 + 2 : ℕ) : ℝ) = (k : ℝ) + 3 := by push_cast; ring
      rw [hcast]
      have hsub : (1 : ℝ) / ((k : ℝ) + 2) - 1 / ((k : ℝ) + 3) =
          1 / (((k : ℝ) + 2) * ((k : ℝ) + 3)) := by
        field_simp [h1.ne', h2.ne']; ring
      rw [hsub]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have hsumm_shift : Summable (fun k : ℕ => 1 / ((k + 1 + 2 : ℕ) : ℝ) ^ (2 : ℕ)) :=
      hsumm_r.comp_injective Nat.succ_injective
    have hsum_le : ∑' k : ℕ, 1 / ((k + 1 + 2 : ℕ) : ℝ) ^ (2 : ℕ) ≤ 1 / 2 := by
      rw [← htele.tsum_eq]
      exact hsumm_shift.tsum_le_tsum hle_each htele.summable
    linarith
  have hnorm_tail : ‖∑' n : ℕ, 1 / ((n + 1 : ℕ) + 1 : ℂ) ^ c‖ ≤ 3 / 4 := by
    calc ‖∑' n : ℕ, 1 / ((n + 1 : ℕ) + 1 : ℂ) ^ c‖
        ≤ ∑' n : ℕ, ‖1 / ((n + 1 : ℕ) + 1 : ℂ) ^ c‖ := norm_tsum_le_tsum_norm hsumm_tail_c.norm
      _ = ∑' n : ℕ, 1 / ((n + 2 : ℕ) : ℝ) ^ (2 : ℕ) := by simp_rw [hnorm_term]
      _ ≤ 3 / 4 := htail_le
  have hrev := norm_sub_le (1 + ∑' n : ℕ, 1 / ((n + 1 : ℕ) + 1 : ℂ) ^ c)
    (∑' n : ℕ, 1 / ((n + 1 : ℕ) + 1 : ℂ) ^ c)
  rw [add_sub_cancel_right, norm_one, ← hsplit] at hrev
  linarith

/-- Logarithmic bound on `negLogDerivZetaSubPole` in the vertical strip `σ₂ ≤ Re s ≤ 2`
assuming a zero-free half-plane `Re z > a` with `1/2 ≤ a < σ₂ < 1`. -/
lemma bound_negLogDerivZetaSubPole {a σ₂ : ℝ} (ha : 1 / 2 ≤ a) (hσ : a < σ₂) (hσ2 : σ₂ < 1)
    (h : ∀ z : ℂ, z ≠ 1 → a < z.re → riemannZeta z ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, σ₂ ≤ s.re → s.re ≤ 2 →
      ‖negLogDerivZetaSubPole s‖ ≤ C * Real.log (|s.im| + 4) := by
  have ha0 : 0 < a := by linarith
  have hdiff_F := differentiableOn_negLogDerivZetaSubPole ha0 h
  let K : Set ℂ := {s : ℂ | σ₂ ≤ s.re ∧ s.re ≤ 2 ∧ |s.im| ≤ 4}
  have hK_compact : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have h1 : IsClosed {s : ℂ | σ₂ ≤ s.re} := isClosed_le continuous_const Complex.continuous_re
      have h2 : IsClosed {s : ℂ | s.re ≤ 2} := isClosed_le Complex.continuous_re continuous_const
      have h3 : IsClosed {s : ℂ | |s.im| ≤ 4} :=
        isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const
      exact h1.inter (h2.inter h3)
    · rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
      refine ⟨10, fun s hs => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hnorm : ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
      have hre_abs : |s.re| ≤ 2 := abs_le.mpr ⟨by linarith [hs.1], hs.2.1⟩
      linarith [hs.2.2]
  have hK_sub : K ⊆ {s : ℂ | a < s.re} := fun s hs => by dsimp [K] at hs ⊢; linarith [hs.1]
  obtain ⟨B1, hB1⟩ := hK_compact.exists_bound_of_continuousOn (hdiff_F.continuousOn.mono hK_sub)
  set δ := σ₂ - a
  have hδ : 0 < δ := by dsimp [δ]; linarith
  set C := max (max B1 1) (128 / δ ^ 2 + 1)
  have hC0 : 0 < C := lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) (le_max_left _ _))
  refine ⟨C, hC0, ?_⟩
  intro s hs1 hs2
  have hlog4 : (1 : ℝ) ≤ Real.log (|s.im| + 4) := by
    have h4 : (4 : ℝ) ≤ |s.im| + 4 := by linarith [abs_nonneg s.im]
    have hln4 : (1 : ℝ) ≤ Real.log 4 := by
      have h2 := Real.log_two_gt_d9
      have h4eq : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      linarith
    exact hln4.trans (Real.log_le_log (by norm_num) h4)
  by_cases him : |s.im| ≤ 4
  · have hsK : s ∈ K := ⟨hs1, hs2, him⟩
    have hB1' : ‖negLogDerivZetaSubPole s‖ ≤ C :=
      (hB1 s hsK).trans ((le_max_left _ _).trans (le_max_left _ _))
    nlinarith
  · push_neg at him
    set t := s.im
    set c : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I
    set R : ℝ := 2 - a - δ / 4
    have hR0 : 0 < R := by dsimp [R, δ]; linarith
    have hR2 : R < 2 := by dsimp [R, δ]; linarith
    have hball_prop : ∀ w ∈ Metric.ball c R,
        a + δ / 4 < w.re ∧ (2 : ℝ) ≤ |w.im| ∧ w ≠ 1 ∧ 2 ≤ ‖w - 1‖ ∧ ‖w‖ ≤ |t| + 4 := by
      intro w hw
      have hdist : ‖w - c‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      have hre_diff : |w.re - 2| < R := by
        have := (Complex.abs_re_le_norm (w - c)).trans_lt hdist
        simpa [c] using this
      have him_diff : |w.im - t| < R := by
        have := (Complex.abs_im_le_norm (w - c)).trans_lt hdist
        simpa [c] using this
      have hwre : a + δ / 4 < w.re := by
        rw [abs_lt] at hre_diff; dsimp [R] at hre_diff; linarith
      have hwim : 2 ≤ |w.im| := by
        have htri : |t| - |w.im| ≤ |w.im - t| := by
          have := abs_sub_abs_le_abs_sub t w.im
          rw [abs_sub_comm] at this; exact this
        linarith
      have hw1 : w ≠ 1 := by
        intro h1; rw [h1, Complex.one_im, abs_zero] at hwim; linarith
      have hw1_norm : 2 ≤ ‖w - 1‖ := by
        have := Complex.abs_im_le_norm (w - 1)
        simp only [Complex.sub_im, Complex.one_im, sub_zero] at this
        linarith
      have hwnorm : ‖w‖ ≤ |t| + 4 := by
        have hc_norm : ‖c‖ ≤ 2 + |t| := by
          have := Complex.norm_le_abs_re_add_abs_im c
          simpa [c] using this
        have htri := norm_add_le (w - c) c
        rw [sub_add_cancel] at htri
        linarith
      exact ⟨hwre, hwim, hw1, hw1_norm, hwnorm⟩
    have hzeta_diff : DifferentiableOn ℂ riemannZeta (Metric.ball c R) :=
      fun w hw => (differentiableAt_riemannZeta (hball_prop w hw).2.2.1).differentiableWithinAt
    have hzeta_ne : ∀ w ∈ Metric.ball c R, riemannZeta w ≠ 0 := by
      intro w hw
      have hp := hball_prop w hw
      exact h w hp.2.2.1 (by linarith [hp.1])
    obtain ⟨g, hg_diff, hg_c, hg_deriv, hg_exp⟩ :=
      exists_holomorphic_log_on_ball hzeta_diff hzeta_ne
    set M : ℝ := 4 * Real.log (|t| + 4)
    have hM0 : 0 < M := by dsimp [M]; linarith
    have hg_re : ∀ w ∈ Metric.ball c R, (g w).re < M := by
      intro w hw
      have hp := hball_prop w hw
      have hwre_half : (1 / 2 : ℝ) < w.re := by linarith [hp.1]
      have hz_upper : ‖riemannZeta w‖ ≤ 3 * (|t| + 4) := by
        have heq := zetaMulSubOne_eq_mul_riemannZeta (by linarith) hp.2.2.1
        have hzm1 : ‖w - 1‖ ≠ 0 := (by linarith [hp.2.2.2.1] : 0 < ‖w - 1‖).ne'
        have hnorm_eq : ‖riemannZeta w‖ = ‖zetaMulSubOne w‖ / ‖w - 1‖ := by
          rw [eq_div_iff hzm1, mul_comm, ← norm_mul, ← heq]
        rw [hnorm_eq, div_le_iff₀ (by linarith [hp.2.2.2.1])]
        have h1 := norm_zetaMulSubOne_le (by linarith : 0 < w.re)
        have hdiv : ‖w‖ * ‖w - 1‖ / w.re ≤ 2 * (‖w‖ * ‖w - 1‖) := by
          have := div_le_div_of_nonneg_left (by positivity : 0 ≤ ‖w‖ * ‖w - 1‖)
            (by norm_num : (0 : ℝ) < 1 / 2) hwre_half.le
          linarith
        nlinarith [hp.2.2.2.1, hp.2.2.2.2, norm_nonneg w]
      have hc_lower : (1 / 4 : ℝ) ≤ ‖riemannZeta c‖ := quarter_le_norm_riemannZeta_two_add t
      have hexp_eq : ‖riemannZeta w‖ = ‖riemannZeta c‖ * Real.exp (g w).re := by
        rw [hg_exp w hw, norm_mul, Complex.norm_exp]
      have hexp_le : Real.exp (g w).re ≤ 12 * (|t| + 4) := by
        nlinarith [Real.exp_pos (g w).re]
      have hre_le : (g w).re ≤ Real.log (12 * (|t| + 4)) := by
        rw [← Real.exp_le_exp, Real.exp_log (by linarith [abs_nonneg t])]
        exact hexp_le
      have hlog12 : Real.log (12 * (|t| + 4)) < 4 * Real.log (|t| + 4) := by
        rw [Real.log_mul (by norm_num) (by linarith [abs_nonneg t])]
        have h12 : (12 : ℝ) < (|t| + 4) ^ 3 := by
          have h4 : (4 : ℝ) ≤ |t| + 4 := by linarith [abs_nonneg t]
          have hcube : (4 : ℝ) ^ 3 ≤ (|t| + 4) ^ 3 := by gcongr
          norm_num at hcube
          linarith
        have hlog_lt := Real.log_lt_log (by norm_num) h12
        rw [Real.log_pow] at hlog_lt
        norm_num at hlog_lt
        linarith
      dsimp [M]; linarith
    set r1 : ℝ := 2 - a - δ / 2
    have hg_r1 : ∀ w ∈ Metric.closedBall c r1, ‖g w‖ ≤ (16 / δ) * M := by
      intro w hw
      have hwc : ‖w - c‖ ≤ r1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
      have hw_ball : w ∈ Metric.ball c R := by
        rw [Metric.mem_ball, dist_eq_norm]; dsimp [r1, R] at *; linarith
      have hbc := borel_caratheodory hR0 hM0 hg_diff hg_c hg_re hw_ball
      have hnum : 2 * ‖w - c‖ ≤ 4 := by dsimp [r1, δ] at *; linarith
      have hden : δ / 4 ≤ R - ‖w - c‖ := by dsimp [r1, R] at *; linarith
      have hfrac : 2 * ‖w - c‖ / (R - ‖w - c‖) ≤ 16 / δ := by
        rw [div_le_div_iff₀ (by linarith) hδ]
        nlinarith
      nlinarith
    have hs_ball : s ∈ Metric.ball c R := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsc : s - c = ((s.re - 2 : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [c, t]
      rw [hsc, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      dsimp [R, δ]; linarith
    have hsub_cb : Metric.closedBall s (δ / 2) ⊆ Metric.closedBall c r1 := by
      intro w hw
      rw [Metric.mem_closedBall, dist_eq_norm] at hw ⊢
      have hsc : ‖s - c‖ = 2 - s.re := by
        have hsc' : s - c = ((s.re - 2 : ℝ) : ℂ) := by
          apply Complex.ext <;> simp [c, t]
        rw [hsc', Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
        ring
      have htri := norm_add_le (w - s) (s - c)
      rw [sub_add_sub_cancel] at htri
      dsimp [r1, δ] at *; linarith
    have hdiff_cb : DiffContOnCl ℂ g (Metric.ball s (δ / 2)) := by
      have hsub' : Metric.closedBall s (δ / 2) ⊆ Metric.ball c R :=
        hsub_cb.trans (Metric.closedBall_subset_ball (by dsimp [r1, R]; linarith))
      refine ⟨hg_diff.mono (Metric.ball_subset_closedBall.trans hsub'), ?_⟩
      rw [closure_ball s (by positivity : (δ / 2 : ℝ) ≠ 0)]
      exact hg_diff.continuousOn.mono hsub'
    have hderiv_le : ‖deriv g s‖ ≤ (128 / δ ^ 2) * Real.log (|t| + 4) := by
      have hbd := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity : 0 < δ / 2)
        hdiff_cb (fun u hu => hg_r1 u (hsub_cb (Metric.sphere_subset_closedBall hu)))
      have heq : (16 / δ) * M / (δ / 2) = (128 / δ ^ 2) * Real.log (|t| + 4) := by
        dsimp [M]; field_simp [hδ.ne']; ring
      linarith
    have hsp := hball_prop s hs_ball
    rw [negLogDerivZetaSubPole_eq_of_ne_one (by linarith) hsp.2.2.1 (hzeta_ne s hs_ball)]
    have hderiv_eq : deriv g s = deriv riemannZeta s / riemannZeta s := hg_deriv s hs_ball
    have h1 : ‖-deriv riemannZeta s / riemannZeta s‖ = ‖deriv g s‖ := by
      rw [hderiv_eq, neg_div, norm_neg]
    have h2 : ‖(1 : ℂ) / (s - 1)‖ ≤ 1 / 2 := by
      rw [norm_div, norm_one]
      exact one_div_le_one_div_of_le (by norm_num) hsp.2.2.2.1
    have htri := norm_sub_le (-deriv riemannZeta s / riemannZeta s) (1 / (s - 1))
    have hC_ge : 128 / δ ^ 2 + 1 ≤ C := le_max_right _ _
    have hlog_pos : 0 < Real.log (|t| + 4) := by linarith
    calc ‖-deriv riemannZeta s / riemannZeta s - 1 / (s - 1)‖
        ≤ ‖deriv g s‖ + 1 / 2 := by linarith
      _ ≤ (128 / δ ^ 2) * Real.log (|t| + 4) + 1 * Real.log (|t| + 4) := by linarith
      _ = (128 / δ ^ 2 + 1) * Real.log (|t| + 4) := by ring
      _ ≤ C * Real.log (|t| + 4) := by gcongr

/-- Smoothed Perron kernel via Mellin inversion of `f(u) = (1 - u) * 1_{u ≤ 1}`. -/
lemma perron_kernel_integral {y c : ℝ} (hy : 0 < y) (hc : 0 < c) :
    (1 / (2 * Real.pi) : ℂ) *
      ∫ t : ℝ, (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) /
        (((c : ℂ) + (t : ℂ) * Complex.I) * ((c : ℂ) + 1 + (t : ℂ) * Complex.I)) =
      if 1 ≤ y then ((1 - 1 / y : ℝ) : ℂ) else 0 := by
  let f : ℝ → ℂ := fun u => if u ≤ 1 then ((1 - u : ℝ) : ℂ) else 0
  have hf_cont : Continuous f := by
    have h1 : Continuous (fun u : ℝ => ((max (1 - u) 0 : ℝ) : ℂ)) := by fun_prop
    have heq : f = fun u : ℝ => ((max (1 - u) 0 : ℝ) : ℂ) := by
      ext u; dsimp [f]
      split_ifs with h
      · rw [max_eq_left (by linarith)]
      · rw [max_eq_right (by linarith)]; simp
    rw [heq]; exact h1
  have hmellin_eq : ∀ s : ℂ, 0 < s.re → mellin f s = 1 / (s * (s + 1)) := by
    intro s hs
    have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs
    have hs1 : s + 1 ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this; linarith
    unfold mellin
    have hsplit : ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) • f t =
        ∫ t in Set.Ioc (0 : ℝ) 1, ((t : ℂ) ^ (s - 1) - (t : ℂ) ^ s) := by
      have h1 : ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) • f t =
          ∫ t in Set.Ioc (0 : ℝ) 1, (t : ℂ) ^ (s - 1) • f t := by
        have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 :=
          (Set.Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
        have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi 1) := Set.Ioc_disjoint_Ioi_same
        have hzero : Set.EqOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • f t) (fun _ => 0) (Set.Ioi 1) := by
          intro t ht; simp [f, not_le.mpr (Set.mem_Ioi.mp ht)]
        have hint_ioi : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • f t) (Set.Ioi 1) volume :=
          (integrableOn_zero (μ := volume) (s := Set.Ioi (1 : ℝ))).congr_fun hzero.symm measurableSet_Ioi
        have hint_cpow_Ioc : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1)) (Set.Ioc 0 1) volume := by
          have hr : IntervalIntegrable (fun t : ℝ => t ^ (s.re - 1)) volume 0 1 :=
            intervalIntegral.intervalIntegrable_rpow' (by linarith)
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hr
          refine hr.mono' ?_ ?_
          · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
            intro t ht
            exact (Complex.continuousAt_ofReal_cpow_const t _ (Or.inr ht.1.ne')).continuousWithinAt
          · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
            rw [Complex.norm_cpow_eq_rpow_re_of_pos ht.1]
            simp
        have hint_ioc : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • f t) (Set.Ioc 0 1) volume := by
          refine hint_cpow_Ioc.norm.mono' (hint_cpow_Ioc.aestronglyMeasurable.mul hf_cont.aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          simp only [f, if_pos ht.2, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (by linarith [ht.2] : 0 ≤ 1 - t)]
          nlinarith [ht.1, norm_nonneg ((t : ℂ) ^ (s - 1))]
        rw [hunion, setIntegral_union hdisj measurableSet_Ioi hint_ioc hint_ioi,
          setIntegral_congr_fun measurableSet_Ioi hzero, integral_zero, add_zero]
      rw [h1]
      refine setIntegral_congr_fun measurableSet_Ioc ?_
      intro t ht
      have ht0 : 0 < t := ht.1
      have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
      simp only [f, if_pos ht.2, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one, mul_sub, mul_one]
      congr 1
      calc (t : ℂ) ^ (s - 1) * (t : ℂ)
          = (t : ℂ) ^ (s - 1) * (t : ℂ) ^ (1 : ℂ) := by rw [Complex.cpow_one]
        _ = (t : ℂ) ^ (s - 1 + 1) := (Complex.cpow_add _ _ htc).symm
        _ = (t : ℂ) ^ s := by congr 1; ring
    rw [hsplit, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have h1 : ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (s - 1) = 1 / s := by
      rw [integral_cpow (Or.inl (by simp; linarith))]
      have hsub : s - 1 + 1 = s := by ring
      rw [hsub, Complex.ofReal_one, Complex.ofReal_zero, Complex.one_cpow,
        Complex.zero_cpow hs0, sub_zero]
    have h2 : ∫ t in (0 : ℝ)..1, (t : ℂ) ^ s = 1 / (s + 1) := by
      rw [integral_cpow (Or.inl (by linarith))]
      rw [Complex.ofReal_one, Complex.ofReal_zero, Complex.one_cpow,
        Complex.zero_cpow hs1, sub_zero]
    have hint1 : IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ (s - 1)) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      have hr : IntervalIntegrable (fun t : ℝ => t ^ (s.re - 1)) volume 0 1 :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hr
      refine hr.mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
        intro t ht
        exact (Complex.continuousAt_ofReal_cpow_const t _ (Or.inr ht.1.ne')).continuousWithinAt
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        rw [Complex.norm_cpow_eq_rpow_re_of_pos ht.1]; simp
    have hint2 : IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ s) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      have hr : IntervalIntegrable (fun t : ℝ => t ^ s.re) volume 0 1 :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hr
      refine hr.mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
        intro t ht
        exact (Complex.continuousAt_ofReal_cpow_const t _ (Or.inr ht.1.ne')).continuousWithinAt
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        rw [Complex.norm_cpow_eq_rpow_re_of_pos ht.1]
    rw [intervalIntegral.integral_sub hint1 hint2, h1, h2]
    field_simp [hs0, hs1]
    ring
  have hmc : MellinConvergent f (c : ℂ) := by
    unfold MellinConvergent
    have h_ioc : IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((c : ℂ) - 1) • f t) (Set.Ioc 0 1) volume := by
      have hr : IntervalIntegrable (fun t : ℝ => t ^ (c - 1)) volume 0 1 :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hr
      have hint1 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((c : ℂ) - 1)) (Set.Ioc 0 1) volume := by
        refine hr.mono' ?_ ?_
        · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
          intro t ht
          exact (Complex.continuousAt_ofReal_cpow_const t _ (Or.inr ht.1.ne')).continuousWithinAt
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          rw [Complex.norm_cpow_eq_rpow_re_of_pos ht.1]; simp
      refine hint1.norm.mono' (hint1.aestronglyMeasurable.mul hf_cont.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      simp only [f, if_pos ht.2, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [ht.2] : 0 ≤ 1 - t)]
      nlinarith [ht.1, norm_nonneg ((t : ℂ) ^ ((c : ℂ) - 1))]
    have h_ioi : IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((c : ℂ) - 1) • f t) (Set.Ioi 1) volume := by
      have hzero : Set.EqOn (fun t : ℝ => (t : ℂ) ^ ((c : ℂ) - 1) • f t) (fun _ => 0) (Set.Ioi 1) := by
        intro t ht
        have hgt : ¬ t ≤ 1 := not_le.mpr (Set.mem_Ioi.mp ht)
        simp [f, hgt]
      exact (integrableOn_zero (μ := volume) (s := Set.Ioi (1 : ℝ))).congr_fun hzero.symm measurableSet_Ioi
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := (Set.Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
    rw [hunion]
    exact h_ioc.union h_ioi
  have hint_m : Integrable (fun t : ℝ => mellin f ((c : ℂ) + (t : ℂ) * Complex.I)) volume := by
    have heq : (fun t : ℝ => mellin f ((c : ℂ) + (t : ℂ) * Complex.I)) =
        fun t : ℝ => 1 / (((c : ℂ) + (t : ℂ) * Complex.I) * ((c : ℂ) + 1 + (t : ℂ) * Complex.I)) := by
      ext t
      rw [hmellin_eq _ (by simp; linarith)]
      ring_nf
    rw [heq]
    have hdom : Integrable (fun t : ℝ => (1 / c ^ 2) * (1 + (t / c) ^ 2)⁻¹) volume :=
      (integrable_inv_one_add_sq.comp_div hc.ne').const_mul (1 / c ^ 2)
    refine hdom.mono' ?_ ?_
    · refine Continuous.aestronglyMeasurable ?_
      refine continuous_const.div ?_ ?_
      · fun_prop
      · intro t
        refine mul_ne_zero ?_ ?_
        · intro h0; have := congrArg Complex.re h0; simp at this; linarith
        · intro h0; have := congrArg Complex.re h0; simp at this; linarith
    · filter_upwards with t
      rw [norm_div, norm_one, norm_mul]
      have h1 : c ^ 2 + t ^ 2 = ‖(c : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
      have h2 : c ^ 2 + t ^ 2 ≤ ‖(c : ℂ) + 1 + (t : ℂ) * Complex.I‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; nlinarith
      have hAB : ‖(c : ℂ) + (t : ℂ) * Complex.I‖ ≤ ‖(c : ℂ) + 1 + (t : ℂ) * Complex.I‖ := by
        nlinarith [norm_nonneg ((c : ℂ) + (t : ℂ) * Complex.I),
          norm_nonneg ((c : ℂ) + 1 + (t : ℂ) * Complex.I)]
      have hprod : c ^ 2 + t ^ 2 ≤
          ‖(c : ℂ) + (t : ℂ) * Complex.I‖ * ‖(c : ℂ) + 1 + (t : ℂ) * Complex.I‖ := by
        nlinarith [norm_nonneg ((c : ℂ) + (t : ℂ) * Complex.I)]
      have hpos : 0 < c ^ 2 + t ^ 2 := by positivity
      calc 1 / (‖(c : ℂ) + (t : ℂ) * Complex.I‖ * ‖(c : ℂ) + 1 + (t : ℂ) * Complex.I‖)
          ≤ 1 / (c ^ 2 + t ^ 2) := one_div_le_one_div_of_le hpos hprod
        _ = (1 / c ^ 2) * (1 + (t / c) ^ 2)⁻¹ := by
            field_simp [hc.ne']
  have hinv := mellinInv_mellin_eq c f (inv_pos.mpr hy) hmc hint_m hf_cont.continuousAt
  have hfy : f y⁻¹ = if 1 ≤ y then ((1 - 1 / y : ℝ) : ℂ) else 0 := by
    have hiff : y⁻¹ ≤ 1 ↔ 1 ≤ y := inv_le_one₀ hy
    by_cases hy1 : 1 ≤ y
    · simp [f, hy1, hiff.mpr hy1, one_div]
    · simp [f, hy1, mt hiff.mp hy1]
  rw [hfy] at hinv
  rw [← hinv]
  unfold mellinInv
  simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat,
    one_div, smul_eq_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [hmellin_eq _ (by simp; linarith)]
  have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hcpow : ((y : ℂ))⁻¹ ^ (-((c : ℂ) + (t : ℂ) * Complex.I)) =
      (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) := by
    rw [← Complex.ofReal_inv,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (inv_pos.mpr hy).ne'),
      Complex.cpow_def_of_ne_zero hyc,
      ← Complex.ofReal_log (inv_pos.mpr hy).le, ← Complex.ofReal_log hy.le,
      Real.log_inv, Complex.ofReal_neg]
    congr 1
    ring
  rw [hcpow]
  ring_nf

lemma le_mul_of_le_sq {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h1 : a ≤ b ^ 2) (h2 : a ≤ c ^ 2) : a ≤ b * c := by
  have hsq : a * a ≤ b ^ 2 * c ^ 2 := mul_le_mul h1 h2 ha (sq_nonneg b)
  nlinarith [mul_nonneg hb hc]

lemma integrable_one_add_abs_rpow_neg_three_halves :
    Integrable (fun t : ℝ => (1 + |t|) ^ (-(3 / 2 : ℝ))) volume := by
  have hcont : Continuous (fun t : ℝ => (1 + |t|) ^ (-(3 / 2 : ℝ))) := by
    refine Continuous.rpow (by fun_prop) continuous_const ?_
    intro t; left; linarith [abs_nonneg t]
  have hmid : IntegrableOn (fun t : ℝ => (1 + |t|) ^ (-(3 / 2 : ℝ))) (Set.Icc (-1) 1) volume :=
    hcont.continuousOn.integrableOn_Icc
  have hpos : IntegrableOn (fun t : ℝ => (1 + |t|) ^ (-(3 / 2 : ℝ))) (Set.Ioi 1) volume := by
    refine (integrableOn_Ioi_rpow_of_lt (a := -(3 / 2 : ℝ)) (by norm_num) (by norm_num : (0 : ℝ) < 1)).mono'
      hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 < t := Set.mem_Ioi.mp ht
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_pos (by linarith)]
    exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
  have hneg : IntegrableOn (fun t : ℝ => (1 + |t|) ^ (-(3 / 2 : ℝ))) (Set.Iio (-1)) volume := by
    have hind : (fun t : ℝ => Set.indicator (Set.Ioi (1 : ℝ)) (fun u : ℝ => (1 + |u|) ^ (-(3 / 2 : ℝ))) (-t)) =
        Set.indicator (Set.Iio (-1 : ℝ)) (fun u : ℝ => (1 + |u|) ^ (-(3 / 2 : ℝ))) := by
      ext t; simp [Set.indicator, lt_neg]
    have h1 := ((integrable_indicator_iff measurableSet_Ioi).mpr hpos).comp_neg
    rw [hind, integrable_indicator_iff measurableSet_Iio] at h1
    exact h1
  have huniv : Set.Iio (-1 : ℝ) ∪ Set.Icc (-1) 1 ∪ Set.Ioi 1 = Set.univ := by
    ext t
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, Set.mem_univ, iff_true]
    rcases lt_or_ge t (-1) with h1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases le_or_gt t 1 with h2 | h2
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr h2
  rw [← integrableOn_univ, ← huniv]
  exact (hneg.union hmid).union hpos

/-- Integrated Chebyshev function `ψ₁(x) = ∫_0^x ψ(u) du`. -/
noncomputable def psi1 (x : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..x, Chebyshev.psi u

lemma psi1_eq_sum {x : ℝ} (hx : 0 ≤ x) :
    psi1 x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * (x - n) := by
  unfold psi1
  have hcongr : ∫ u in (0 : ℝ)..x, Chebyshev.psi u =
      ∫ u in (0 : ℝ)..x, ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (if (n : ℝ) ≤ u then ArithmeticFunction.vonMangoldt n else 0) := by
    refine intervalIntegral.integral_congr ?_
    intro u hu
    rw [Set.uIcc_of_le hx] at hu
    dsimp only
    rw [Chebyshev.psi_eq_sum_Icc]
    have h0 : ∑ n ∈ Finset.Icc 0 ⌊u⌋₊, ArithmeticFunction.vonMangoldt n =
        ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, ArithmeticFunction.vonMangoldt n := by
      symm
      refine Finset.sum_subset (Finset.Icc_subset_Icc_left (by omega)) ?_
      intro n hn1 hn2
      simp only [Finset.mem_Icc] at hn1 hn2
      have hn0 : n = 0 := by omega
      subst hn0
      simp
    rw [h0]
    symm
    rw [← Finset.sum_filter]
    congr 1
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.le_floor_iff hx, Nat.le_floor_iff hu.1]
    exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, h2.trans hu.2⟩, h2⟩⟩
  rw [hcongr]
  have hint_piece : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊,
      IntervalIntegrable (fun u : ℝ => if (n : ℝ) ≤ u then ArithmeticFunction.vonMangoldt n else 0)
        volume 0 x := by
    intro n _
    have hmono : Monotone (fun u : ℝ => if (n : ℝ) ≤ u then ArithmeticFunction.vonMangoldt n else 0) := by
      intro u v huv
      dsimp only
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (h1.trans huv) h2
      · exact ArithmeticFunction.vonMangoldt_nonneg
      · exact le_rfl
    exact hmono.intervalIntegrable
  rw [intervalIntegral.integral_finset_sum hint_piece]
  refine Finset.sum_congr rfl ?_
  intro n hn
  have hn_le : (n : ℝ) ≤ x := (Nat.le_floor_iff hx).mp (Finset.mem_Icc.mp hn).2
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (a := (0 : ℝ)) (b := (n : ℝ)) (c := x)
    (f := fun u : ℝ => if (n : ℝ) ≤ u then ArithmeticFunction.vonMangoldt n else 0)
    ((hint_piece n hn).mono_set (Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le hx]; exact ⟨hn_nonneg, hn_le⟩)))
    ((hint_piece n hn).mono_set (Set.uIcc_subset_uIcc_right (by rw [Set.uIcc_of_le hx]; exact ⟨hn_nonneg, hn_le⟩)))).symm
  rw [hsplit]
  have hleft : ∫ u in (0 : ℝ)..(n : ℝ),
      (if (n : ℝ) ≤ u then ArithmeticFunction.vonMangoldt n else 0) = 0 := by
    have hcon : ∫ u in (0 : ℝ)..(n : ℝ),
        (if (n : ℝ) ≤ u then ArithmeticFunction.vonMangoldt n else 0) =
        ∫ _ in (0 : ℝ)..(n : ℝ), (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hae : ∀ᵐ u ∂volume, u ≠ (n : ℝ) := by rw [ae_iff]; simp
      filter_upwards [hae] with u hu hmem
      rw [Set.uIoc_of_le hn_nonneg] at hmem
      have hlt : u < (n : ℝ) := lt_of_le_of_ne hmem.2 hu
      simp [not_le.mpr hlt]
    rw [hcon, intervalIntegral.integral_zero]
  have hright : ∫ u in (n : ℝ)..x,
      (if (n : ℝ) ≤ u then ArithmeticFunction.vonMangoldt n else 0) =
      ArithmeticFunction.vonMangoldt n * (x - n) := by
    have hcon : ∫ u in (n : ℝ)..x,
        (if (n : ℝ) ≤ u then ArithmeticFunction.vonMangoldt n else 0) =
        ∫ _ in (n : ℝ)..x, ArithmeticFunction.vonMangoldt n := by
      refine intervalIntegral.integral_congr ?_
      intro u hu
      rw [Set.uIcc_of_le hn_le] at hu
      simp [hu.1]
    rw [hcon, intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  rw [hleft, hright, zero_add]

lemma psi_le_psi1_diff_div {x h : ℝ} (hx : 0 ≤ x) (hh : 0 < h) :
    Chebyshev.psi x ≤ (psi1 (x + h) - psi1 x) / h := by
  rw [le_div_iff₀ hh]
  unfold psi1
  have hsub : (∫ u in (0 : ℝ)..(x + h), Chebyshev.psi u) - (∫ u in (0 : ℝ)..x, Chebyshev.psi u) =
      ∫ u in x..(x + h), Chebyshev.psi u := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (a := (0 : ℝ)) (b := x) (c := x + h) (μ := volume)
      (Chebyshev.psi_mono.intervalIntegrable)
      (Chebyshev.psi_mono.intervalIntegrable)
    linarith
  rw [hsub]
  have hle : ∫ _ in x..(x + h), Chebyshev.psi x ≤ ∫ u in x..(x + h), Chebyshev.psi u :=
    intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (Chebyshev.psi_mono.intervalIntegrable (μ := volume)) (fun u hu => Chebyshev.psi_mono hu.1)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  linarith

lemma psi1_diff_div_le_psi {x h : ℝ} (hx : 0 ≤ x - h) (hh : 0 < h) :
    (psi1 x - psi1 (x - h)) / h ≤ Chebyshev.psi x := by
  rw [div_le_iff₀ hh]
  unfold psi1
  have hsub : (∫ u in (0 : ℝ)..x, Chebyshev.psi u) - (∫ u in (0 : ℝ)..(x - h), Chebyshev.psi u) =
      ∫ u in (x - h)..x, Chebyshev.psi u := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (a := (0 : ℝ)) (b := x - h) (c := x) (μ := volume)
      (Chebyshev.psi_mono.intervalIntegrable)
      (Chebyshev.psi_mono.intervalIntegrable)
    linarith
  rw [hsub]
  have hle : ∫ u in (x - h)..x, Chebyshev.psi u ≤ ∫ _ in (x - h)..x, Chebyshev.psi x :=
    intervalIntegral.integral_mono_on (by linarith)
      (Chebyshev.psi_mono.intervalIntegrable (μ := volume)) intervalIntegrable_const
      (fun u hu => Chebyshev.psi_mono hu.2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  linarith

lemma ofReal_div_cpow {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (s : ℂ) :
    ((x / y : ℝ) : ℂ) ^ s = (x : ℂ) ^ s * (y : ℂ) ^ (-s) := by
  have hxy : 0 < x / y := div_pos hx hy
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hxy.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
    ← Complex.exp_add, ← Complex.ofReal_log hxy.le, ← Complex.ofReal_log hx.le,
    ← Complex.ofReal_log hy.le, Real.log_div hx.ne' hy.ne', Complex.ofReal_sub]
  congr 1
  ring

/-- Perron integral for the pole term `1 / ((s - 1) s (s + 1))` at `Re s = 2`. -/
lemma pole_perron_integral {x : ℝ} (hx : 1 ≤ x) :
    (1 / (2 * Real.pi) : ℂ) *
      ∫ t : ℝ, (1 / (((2 : ℂ) + (t : ℂ) * Complex.I) - 1)) *
        ((x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I + 1) /
          (((2 : ℂ) + (t : ℂ) * Complex.I) * ((2 : ℂ) + (t : ℂ) * Complex.I + 1))) =
      ((x ^ 2 / 2 - x + 1 / 2 : ℝ) : ℂ) := by
  have hx0 : 0 < x := by linarith
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
  have hK1 := perron_kernel_integral hx0 (by norm_num : (0 : ℝ) < 1)
  have hK2 := perron_kernel_integral hx0 (by norm_num : (0 : ℝ) < 2)
  rw [if_pos hx] at hK1 hK2
  have hint1 : Integrable (fun t : ℝ =>
      (x : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) /
        (((1 : ℂ) + (t : ℂ) * Complex.I) * ((1 : ℂ) + 1 + (t : ℂ) * Complex.I))) volume := by
    have hdom : Integrable (fun t : ℝ => x * (1 + t ^ 2)⁻¹) volume :=
      integrable_inv_one_add_sq.const_mul x
    refine hdom.mono' ?_ ?_
    · refine Continuous.aestronglyMeasurable ?_
      refine (Continuous.cpow continuous_const (by fun_prop) (fun _ => Complex.ofReal_mem_slitPlane.mpr hx0)).div ?_ ?_
      · fun_prop
      · intro t
        refine mul_ne_zero ?_ ?_
        · intro h0; have := congrArg Complex.re h0; simp at this
        · intro h0; have := congrArg Complex.re h0; simp at this
    · filter_upwards with t
      rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx0, norm_mul]
      have hre : ((1 : ℂ) + (t : ℂ) * Complex.I).re = 1 := by simp
      rw [hre, Real.rpow_one]
      have h1 : 1 + t ^ 2 = ‖(1 : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
      have h2 : 1 + t ^ 2 ≤ ‖(1 : ℂ) + 1 + (t : ℂ) * Complex.I‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; nlinarith
      have hAB : ‖(1 : ℂ) + (t : ℂ) * Complex.I‖ ≤ ‖(1 : ℂ) + 1 + (t : ℂ) * Complex.I‖ := by
        nlinarith [norm_nonneg ((1 : ℂ) + (t : ℂ) * Complex.I),
          norm_nonneg ((1 : ℂ) + 1 + (t : ℂ) * Complex.I)]
      have hprod : 1 + t ^ 2 ≤
          ‖(1 : ℂ) + (t : ℂ) * Complex.I‖ * ‖(1 : ℂ) + 1 + (t : ℂ) * Complex.I‖ := by
        nlinarith [norm_nonneg ((1 : ℂ) + (t : ℂ) * Complex.I)]
      rw [div_eq_mul_inv, mul_le_mul_iff_right₀ hx0]
      exact inv_anti₀ (by positivity) hprod
  have hint2 : Integrable (fun t : ℝ =>
      (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I) /
        (((2 : ℂ) + (t : ℂ) * Complex.I) * ((2 : ℂ) + 1 + (t : ℂ) * Complex.I))) volume := by
    have hdom : Integrable (fun t : ℝ => x ^ 2 * (1 + t ^ 2)⁻¹) volume :=
      integrable_inv_one_add_sq.const_mul (x ^ 2)
    refine hdom.mono' ?_ ?_
    · refine Continuous.aestronglyMeasurable ?_
      refine (Continuous.cpow continuous_const (by fun_prop) (fun _ => Complex.ofReal_mem_slitPlane.mpr hx0)).div ?_ ?_
      · fun_prop
      · intro t
        refine mul_ne_zero ?_ ?_
        · intro h0; have := congrArg Complex.re h0; simp at this
        · intro h0; have := congrArg Complex.re h0; simp at this; norm_num at this
    · filter_upwards with t
      rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx0, norm_mul]
      have hre : ((2 : ℂ) + (t : ℂ) * Complex.I).re = 2 := by simp
      rw [hre, Real.rpow_two]
      have h1 : 1 + t ^ 2 ≤ ‖(2 : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; nlinarith
      have h2 : 1 + t ^ 2 ≤ ‖(2 : ℂ) + 1 + (t : ℂ) * Complex.I‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; nlinarith
      have hprod : 1 + t ^ 2 ≤
          ‖(2 : ℂ) + (t : ℂ) * Complex.I‖ * ‖(2 : ℂ) + 1 + (t : ℂ) * Complex.I‖ :=
        le_mul_of_le_sq (by positivity) (norm_nonneg _) (norm_nonneg _) h1 h2
      rw [div_eq_mul_inv, mul_le_mul_iff_right₀ (by positivity)]
      exact inv_anti₀ (by positivity) hprod
  have hsplit : (fun t : ℝ =>
      (1 / (((2 : ℂ) + (t : ℂ) * Complex.I) - 1)) *
        ((x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I + 1) /
          (((2 : ℂ) + (t : ℂ) * Complex.I) * ((2 : ℂ) + (t : ℂ) * Complex.I + 1)))) =
      fun t : ℝ =>
        ((x : ℂ) ^ 2 / 2) * ((x : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) /
          (((1 : ℂ) + (t : ℂ) * Complex.I) * ((1 : ℂ) + 1 + (t : ℂ) * Complex.I))) -
        ((x : ℂ) / 2) * ((x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I) /
          (((2 : ℂ) + (t : ℂ) * Complex.I) * ((2 : ℂ) + 1 + (t : ℂ) * Complex.I))) := by
    ext t
    set s : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I
    have hs1 : s - 1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp [s] at this; norm_num at this
    have hs0 : s ≠ 0 := by intro h; have := congrArg Complex.re h; simp [s] at this
    have hs2 : s + 1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp [s] at this; norm_num at this
    have heq1 : (1 : ℂ) + (t : ℂ) * Complex.I = s - 1 := by dsimp [s]; ring
    have heq2 : (1 : ℂ) + 1 + (t : ℂ) * Complex.I = s := by dsimp [s]; ring
    have heq3 : (2 : ℂ) + 1 + (t : ℂ) * Complex.I = s + 1 := by dsimp [s]; ring
    have hpow1 : (x : ℂ) ^ (s + 1) = (x : ℂ) ^ 2 * (x : ℂ) ^ (s - 1) := by
      have h2 : (x : ℂ) ^ (2 : ℂ) = (x : ℂ) ^ 2 := by norm_cast
      rw [← h2, ← Complex.cpow_add _ _ hxc]; congr 1; ring
    have hpow2 : (x : ℂ) ^ (s + 1) = (x : ℂ) * (x : ℂ) ^ s := by
      calc (x : ℂ) ^ (s + 1) = (x : ℂ) ^ ((1 : ℂ) + s) := by congr 1; ring
        _ = (x : ℂ) ^ (1 : ℂ) * (x : ℂ) ^ s := Complex.cpow_add _ _ hxc
        _ = (x : ℂ) * (x : ℂ) ^ s := by rw [Complex.cpow_one]
    rw [heq1, heq2, heq3]
    field_simp [hs1, hs0, hs2]
    linear_combination (s + 1) * hpow1 - (s - 1) * hpow2
  rw [hsplit, integral_sub (hint1.const_mul _) (hint2.const_mul _),
    integral_const_mul, integral_const_mul]
  push_cast at hK1 hK2
  have hcomb : (1 / (2 * Real.pi) : ℂ) *
      ((((x : ℂ) ^ 2 / 2) * ∫ t : ℝ, (x : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) /
          (((1 : ℂ) + (t : ℂ) * Complex.I) * ((1 : ℂ) + 1 + (t : ℂ) * Complex.I))) -
        (((x : ℂ) / 2) * ∫ t : ℝ, (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I) /
          (((2 : ℂ) + (t : ℂ) * Complex.I) * ((2 : ℂ) + 1 + (t : ℂ) * Complex.I)))) =
      ((x : ℂ) ^ 2 / 2) * ((1 - 1 / x : ℝ) : ℂ) - ((x : ℂ) / 2) * ((1 - 1 / x : ℝ) : ℂ) := by
    rw [mul_sub]
    have hA : (1 / (2 * Real.pi) : ℂ) *
        (((x : ℂ) ^ 2 / 2) * ∫ t : ℝ, (x : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) /
          (((1 : ℂ) + (t : ℂ) * Complex.I) * ((1 : ℂ) + 1 + (t : ℂ) * Complex.I))) =
        ((x : ℂ) ^ 2 / 2) * ((1 - 1 / x : ℝ) : ℂ) := by
      push_cast; rw [← hK1]; ring
    have hB : (1 / (2 * Real.pi) : ℂ) *
        (((x : ℂ) / 2) * ∫ t : ℝ, (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I) /
          (((2 : ℂ) + (t : ℂ) * Complex.I) * ((2 : ℂ) + 1 + (t : ℂ) * Complex.I))) =
        ((x : ℂ) / 2) * ((1 - 1 / x : ℝ) : ℂ) := by
      push_cast; rw [← hK2]; ring
    rw [hA, hB]
  rw [hcomb]
  push_cast
  field_simp [hxc]
  ring

/-- Perron integral for `ψ₁(x) - (x²/2 - x + 1/2)` along `Re s = 2`. -/
lemma psi1_sub_main_eq_integral_two {x : ℝ} (hx : 1 ≤ x) :
    ((psi1 x - (x ^ 2 / 2 - x + 1 / 2) : ℝ) : ℂ) =
      (1 / (2 * Real.pi) : ℂ) *
        ∫ t : ℝ, negLogDerivZetaSubPole ((2 : ℂ) + (t : ℂ) * Complex.I) *
          ((x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I + 1) /
            (((2 : ℂ) + (t : ℂ) * Complex.I) * ((2 : ℂ) + (t : ℂ) * Complex.I + 1))) := by
  have hx0 : 0 < x := by linarith
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
  let F : ℕ → ℝ → ℂ := fun n t =>
    if n = 0 then 0 else
      (ArithmeticFunction.vonMangoldt n : ℂ) * ((n : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I))) *
        ((x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I + 1) /
          (((2 : ℂ) + (t : ℂ) * Complex.I) * ((2 : ℂ) + (t : ℂ) * Complex.I + 1)))
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) volume := by
    intro n
    by_cases hn : n = 0
    · subst hn; simp [F]; exact aestronglyMeasurable_const
    · have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hcont : Continuous (F n) := by
        simp only [F, if_neg hn]
        have hncast : (((n : ℝ) : ℂ)) = (n : ℂ) := by push_cast; rfl
        have hc1 : Continuous (fun t : ℝ => (n : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I))) := by
          rw [← hncast]
          exact Continuous.cpow continuous_const (by fun_prop)
            (fun _ => Complex.ofReal_mem_slitPlane.mpr hn0)
        have hc2 : Continuous (fun t : ℝ => (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I + 1)) :=
          Continuous.cpow continuous_const (by fun_prop)
            (fun _ => Complex.ofReal_mem_slitPlane.mpr hx0)
        have hc3 : Continuous (fun t : ℝ =>
            (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I + 1) /
              (((2 : ℂ) + (t : ℂ) * Complex.I) * ((2 : ℂ) + (t : ℂ) * Complex.I + 1))) := by
          refine hc2.div (by fun_prop) ?_
          intro t
          refine mul_ne_zero ?_ ?_
          · intro h0; have := congrArg Complex.re h0; simp at this
          · intro h0; have := congrArg Complex.re h0; simp at this; norm_num at this
        exact (continuous_const.mul hc1).mul hc3
      exact hcont.aestronglyMeasurable
  have hF_norm : ∀ n : ℕ, ∀ t : ℝ,
      ‖F n t‖ ≤ (if n = 0 then 0 else ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (2 : ℕ)) *
        (x ^ 3 * (1 + t ^ 2)⁻¹) := by
    intro n t
    by_cases hn : n = 0
    · subst hn; simp [F]
    · simp only [F, if_neg hn, norm_mul, norm_div]
      have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hncast : (((n : ℝ) : ℂ)) = (n : ℂ) := by push_cast; rfl
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        ← hncast, Complex.norm_cpow_eq_rpow_re_of_pos hn0, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      have hre1 : (-((2 : ℂ) + (t : ℂ) * Complex.I)).re = -2 := by simp
      have hre2 : ((2 : ℂ) + (t : ℂ) * Complex.I + 1).re = 3 := by simp; norm_num
      rw [hre1, hre2, Real.rpow_neg hn0.le, Real.rpow_two, Real.rpow_ofNat]
      have h1 : 1 + t ^ 2 ≤ ‖(2 : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; nlinarith
      have h2 : 1 + t ^ 2 ≤ ‖(2 : ℂ) + (t : ℂ) * Complex.I + 1‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; nlinarith
      have hprod : 1 + t ^ 2 ≤
          ‖(2 : ℂ) + (t : ℂ) * Complex.I‖ * ‖(2 : ℂ) + (t : ℂ) * Complex.I + 1‖ :=
        le_mul_of_le_sq (by positivity) (norm_nonneg _) (norm_nonneg _) h1 h2
      have hdiv_le : x ^ 3 / (‖(2 : ℂ) + (t : ℂ) * Complex.I‖ * ‖(2 : ℂ) + (t : ℂ) * Complex.I + 1‖) ≤
          x ^ 3 * (1 + t ^ 2)⁻¹ := by
        rw [div_eq_mul_inv, mul_le_mul_iff_right₀ (by positivity)]
        exact inv_anti₀ (by positivity) hprod
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hdiv_le (by positivity)
  have hsumm_vm : Summable (fun n : ℕ =>
      if n = 0 then (0 : ℝ) else ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (2 : ℕ)) := by
    have hbase : Summable (fun n : ℕ => (2 : ℝ) * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
      (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left 2
    refine hbase.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => ?_)
    by_cases hn : n = 0
    · subst hn; simp
    · simp only [if_neg hn]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
      have hlog : Real.log (n : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn0 (1 / 2 : ℝ))
        rw [Real.log_rpow hn0] at h1
        linarith
      have hvm := ArithmeticFunction.vonMangoldt_le_log (n := n)
      calc ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (2 : ℕ)
          ≤ (2 * (n : ℝ) ^ (1 / 2 : ℝ)) / (n : ℝ) ^ (2 : ℕ) := by gcongr; linarith
        _ = 2 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
            rw [← Real.rpow_natCast, div_eq_mul_inv, mul_assoc, ← Real.rpow_neg hn0.le,
              ← Real.rpow_add hn0, ← Real.rpow_neg hn0.le]
            congr 2; norm_num
  have hF_int : ∀ n : ℕ, Integrable (F n) volume := by
    intro n
    exact ((integrable_inv_one_add_sq.const_mul (x ^ 3)).const_mul _).mono' (hF_meas n)
      (Eventually.of_forall (hF_norm n))
  have hsumm_int : Summable (fun n : ℕ => ∫ t : ℝ, ‖F n t‖) := by
    have hC : 0 ≤ ∫ t : ℝ, x ^ 3 * (1 + t ^ 2)⁻¹ :=
      integral_nonneg (fun _ => by positivity)
    refine (hsumm_vm.mul_right (∫ t : ℝ, x ^ 3 * (1 + t ^ 2)⁻¹)).of_nonneg_of_le
      (fun n => integral_nonneg (fun _ => norm_nonneg _)) (fun n => ?_)
    rw [← integral_const_mul]
    exact integral_mono (hF_int n).norm
      ((integrable_inv_one_add_sq.const_mul (x ^ 3)).const_mul _) (hF_norm n)
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hsumm_int
  have hterm_int : ∀ n : ℕ,
      (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, F n t =
        if n ≠ 0 ∧ (n : ℝ) ≤ x then ((ArithmeticFunction.vonMangoldt n * (x - n) : ℝ) : ℂ) else 0 := by
    intro n
    by_cases hn : n = 0
    · subst hn; simp [F]
    · have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hK := perron_kernel_integral (div_pos hx0 hn0) (by norm_num : (0 : ℝ) < 2)
      have hFn_eq : F n = fun t : ℝ =>
          ((ArithmeticFunction.vonMangoldt n : ℂ) * (x : ℂ)) *
            (((x / (n : ℝ) : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I) /
              (((2 : ℂ) + (t : ℂ) * Complex.I) * ((2 : ℂ) + 1 + (t : ℂ) * Complex.I))) := by
        ext t
        simp only [F, if_neg hn]
        set s : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I
        rw [ofReal_div_cpow hx0 hn0 s]
        have hpow : (x : ℂ) ^ (s + 1) = (x : ℂ) * (x : ℂ) ^ s := by
          calc (x : ℂ) ^ (s + 1) = (x : ℂ) ^ ((1 : ℂ) + s) := by congr 1; ring
            _ = (x : ℂ) ^ (1 : ℂ) * (x : ℂ) ^ s := Complex.cpow_add _ _ hxc
            _ = (x : ℂ) * (x : ℂ) ^ s := by rw [Complex.cpow_one]
        have hadd : (2 : ℂ) + 1 + (t : ℂ) * Complex.I = s + 1 := by dsimp [s]; ring
        have hncast : (((n : ℝ) : ℂ)) = (n : ℂ) := by push_cast; rfl
        rw [hpow, hadd, hncast]
        ring
      rw [hFn_eq, integral_const_mul]
      push_cast at hK
      have hmul : (1 / (2 * Real.pi) : ℂ) *
          (((ArithmeticFunction.vonMangoldt n : ℂ) * (x : ℂ)) *
            ∫ t : ℝ, ((x / (n : ℝ) : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I) /
              (((2 : ℂ) + (t : ℂ) * Complex.I) * ((2 : ℂ) + 1 + (t : ℂ) * Complex.I))) =
          ((ArithmeticFunction.vonMangoldt n : ℂ) * (x : ℂ)) *
            (if 1 ≤ x / (n : ℝ) then ((1 - 1 / (x / (n : ℝ)) : ℝ) : ℂ) else 0) := by
        have hK' : (1 / (2 * Real.pi) : ℂ) *
            ∫ t : ℝ, ((x / (n : ℝ) : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I) /
              (((2 : ℂ) + (t : ℂ) * Complex.I) * ((2 : ℂ) + 1 + (t : ℂ) * Complex.I)) =
            if 1 ≤ x / (n : ℝ) then ((1 - 1 / (x / (n : ℝ)) : ℝ) : ℂ) else 0 := by
          convert hK using 2
          · congr 1; ext t; push_cast; rfl
          · push_cast; rfl
        rw [← hK']; ring
      rw [hmul]
      have hiff : 1 ≤ x / (n : ℝ) ↔ (n : ℝ) ≤ x := by rw [le_div_iff₀ hn0, one_mul]
      by_cases hnx : (n : ℝ) ≤ x
      · rw [if_pos (hiff.mpr hnx), if_pos ⟨hn, hnx⟩]
        push_cast
        field_simp [hxc]
      · rw [if_neg (mt hiff.mp hnx), if_neg (by tauto), mul_zero]
  have htsum_eq_psi1 : ∑' n : ℕ, (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, F n t = ((psi1 x : ℝ) : ℂ) := by
    simp_rw [hterm_int]
    rw [tsum_eq_sum (s := Finset.Icc 1 ⌊x⌋₊)]
    · rw [psi1_eq_sum (by linarith), Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn' := Finset.mem_Icc.mp hn
      rw [if_pos ⟨Nat.ne_of_gt hn'.1, (Nat.le_floor_iff (by linarith)).mp hn'.2⟩]
    · intro n hn
      rw [if_neg]
      rintro ⟨h1, h2⟩
      exact hn (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero h1, (Nat.le_floor_iff (by linarith)).mpr h2⟩)
  have htsum_inside : ∀ t : ℝ,
      ∑' n : ℕ, F n t =
        (negLogDerivZetaSubPole ((2 : ℂ) + (t : ℂ) * Complex.I) +
          1 / (((2 : ℂ) + (t : ℂ) * Complex.I) - 1)) *
          ((x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I + 1) /
            (((2 : ℂ) + (t : ℂ) * Complex.I) * ((2 : ℂ) + (t : ℂ) * Complex.I + 1))) := by
    intro t
    set s : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I
    have hsre : 1 < s.re := by simp [s]
    rw [negLogDerivZetaSubPole_add_pole_eq_LSeries hsre, LSeries]
    rw [← tsum_mul_right]
    congr 1; ext n
    by_cases hn : n = 0
    · subst hn; simp [F, LSeries.term]
    · simp only [F, if_neg hn, LSeries.term_of_ne_zero hn, Complex.cpow_neg, div_eq_mul_inv]
      rfl
  have hpsi1_int : ((psi1 x : ℝ) : ℂ) =
      (1 / (2 * Real.pi) : ℂ) *
        ∫ t : ℝ, (negLogDerivZetaSubPole ((2 : ℂ) + (t : ℂ) * Complex.I) +
          1 / (((2 : ℂ) + (t : ℂ) * Complex.I) - 1)) *
          ((x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I + 1) /
            (((2 : ℂ) + (t : ℂ) * Complex.I) * ((2 : ℂ) + (t : ℂ) * Complex.I + 1))) := by
    rw [← htsum_eq_psi1, tsum_mul_left, hswap]
    congr 1
    refine integral_congr_ae (Eventually.of_forall htsum_inside)
  have hint_total : Integrable (fun t : ℝ =>
      (negLogDerivZetaSubPole ((2 : ℂ) + (t : ℂ) * Complex.I) +
        1 / (((2 : ℂ) + (t : ℂ) * Complex.I) - 1)) *
        ((x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I + 1) /
          (((2 : ℂ) + (t : ℂ) * Complex.I) * ((2 : ℂ) + (t : ℂ) * Complex.I + 1)))) volume := by
    have hdom : Integrable (fun t : ℝ =>
        (∑' n : ℕ, if n = 0 then (0 : ℝ) else ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (2 : ℕ)) *
          (x ^ 3 * (1 + t ^ 2)⁻¹)) volume :=
      (integrable_inv_one_add_sq.const_mul (x ^ 3)).const_mul _
    refine hdom.mono' ?_ ?_
    · refine Continuous.aestronglyMeasurable ?_
      have hdiff_F := differentiableOn_negLogDerivZetaSubPole (a := 1) (by norm_num)
        (fun z _ hz => riemannZeta_ne_zero_of_one_le_re hz.le)
      have hc1 : Continuous (fun t : ℝ => negLogDerivZetaSubPole ((2 : ℂ) + (t : ℂ) * Complex.I)) :=
        hdiff_F.continuousOn.comp_continuous (by fun_prop) (fun _ => by simp)
      have hc2 : Continuous (fun t : ℝ => (1 : ℂ) / (((2 : ℂ) + (t : ℂ) * Complex.I) - 1)) :=
        continuous_const.div (by fun_prop) (fun t => by
          intro h0; have := congrArg Complex.re h0; simp at this; norm_num at this)
      have hc3 : Continuous (fun t : ℝ => (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I + 1)) :=
        Continuous.cpow continuous_const (by fun_prop)
          (fun _ => Complex.ofReal_mem_slitPlane.mpr hx0)
      have hc4 : Continuous (fun t : ℝ =>
          (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I + 1) /
            (((2 : ℂ) + (t : ℂ) * Complex.I) * ((2 : ℂ) + (t : ℂ) * Complex.I + 1))) :=
        hc3.div (by fun_prop) (fun t => mul_ne_zero
          (fun h0 => by have := congrArg Complex.re h0; simp at this)
          (fun h0 => by have := congrArg Complex.re h0; simp at this; norm_num at this))
      exact (hc1.add hc2).mul hc4
    · filter_upwards with t
      rw [← htsum_inside t]
      have hsumm_t : Summable (fun n : ℕ => ‖F n t‖) :=
        (hsumm_vm.mul_right (x ^ 3 * (1 + t ^ 2)⁻¹)).of_nonneg_of_le
          (fun _ => norm_nonneg _) (fun n => hF_norm n t)
      calc ‖∑' n : ℕ, F n t‖
          ≤ ∑' n : ℕ, ‖F n t‖ := norm_tsum_le_tsum_norm hsumm_t
        _ ≤ ∑' n : ℕ, (if n = 0 then (0 : ℝ) else ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (2 : ℕ)) *
              (x ^ 3 * (1 + t ^ 2)⁻¹) :=
            hsumm_t.tsum_le_tsum (fun n => hF_norm n t) (hsumm_vm.mul_right _)
        _ = (∑' n : ℕ, if n = 0 then (0 : ℝ) else ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (2 : ℕ)) *
              (x ^ 3 * (1 + t ^ 2)⁻¹) := tsum_mul_right
  have hint_pole : Integrable (fun t : ℝ =>
      (1 / (((2 : ℂ) + (t : ℂ) * Complex.I) - 1)) *
        ((x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I + 1) /
          (((2 : ℂ) + (t : ℂ) * Complex.I) * ((2 : ℂ) + (t : ℂ) * Complex.I + 1)))) volume := by
    have hdom : Integrable (fun t : ℝ => x ^ 3 * (1 + t ^ 2)⁻¹) volume :=
      integrable_inv_one_add_sq.const_mul (x ^ 3)
    refine hdom.mono' ?_ ?_
    · refine Continuous.aestronglyMeasurable ?_
      refine (continuous_const.div (by fun_prop) (fun t => by
        intro h0; have := congrArg Complex.re h0; simp at this; norm_num at this)).mul ?_
      refine (Continuous.cpow continuous_const (by fun_prop)
        (fun _ => Complex.ofReal_mem_slitPlane.mpr hx0)).div ?_ ?_
      · fun_prop
      · intro t
        refine mul_ne_zero ?_ ?_
        · intro h0; have := congrArg Complex.re h0; simp at this
        · intro h0; have := congrArg Complex.re h0; simp at this; norm_num at this
    · filter_upwards with t
      rw [norm_mul, norm_div, norm_one, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx0, norm_mul]
      have hre : ((2 : ℂ) + (t : ℂ) * Complex.I + 1).re = 3 := by simp; norm_num
      rw [hre, Real.rpow_ofNat]
      have hsm1 : 1 ≤ ‖(2 : ℂ) + (t : ℂ) * Complex.I - 1‖ := by
        have := Complex.abs_re_le_norm ((2 : ℂ) + (t : ℂ) * Complex.I - 1)
        simp at this
        norm_num at this
        linarith
      have h1 : 1 + t ^ 2 ≤ ‖(2 : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; nlinarith
      have h2 : 1 + t ^ 2 ≤ ‖(2 : ℂ) + (t : ℂ) * Complex.I + 1‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; nlinarith
      have hprod : 1 + t ^ 2 ≤
          ‖(2 : ℂ) + (t : ℂ) * Complex.I‖ * ‖(2 : ℂ) + (t : ℂ) * Complex.I + 1‖ :=
        le_mul_of_le_sq (by positivity) (norm_nonneg _) (norm_nonneg _) h1 h2
      have hinv1 : 1 / ‖(2 : ℂ) + (t : ℂ) * Complex.I - 1‖ ≤ 1 := by
        rw [div_le_one (by linarith)]; exact hsm1
      have hdiv_le : x ^ 3 / (‖(2 : ℂ) + (t : ℂ) * Complex.I‖ * ‖(2 : ℂ) + (t : ℂ) * Complex.I + 1‖) ≤
          x ^ 3 * (1 + t ^ 2)⁻¹ := by
        rw [div_eq_mul_inv, mul_le_mul_iff_right₀ (by positivity)]
        exact inv_anti₀ (by positivity) hprod
      nlinarith [div_nonneg (pow_nonneg hx0.le 3) (mul_nonneg (norm_nonneg ((2 : ℂ) + (t : ℂ) * Complex.I))
        (norm_nonneg ((2 : ℂ) + (t : ℂ) * Complex.I + 1)))]
  rw [Complex.ofReal_sub, hpsi1_int, ← pole_perron_integral hx, ← mul_sub,
    ← integral_sub hint_total hint_pole]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  ring

/-- Contour shift of the Perron integral for `ψ₁(x) - (x²/2 - x + 1/2)` from `Re s = 2`
to `Re s = σ₂` using Cauchy's rectangle theorem. -/
lemma psi1_sub_main_eq_integral_shift {a σ₂ C : ℝ} (ha : 1 / 2 ≤ a) (hσ : a < σ₂) (hσ2 : σ₂ < 1)
    (h : ∀ z : ℂ, z ≠ 1 → a < z.re → riemannZeta z ≠ 0)
    (hC : 0 < C)
    (hbound : ∀ s : ℂ, σ₂ ≤ s.re → s.re ≤ 2 →
      ‖negLogDerivZetaSubPole s‖ ≤ C * Real.log (|s.im| + 4))
    {x : ℝ} (hx : 1 ≤ x) :
    ((psi1 x - (x ^ 2 / 2 - x + 1 / 2) : ℝ) : ℂ) =
      (1 / (2 * Real.pi) : ℂ) *
        ∫ t : ℝ, negLogDerivZetaSubPole ((σ₂ : ℂ) + (t : ℂ) * Complex.I) *
          ((x : ℂ) ^ ((σ₂ : ℂ) + (t : ℂ) * Complex.I + 1) /
            (((σ₂ : ℂ) + (t : ℂ) * Complex.I) * ((σ₂ : ℂ) + (t : ℂ) * Complex.I + 1))) := by
  rw [psi1_sub_main_eq_integral_two hx]
  congr 1
  have hx0 : 0 < x := by linarith
  have ha0 : 0 < a := by linarith
  let G : ℂ → ℂ := fun s =>
    negLogDerivZetaSubPole s * ((x : ℂ) ^ (s + 1) / (s * (s + 1)))
  have hG_diff : DifferentiableOn ℂ G {s : ℂ | a < s.re} := by
    have hF := differentiableOn_negLogDerivZetaSubPole ha0 h
    refine hF.mul ?_
    refine (DifferentiableOn.const_cpow (differentiableOn_id.add (differentiableOn_const 1))
      (Or.inl (Complex.ofReal_ne_zero.mpr hx0.ne'))).div
      (differentiableOn_id.mul (differentiableOn_id.add (differentiableOn_const 1))) ?_
    intro s hs
    refine mul_ne_zero ?_ ?_
    · intro h0; rw [h0] at hs; simp at hs; linarith
    · intro h0; have := congrArg Complex.re h0; have hs' : a < s.re := hs; simp at this; linarith
  have hint_line : ∀ σ : ℝ, σ₂ ≤ σ → σ ≤ 2 →
      Integrable (fun t : ℝ => G ((σ : ℂ) + (t : ℂ) * Complex.I)) volume := by
    intro σ hσl hσu
    have hσ0 : (1 / 2 : ℝ) < σ := by linarith
    have hdom : Integrable (fun t : ℝ => (32 * C * x ^ 3) * (1 + |t|) ^ (-(3 / 2 : ℝ))) volume :=
      integrable_one_add_abs_rpow_neg_three_halves.const_mul (32 * C * x ^ 3)
    refine hdom.mono' ?_ ?_
    · refine Continuous.aestronglyMeasurable ?_
      refine (hG_diff.continuousOn.comp_continuous (by fun_prop) ?_)
      intro t; simp; linarith
    · filter_upwards with t
      dsimp only [G]
      rw [norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx0, norm_mul]
      have hF_bd := hbound ((σ : ℂ) + (t : ℂ) * Complex.I) (by simp [hσl]) (by simp [hσu])
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
        Complex.add_im, Complex.mul_im, zero_add] at hF_bd
      have hxpow : x ^ (((σ : ℂ) + (t : ℂ) * Complex.I + 1).re) ≤ x ^ 3 := by
        have hre : ((σ : ℂ) + (t : ℂ) * Complex.I + 1).re = σ + 1 := by simp
        rw [hre, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num; linarith)
      have hden1 : (1 / 4 : ℝ) * (1 + t ^ 2) ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; nlinarith
      have hden2 : (1 / 4 : ℝ) * (1 + t ^ 2) ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I + 1‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; nlinarith
      have hden : (1 / 4 : ℝ) * (1 + t ^ 2) ≤
          ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ * ‖(σ : ℂ) + (t : ℂ) * Complex.I + 1‖ :=
        le_mul_of_le_sq (by positivity) (norm_nonneg _) (norm_nonneg _) hden1 hden2
      have hlog_le : Real.log (|t| + 4) ≤ 4 * (1 + |t|) ^ (1 / 2 : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith [abs_nonneg t] : 0 < |t| + 4) (1 / 2 : ℝ))
        rw [Real.log_rpow (by linarith [abs_nonneg t])] at h1
        have h2 : (|t| + 4) ≤ 4 * (1 + |t|) := by linarith [abs_nonneg t]
        have h3 : (|t| + 4) ^ (1 / 2 : ℝ) ≤ (4 * (1 + |t|)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by linarith [abs_nonneg t]) h2 (by norm_num)
        rw [Real.mul_rpow (by norm_num) (by positivity),
          show (4 : ℝ) ^ (1 / 2 : ℝ) = 2 by rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h3
        linarith
      have h1t : (1 + |t|) ^ 2 ≤ 2 * (1 + t ^ 2) := by nlinarith [sq_nonneg (|t| - 1), sq_abs t]
      have hquot : Real.log (|t| + 4) / (1 + t ^ 2) ≤ 8 * (1 + |t|) ^ (-(3 / 2 : ℝ)) := by
        rw [div_le_iff₀ (by positivity)]
        have hpow : (1 + |t|) ^ (1 / 2 : ℝ) = (1 + |t|) ^ (-(3 / 2 : ℝ)) * (1 + |t|) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_add (by positivity)]; congr 1; norm_num
        nlinarith [Real.rpow_nonneg (by positivity : 0 ≤ 1 + |t|) (-(3 / 2 : ℝ))]
      have hlog0 : 0 ≤ Real.log (|t| + 4) := Real.log_nonneg (by linarith [abs_nonneg t])
      calc ‖negLogDerivZetaSubPole ((σ : ℂ) + (t : ℂ) * Complex.I)‖ *
            (x ^ ((σ : ℂ) + (t : ℂ) * Complex.I + 1).re /
              (‖(σ : ℂ) + (t : ℂ) * Complex.I‖ * ‖(σ : ℂ) + (t : ℂ) * Complex.I + 1‖))
          ≤ (C * Real.log (|t| + 4)) * (x ^ 3 / ((1 / 4) * (1 + t ^ 2))) := by gcongr
        _ = (4 * C * x ^ 3) * (Real.log (|t| + 4) / (1 + t ^ 2)) := by
            field_simp [(by positivity : (0 : ℝ) < 1 + t ^ 2).ne']
        _ ≤ (4 * C * x ^ 3) * (8 * (1 + |t|) ^ (-(3 / 2 : ℝ))) := by gcongr
        _ = (32 * C * x ^ 3) * (1 + |t|) ^ (-(3 / 2 : ℝ)) := by ring
  have hrect : ∀ T : ℝ, 0 < T →
      (∫ t in (-T)..T, G ((2 : ℂ) + (t : ℂ) * Complex.I)) -
        (∫ t in (-T)..T, G ((σ₂ : ℂ) + (t : ℂ) * Complex.I)) =
      Complex.I * ((∫ σ in σ₂..2, G ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
        (∫ σ in σ₂..2, G ((σ : ℂ) + (T : ℂ) * Complex.I))) := by
    intro T hT
    set z : ℂ := (σ₂ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I
    set w : ℂ := (2 : ℂ) + (T : ℂ) * Complex.I
    have hsub : Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im ⊆ {s : ℂ | a < s.re} := by
      intro s hs
      have hre := hs.1
      have hzre : z.re = σ₂ := by simp [z]
      have hwre : w.re = 2 := by simp [w]
      rw [hzre, hwre, Set.uIcc_of_le (by linarith)] at hre
      dsimp; linarith [hre.1]
    have hsub_o : Set.uIoo z.re w.re ×ℂ Set.uIoo z.im w.im ⊆ {s : ℂ | a < s.re} := by
      intro s hs
      exact hsub ⟨Set.uIoo_subset_uIcc_self hs.1, Set.uIoo_subset_uIcc_self hs.2⟩
    have hcauchy := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
      G z w (hG_diff.continuousOn.mono hsub) (hG_diff.mono hsub_o)
    have hzre : z.re = σ₂ := by simp [z]
    have hwre : w.re = 2 := by simp [w]
    have hzim : z.im = -T := by simp [z]
    have hwim : w.im = T := by simp [w]
    rw [hzre, hwre, hzim, hwim] at hcauchy
    simp only [smul_eq_mul, Complex.ofReal_ofNat] at hcauchy
    have hsub_eq : Complex.I *
        ((∫ t in (-T)..T, G ((2 : ℂ) + (t : ℂ) * Complex.I)) -
          (∫ t in (-T)..T, G ((σ₂ : ℂ) + (t : ℂ) * Complex.I))) =
        (∫ σ in σ₂..2, G ((σ : ℂ) + (T : ℂ) * Complex.I)) -
          (∫ σ in σ₂..2, G ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) := by
      linear_combination hcauchy
    calc (∫ t in (-T)..T, G ((2 : ℂ) + (t : ℂ) * Complex.I)) -
          (∫ t in (-T)..T, G ((σ₂ : ℂ) + (t : ℂ) * Complex.I))
        = (-Complex.I) * (Complex.I *
            ((∫ t in (-T)..T, G ((2 : ℂ) + (t : ℂ) * Complex.I)) -
              (∫ t in (-T)..T, G ((σ₂ : ℂ) + (t : ℂ) * Complex.I)))) := by
          rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
      _ = (-Complex.I) * ((∫ σ in σ₂..2, G ((σ : ℂ) + (T : ℂ) * Complex.I)) -
            (∫ σ in σ₂..2, G ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))) := by rw [hsub_eq]
      _ = Complex.I * ((∫ σ in σ₂..2, G ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
            (∫ σ in σ₂..2, G ((σ : ℂ) + (T : ℂ) * Complex.I))) := by ring
  have hlim_lhs : Tendsto (fun T : ℝ =>
      (∫ t in (-T)..T, G ((2 : ℂ) + (t : ℂ) * Complex.I)) -
        (∫ t in (-T)..T, G ((σ₂ : ℂ) + (t : ℂ) * Complex.I)))
      atTop (𝓝 ((∫ t : ℝ, G ((2 : ℂ) + (t : ℂ) * Complex.I)) -
        (∫ t : ℝ, G ((σ₂ : ℂ) + (t : ℂ) * Complex.I)))) := by
    refine (intervalIntegral_tendsto_integral (hint_line 2 (by linarith) le_rfl)
      tendsto_neg_atTop_atBot tendsto_id).sub
      (intervalIntegral_tendsto_integral (hint_line σ₂ le_rfl (by linarith))
        tendsto_neg_atTop_atBot tendsto_id)
  have hlim_horiz : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun T : ℝ => ∫ σ in σ₂..2, G ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I))
        atTop (𝓝 0) := by
    intro sgn hsgn
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound_T : ∀ᶠ T : ℝ in atTop,
        ‖∫ σ in σ₂..2, G ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)‖ ≤
          (4 * C * x ^ 3) / Real.sqrt T := by
      filter_upwards [eventually_ge_atTop (4 : ℝ)] with T hT
      have hT0 : 0 < T := by linarith
      have hpiece : ∀ σ ∈ Set.uIoc σ₂ 2,
          ‖G ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)‖ ≤ (2 * C * x ^ 3) / Real.sqrt T := by
        intro σ hσm
        rw [Set.uIoc_of_le (by linarith : σ₂ ≤ 2)] at hσm
        dsimp only [G]
        rw [norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx0, norm_mul]
        have hF_bd := hbound ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)
          (by simp [hσm.1.le]) (by simp [hσm.2])
        have him_eq : |((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I).im| = T := by
          simp [abs_mul, hsgn, abs_of_pos hT0]
        rw [him_eq] at hF_bd
        have hxpow : x ^ (((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I + 1).re) ≤ x ^ 3 := by
          have hre : ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I + 1).re = σ + 1 := by simp
          rw [hre, ← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num; linarith [hσm.2])
        have hT1 : T ≤ ‖(σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I‖ := by
          have := Complex.abs_im_le_norm ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)
          rwa [him_eq] at this
        have hT2 : T ≤ ‖(σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I + 1‖ := by
          have := Complex.abs_im_le_norm ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I + 1)
          have him2 : |((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I + 1).im| = T := by
            simp [abs_mul, hsgn, abs_of_pos hT0]
          rwa [him2] at this
        have hTsq : T ^ 2 ≤ ‖(σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I‖ *
            ‖(σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I + 1‖ := by nlinarith
        have hlog : Real.log (T + 4) ≤ 2 * Real.sqrt T := by
          have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : 0 < T + 4))
          have h2 : Real.log (T + 4) = 2 * Real.log (Real.sqrt (T + 4)) := by
            rw [Real.log_sqrt (by linarith)]; ring
          have h3 : Real.sqrt (T + 4) ≤ Real.sqrt T + 1 := by
            have hsq2 : 2 ≤ Real.sqrt T := by
              rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
              exact Real.sqrt_le_sqrt hT
            nlinarith [Real.sq_sqrt (by linarith : 0 ≤ T + 4), Real.sq_sqrt hT0.le,
              Real.sqrt_nonneg (T + 4), Real.sqrt_nonneg T]
          linarith
        have hsr : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT0
        have hsq : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hT0.le
        have hTge1 : 1 ≤ T := by linarith
        calc ‖negLogDerivZetaSubPole ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)‖ *
              (x ^ ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I + 1).re /
                (‖(σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I‖ *
                  ‖(σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I + 1‖))
            ≤ (C * (2 * Real.sqrt T)) * (x ^ 3 / T ^ 2) := by
              have hF2 : ‖negLogDerivZetaSubPole ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)‖ ≤
                  C * (2 * Real.sqrt T) := by nlinarith
              gcongr
          _ = (2 * C * x ^ 3) / (T * Real.sqrt T) := by
              field_simp [hT0.ne', hsr.ne']
              nlinarith [hsq]
          _ ≤ (2 * C * x ^ 3) / Real.sqrt T := by
              gcongr
              nlinarith
      have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const hpiece
      have hlen : |2 - σ₂| ≤ 2 := by rw [abs_of_nonneg (by linarith)]; linarith
      calc ‖∫ σ in σ₂..2, G ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)‖
          ≤ ((2 * C * x ^ 3) / Real.sqrt T) * |2 - σ₂| := hint_bd
        _ ≤ ((2 * C * x ^ 3) / Real.sqrt T) * 2 := by gcongr
        _ = (4 * C * x ^ 3) / Real.sqrt T := by ring
    have hzero : Tendsto (fun T : ℝ => (4 * C * x ^ 3) / Real.sqrt T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop)
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound_T hzero
  have hlim_rhs : Tendsto (fun T : ℝ =>
      Complex.I * ((∫ σ in σ₂..2, G ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
        (∫ σ in σ₂..2, G ((σ : ℂ) + (T : ℂ) * Complex.I)))) atTop (𝓝 0) := by
    have hneg := hlim_horiz (-1) (by norm_num)
    have hpos := hlim_horiz 1 (by norm_num)
    have hsub : Tendsto (fun T : ℝ =>
        (∫ σ in σ₂..2, G ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
          (∫ σ in σ₂..2, G ((σ : ℂ) + (T : ℂ) * Complex.I))) atTop (𝓝 (0 - 0)) := by
      simpa [neg_one_mul, one_mul] using hneg.sub hpos
    simpa using hsub.const_mul Complex.I
  have heq : (∫ t : ℝ, G ((2 : ℂ) + (t : ℂ) * Complex.I)) -
      (∫ t : ℝ, G ((σ₂ : ℂ) + (t : ℂ) * Complex.I)) = 0 := by
    refine tendsto_nhds_unique hlim_lhs ?_
    exact hlim_rhs.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT; exact (hrect T hT).symm)
  exact sub_eq_zero.mp heq

/-- Evaluation of the split majorant integral `∫ (c1/(1+|t|) 1_{|t|≤M} + c2 log(5|t|)/t² 1_{|t|>M})`. -/
lemma split_majorant_integral {M c1 c2 : ℝ} (hM : 1 ≤ M) :
    let g : ℝ → ℝ := fun t =>
      if |t| ≤ M then c1 * (1 + |t|)⁻¹ else c2 * (Real.log (5 * |t|) / t ^ 2)
    Integrable g volume ∧
      ∫ t : ℝ, g t = 2 * c1 * Real.log (M + 1) + 2 * c2 * ((Real.log (5 * M) + 1) / M) := by
  intro g
  have hM0 : 0 < M := by linarith
  let g1 : ℝ → ℝ := fun t => if |t| ≤ M then c1 * (1 + |t|)⁻¹ else 0
  let g2 : ℝ → ℝ := fun t => if M < |t| then c2 * (Real.log (5 * |t|) / t ^ 2) else 0
  have hg_eq : g = fun t => g1 t + g2 t := by
    ext t; dsimp [g, g1, g2]
    by_cases h1 : |t| ≤ M
    · simp [h1, not_lt.mpr h1]
    · simp [h1, lt_of_not_ge h1]
  have hg1_int : Integrable g1 volume ∧ ∫ t : ℝ, g1 t = 2 * c1 * Real.log (M + 1) := by
    have hIcc : IntegrableOn (fun t : ℝ => c1 * (1 + |t|)⁻¹) (Set.Icc (-M) M) volume :=
      ContinuousOn.integrableOn_Icc (by
        refine continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) ?_)
        intro t _; linarith [abs_nonneg t])
    have hEq : g1 = Set.indicator (Set.Icc (-M) M) (fun t : ℝ => c1 * (1 + |t|)⁻¹) := by
      ext t; simp only [g1, Set.indicator, Set.mem_Icc, abs_le]
    rw [hEq]
    refine ⟨(integrable_indicator_iff measurableSet_Icc).mpr hIcc, ?_⟩
    rw [integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -M ≤ M),
      intervalIntegral.integral_const_mul]
    have hsplit : ∫ t in (-M)..M, (1 + |t|)⁻¹ =
        (∫ t in (-M)..(0 : ℝ), (1 + |t|)⁻¹) + (∫ t in (0 : ℝ)..M, (1 + |t|)⁻¹) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (ContinuousOn.intervalIntegrable (by
          refine ContinuousOn.inv₀ (by fun_prop) (fun t _ => by linarith [abs_nonneg t])))
        (ContinuousOn.intervalIntegrable (by
          refine ContinuousOn.inv₀ (by fun_prop) (fun t _ => by linarith [abs_nonneg t])))).symm
    have hpos_int : ∫ t in (0 : ℝ)..M, (1 + |t|)⁻¹ = Real.log (M + 1) := by
      have hcon : ∫ t in (0 : ℝ)..M, (1 + |t|)⁻¹ = ∫ t in (0 : ℝ)..M, (1 + t)⁻¹ := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le hM0.le] at ht
        rw [abs_of_nonneg ht.1]
      rw [hcon]
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) M, HasDerivAt (fun u : ℝ => Real.log (1 + u)) (1 + t)⁻¹ t := by
        intro t ht
        rw [Set.uIcc_of_le hM0.le] at ht
        have h1 : HasDerivAt (fun u : ℝ => 1 + u) 1 t := (hasDerivAt_id t).const_add 1
        simpa [one_div] using h1.log (by linarith [ht.1])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (ContinuousOn.intervalIntegrable_of_Icc hM0.le (ContinuousOn.inv₀ (by fun_prop)
          (fun t ht => by linarith [ht.1])))]
      simp [add_comm]
    have hneg_int : ∫ t in (-M)..(0 : ℝ), (1 + |t|)⁻¹ = Real.log (M + 1) := by
      have hcomp := intervalIntegral.integral_comp_neg (f := fun t : ℝ => (1 + |t|)⁻¹) (a := -M) (b := 0)
      simp only [neg_zero, neg_neg, abs_neg] at hcomp
      rw [hcomp, hpos_int]
    rw [hsplit, hneg_int, hpos_int]
    ring
  have hg2_int : Integrable g2 volume ∧ ∫ t : ℝ, g2 t = 2 * c2 * ((Real.log (5 * M) + 1) / M) := by
    have htail_pos : IntegrableOn (fun t : ℝ => Real.log (5 * t) / t ^ 2) (Set.Ioi M) volume ∧
        ∫ t in Set.Ioi M, Real.log (5 * t) / t ^ 2 = (Real.log (5 * M) + 1) / M := by
      let A : ℝ → ℝ := fun t => -(Real.log (5 * t) + 1) / t
      have hA_deriv : ∀ t ∈ Set.Ici M, HasDerivAt A (Real.log (5 * t) / t ^ 2) t := by
        intro t ht
        have ht0 : 0 < t := lt_of_lt_of_le hM0 ht
        have h1 : HasDerivAt (fun u : ℝ => Real.log (5 * u)) (5 / (5 * t)) t := by
          have := ((hasDerivAt_id t).const_mul 5).log (by positivity : 5 * t ≠ 0)
          simpa using this
        have h2 : HasDerivAt (fun u : ℝ => -(Real.log (5 * u) + 1)) (-(5 / (5 * t))) t :=
          (h1.add_const 1).neg
        have h3 := h2.div (hasDerivAt_id t) ht0.ne'
        refine h3.congr_deriv ?_
        dsimp only [id]
        field_simp [ht0.ne']
        ring
      have hA_lim : Tendsto A atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hbd : ∀ᶠ t : ℝ in atTop, ‖A t‖ ≤ 8 / Real.sqrt t := by
          filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
          have ht0 : 0 < t := by linarith
          have hsr : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
          have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0.le
          have hlog : Real.log (5 * t) ≤ 6 * Real.sqrt t := by
            have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity : 0 < 5 * t))
            have h2 : Real.log (5 * t) = 2 * Real.log (Real.sqrt (5 * t)) := by
              rw [Real.log_sqrt (by positivity)]; ring
            have h3 : Real.sqrt (5 * t) ≤ 3 * Real.sqrt t := by
              nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 5 * t), hsq,
                Real.sqrt_nonneg (5 * t), hsr]
            linarith
          have h1sr : 1 ≤ Real.sqrt t := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ht
          rw [Real.norm_eq_abs]
          dsimp only [A]
          rw [abs_div, abs_neg, abs_of_pos (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 5 * t)]),
            abs_of_pos ht0, div_le_div_iff₀ ht0 hsr]
          nlinarith
        exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbd
          (tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop)
      have hnonneg : ∀ t ∈ Set.Ioi M, 0 ≤ Real.log (5 * t) / t ^ 2 := by
        intro t ht
        have ht1 : 1 ≤ 5 * t := by linarith [Set.mem_Ioi.mp ht]
        exact div_nonneg (Real.log_nonneg ht1) (sq_nonneg t)
      have hint : IntegrableOn (fun t : ℝ => Real.log (5 * t) / t ^ 2) (Set.Ioi M) volume :=
        integrableOn_Ioi_deriv_of_nonneg
          (hA_deriv M (Set.mem_Ici.mpr le_rfl)).continuousAt.continuousWithinAt
          (fun t ht => hA_deriv t (Set.mem_Ioi.mp ht).le) hnonneg hA_lim
      have heval : ∫ t in Set.Ioi M, Real.log (5 * t) / t ^ 2 = 0 - A M :=
        integral_Ioi_of_hasDerivAt_of_tendsto' hA_deriv hint hA_lim
      refine ⟨hint, ?_⟩
      rw [heval]
      dsimp [A]; ring
    have hpos_int : IntegrableOn (fun t : ℝ => c2 * (Real.log (5 * |t|) / t ^ 2)) (Set.Ioi M) volume ∧
        ∫ t in Set.Ioi M, c2 * (Real.log (5 * |t|) / t ^ 2) = c2 * ((Real.log (5 * M) + 1) / M) := by
      have hcon : Set.EqOn (fun t : ℝ => c2 * (Real.log (5 * |t|) / t ^ 2))
          (fun t : ℝ => c2 * (Real.log (5 * t) / t ^ 2)) (Set.Ioi M) := by
        intro t ht; dsimp only; rw [abs_of_pos (lt_trans hM0 (Set.mem_Ioi.mp ht))]
      refine ⟨IntegrableOn.congr_fun (htail_pos.1.const_mul c2) hcon.symm measurableSet_Ioi, ?_⟩
      rw [setIntegral_congr_fun measurableSet_Ioi hcon, integral_const_mul, htail_pos.2]
    have hneg_int : IntegrableOn (fun t : ℝ => c2 * (Real.log (5 * |t|) / t ^ 2)) (Set.Iio (-M)) volume ∧
        ∫ t in Set.Iio (-M), c2 * (Real.log (5 * |t|) / t ^ 2) = c2 * ((Real.log (5 * M) + 1) / M) := by
      have hind : (fun t : ℝ =>
          Set.indicator (Set.Ioi M) (fun u : ℝ => c2 * (Real.log (5 * |u|) / u ^ 2)) (-t)) =
          Set.indicator (Set.Iio (-M)) (fun u : ℝ => c2 * (Real.log (5 * |u|) / u ^ 2)) := by
        ext t; simp [Set.indicator, lt_neg]
      have h1 := ((integrable_indicator_iff measurableSet_Ioi).mpr hpos_int.1).comp_neg
      rw [hind, integrable_indicator_iff measurableSet_Iio] at h1
      refine ⟨h1, ?_⟩
      have h1_iic : IntegrableOn (fun t : ℝ => c2 * (Real.log (5 * |t|) / t ^ 2)) (Set.Iic (-M)) volume :=
        h1.congr_set_ae Iio_ae_eq_Iic.symm
      have hlim1 : Tendsto (fun R : ℝ => ∫ t in (-R)..(-M), c2 * (Real.log (5 * |t|) / t ^ 2))
          atTop (𝓝 (∫ t in Set.Iic (-M), c2 * (Real.log (5 * |t|) / t ^ 2))) :=
        intervalIntegral_tendsto_integral_Iic (-M) h1_iic tendsto_neg_atTop_atBot
      have hlim2 : Tendsto (fun R : ℝ => ∫ t in M..R, c2 * (Real.log (5 * |t|) / t ^ 2))
          atTop (𝓝 (∫ t in Set.Ioi M, c2 * (Real.log (5 * |t|) / t ^ 2))) :=
        intervalIntegral_tendsto_integral_Ioi M hpos_int.1 tendsto_id
      have heq_int : ∀ R : ℝ,
          ∫ t in (-R)..(-M), c2 * (Real.log (5 * |t|) / t ^ 2) =
            ∫ t in M..R, c2 * (Real.log (5 * |t|) / t ^ 2) := by
        intro R
        have h := intervalIntegral.integral_comp_neg
          (f := fun u : ℝ => c2 * (Real.log (5 * |u|) / u ^ 2)) (a := -R) (b := -M)
        simp only [neg_neg, abs_neg, neg_sq] at h
        exact h
      have hsame := tendsto_nhds_unique hlim1 (hlim2.congr fun R => (heq_int R).symm)
      rw [setIntegral_congr_set Iio_ae_eq_Iic, hsame, hpos_int.2]
    have hset : {t : ℝ | M < |t|} = Set.Iio (-M) ∪ Set.Ioi M := by
      ext t; simp [lt_abs, lt_neg, or_comm]
    have hEq : g2 = Set.indicator (Set.Iio (-M) ∪ Set.Ioi M)
        (fun t : ℝ => c2 * (Real.log (5 * |t|) / t ^ 2)) := by
      ext t; simp only [g2, Set.indicator, ← hset]; rfl
    rw [hEq]
    have hdisj : Disjoint (Set.Iio (-M)) (Set.Ioi M) := by
      rw [Set.disjoint_left]; intro t h1 h2; linarith [Set.mem_Iio.mp h1, Set.mem_Ioi.mp h2]
    refine ⟨(integrable_indicator_iff (measurableSet_Iio.union measurableSet_Ioi)).mpr
      (hneg_int.1.union hpos_int.1), ?_⟩
    rw [integral_indicator (measurableSet_Iio.union measurableSet_Ioi),
      setIntegral_union hdisj measurableSet_Ioi hneg_int.1 hpos_int.1,
      hneg_int.2, hpos_int.2]
    ring
  refine ⟨by rw [hg_eq]; exact hg1_int.1.add hg2_int.1, ?_⟩
  rw [hg_eq, integral_add hg1_int.1 hg2_int.1, hg1_int.2, hg2_int.2]

/-- Integrability of the shifted Perron integrand on `Re s = σ₂`. -/
lemma integrable_shifted_perron {a σ₂ C : ℝ} (ha : 1 / 2 ≤ a) (hσ : a < σ₂) (hσ2 : σ₂ < 1)
    (h : ∀ z : ℂ, z ≠ 1 → a < z.re → riemannZeta z ≠ 0)
    (hC : 0 < C)
    (hbound : ∀ s : ℂ, σ₂ ≤ s.re → s.re ≤ 2 →
      ‖negLogDerivZetaSubPole s‖ ≤ C * Real.log (|s.im| + 4))
    {z : ℝ} (hz : 1 ≤ z) :
    Integrable (fun t : ℝ =>
      negLogDerivZetaSubPole ((σ₂ : ℂ) + (t : ℂ) * Complex.I) *
        ((z : ℂ) ^ ((σ₂ : ℂ) + (t : ℂ) * Complex.I + 1) /
          (((σ₂ : ℂ) + (t : ℂ) * Complex.I) * ((σ₂ : ℂ) + (t : ℂ) * Complex.I + 1)))) volume := by
  have hz0 : 0 < z := by linarith
  have ha0 : 0 < a := by linarith
  have hF_diff := differentiableOn_negLogDerivZetaSubPole ha0 h
  have hdom : Integrable (fun t : ℝ => (32 * C * z ^ 3) * (1 + |t|) ^ (-(3 / 2 : ℝ))) volume :=
    integrable_one_add_abs_rpow_neg_three_halves.const_mul _
  refine hdom.mono' ?_ ?_
  · refine Continuous.aestronglyMeasurable ?_
    refine (hF_diff.continuousOn.comp_continuous (by fun_prop) (fun _ => by simp; linarith)).mul ?_
    refine (Continuous.cpow continuous_const (by fun_prop)
      (fun _ => Complex.ofReal_mem_slitPlane.mpr hz0)).div ?_ ?_
    · fun_prop
    · intro t
      refine mul_ne_zero ?_ ?_
      · intro h0; have := congrArg Complex.re h0; simp at this; linarith
      · intro h0; have := congrArg Complex.re h0; simp at this; linarith
  · filter_upwards with t
    rw [norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hz0, norm_mul]
    have hF_bd := hbound ((σ₂ : ℂ) + (t : ℂ) * Complex.I) (by simp) (by simp; linarith)
    have him : |((σ₂ : ℂ) + (t : ℂ) * Complex.I).im| = |t| := by simp
    rw [him] at hF_bd
    have hzpow : z ^ (((σ₂ : ℂ) + (t : ℂ) * Complex.I + 1).re) ≤ z ^ 3 := by
      have hre : ((σ₂ : ℂ) + (t : ℂ) * Complex.I + 1).re = σ₂ + 1 := by simp
      rw [hre, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hz (by norm_num; linarith)
    have hden1 : (1 / 4 : ℝ) * (1 + t ^ 2) ≤ ‖(σ₂ : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; nlinarith
    have hden2 : (1 / 4 : ℝ) * (1 + t ^ 2) ≤ ‖(σ₂ : ℂ) + (t : ℂ) * Complex.I + 1‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; nlinarith
    have hden : (1 / 4 : ℝ) * (1 + t ^ 2) ≤
        ‖(σ₂ : ℂ) + (t : ℂ) * Complex.I‖ * ‖(σ₂ : ℂ) + (t : ℂ) * Complex.I + 1‖ :=
      le_mul_of_le_sq (by positivity) (norm_nonneg _) (norm_nonneg _) hden1 hden2
    have hlog_le : Real.log (|t| + 4) ≤ 4 * (1 + |t|) ^ (1 / 2 : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith [abs_nonneg t] : 0 < |t| + 4) (1 / 2 : ℝ))
      rw [Real.log_rpow (by linarith [abs_nonneg t])] at h1
      have h2 : (|t| + 4) ≤ 4 * (1 + |t|) := by linarith [abs_nonneg t]
      have h3 : (|t| + 4) ^ (1 / 2 : ℝ) ≤ (4 * (1 + |t|)) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by linarith [abs_nonneg t]) h2 (by norm_num)
      rw [Real.mul_rpow (by norm_num) (by positivity),
        show (4 : ℝ) ^ (1 / 2 : ℝ) = 2 by rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h3
      linarith
    have h1t : (1 + |t|) ^ 2 ≤ 2 * (1 + t ^ 2) := by nlinarith [sq_nonneg (|t| - 1), sq_abs t]
    have hquot : Real.log (|t| + 4) / (1 + t ^ 2) ≤ 8 * (1 + |t|) ^ (-(3 / 2 : ℝ)) := by
      rw [div_le_iff₀ (by positivity)]
      have hpow : (1 + |t|) ^ (1 / 2 : ℝ) = (1 + |t|) ^ (-(3 / 2 : ℝ)) * (1 + |t|) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_add (by positivity)]; congr 1; norm_num
      nlinarith [Real.rpow_nonneg (by positivity : 0 ≤ 1 + |t|) (-(3 / 2 : ℝ))]
    have hlog0 : 0 ≤ Real.log (|t| + 4) := Real.log_nonneg (by linarith [abs_nonneg t])
    calc ‖negLogDerivZetaSubPole ((σ₂ : ℂ) + (t : ℂ) * Complex.I)‖ *
          (z ^ ((σ₂ : ℂ) + (t : ℂ) * Complex.I + 1).re /
            (‖(σ₂ : ℂ) + (t : ℂ) * Complex.I‖ * ‖(σ₂ : ℂ) + (t : ℂ) * Complex.I + 1‖))
        ≤ (C * Real.log (|t| + 4)) * (z ^ 3 / ((1 / 4) * (1 + t ^ 2))) := by gcongr
      _ = (4 * C * z ^ 3) * (Real.log (|t| + 4) / (1 + t ^ 2)) := by
          field_simp [(by positivity : (0 : ℝ) < 1 + t ^ 2).ne']
      _ ≤ (4 * C * z ^ 3) * (8 * (1 + |t|) ^ (-(3 / 2 : ℝ))) := by gcongr
      _ = (32 * C * z ^ 3) * (1 + |t|) ^ (-(3 / 2 : ℝ)) := by ring

/-- Finite-difference bound on `H(y) = ψ₁(y) - (y²/2 - y + 1/2)` along `Re s = σ₂`. -/
lemma diff_psi1_sub_main_bound {a σ₂ C : ℝ} (ha : 1 / 2 ≤ a) (hσ : a < σ₂) (hσ2 : σ₂ < 1)
    (h : ∀ z : ℂ, z ≠ 1 → a < z.re → riemannZeta z ≠ 0)
    (hC : 0 < C)
    (hbound : ∀ s : ℂ, σ₂ ≤ s.re → s.re ≤ 2 →
      ‖negLogDerivZetaSubPole s‖ ≤ C * Real.log (|s.im| + 4))
    {y dh : ℝ} (hy : 1 ≤ y) (hdh0 : 0 < dh) (hdhy : dh ≤ y) :
    |(psi1 (y + dh) - ((y + dh) ^ 2 / 2 - (y + dh) + 1 / 2)) -
        (psi1 y - (y ^ 2 / 2 - y + 1 / 2))| ≤
      (40 * C) * dh * y ^ σ₂ * (Real.log (5 * y / dh + 4)) ^ 2 := by
  have hy0 : 0 < y := by linarith
  have hyh1 : 1 ≤ y + dh := by linarith
  have h1 := psi1_sub_main_eq_integral_shift ha hσ hσ2 h hC hbound hyh1
  have h2 := psi1_sub_main_eq_integral_shift ha hσ hσ2 h hC hbound hy
  let F : ℝ → ℂ := fun t => negLogDerivZetaSubPole ((σ₂ : ℂ) + (t : ℂ) * Complex.I)
  let K : ℝ → ℝ → ℂ := fun z t =>
    (z : ℂ) ^ ((σ₂ : ℂ) + (t : ℂ) * Complex.I + 1) /
      (((σ₂ : ℂ) + (t : ℂ) * Complex.I) * ((σ₂ : ℂ) + (t : ℂ) * Complex.I + 1))
  have hdiff_eq : (((psi1 (y + dh) - ((y + dh) ^ 2 / 2 - (y + dh) + 1 / 2)) -
      (psi1 y - (y ^ 2 / 2 - y + 1 / 2)) : ℝ) : ℂ) =
      (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, F t * (K (y + dh) t - K y t) := by
    rw [Complex.ofReal_sub, h1, h2, ← mul_sub,
      ← integral_sub (integrable_shifted_perron ha hσ hσ2 h hC hbound hyh1)
        (integrable_shifted_perron ha hσ hσ2 h hC hbound hy)]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only [F, K]
    ring
  set M : ℝ := y / dh
  have hM1 : 1 ≤ M := (one_le_div hdh0).mpr hdhy
  have hM0 : 0 < M := by linarith
  have hlogM1 : 1 ≤ Real.log (5 * M + 4) := by
    have h4 : (4 : ℝ) ≤ 5 * M + 4 := by linarith
    have hln4 : (1 : ℝ) ≤ Real.log 4 := by
      have h2 := Real.log_two_gt_d9
      have h4eq : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      linarith
    exact hln4.trans (Real.log_le_log (by norm_num) h4)
  set c1 : ℝ := 8 * C * dh * y ^ σ₂ * Real.log (5 * M + 4)
  set c2 : ℝ := 8 * C * y ^ (σ₂ + 1)
  let g : ℝ → ℝ := fun t =>
    if |t| ≤ M then c1 * (1 + |t|)⁻¹ else c2 * (Real.log (5 * |t|) / t ^ 2)
  have hpt : ∀ t : ℝ, ‖F t * (K (y + dh) t - K y t)‖ ≤ g t := by
    intro t
    have hF_bd : ‖F t‖ ≤ C * Real.log (|t| + 4) := by
      have := hbound ((σ₂ : ℂ) + (t : ℂ) * Complex.I) (by simp) (by simp; linarith)
      simpa [F] using this
    set s : ℂ := (σ₂ : ℂ) + (t : ℂ) * Complex.I
    have hsre : s.re = σ₂ := by simp [s]
    have hs_ne : s ≠ 0 := by intro h0; rw [h0] at hsre; simp at hsre; linarith
    have hs1_ne : s + 1 ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp [s] at this; linarith
    by_cases htM : |t| ≤ M
    · simp only [g, if_pos htM]
      have hftc : ((y + dh : ℝ) : ℂ) ^ (s + 1) - (y : ℂ) ^ (s + 1) =
          (s + 1) * ∫ u in y..(y + dh), (u : ℂ) ^ s := by
        have hderiv : ∀ u ∈ Set.uIcc y (y + dh),
            HasDerivAt (fun u' : ℝ => (u' : ℂ) ^ (s + 1) / (s + 1)) ((u : ℂ) ^ s) u := by
          intro u hu
          rw [Set.uIcc_of_le (by linarith)] at hu
          have hu0 : 0 < u := by linarith [hu.1]
          have hslit : (u : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hu0
          have h0 : HasDerivAt (fun w : ℂ => w ^ (s + 1)) ((s + 1) * (u : ℂ) ^ (s + 1 - 1) * 1) (u : ℂ) :=
            (hasDerivAt_id (u : ℂ)).cpow_const hslit
          have h1 := (h0.comp_ofReal).div_const (s + 1)
          refine h1.congr_deriv ?_
          rw [mul_one, add_sub_cancel_right]
          field_simp [hs1_ne]
        have hint : IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ s) volume y (y + dh) := by
          refine ContinuousOn.intervalIntegrable_of_Icc (by linarith) ?_
          intro u hu
          have hu0 : 0 < u := by linarith [hu.1]
          exact (Complex.continuousAt_ofReal_cpow_const u s (Or.inr hu0.ne')).continuousWithinAt
        have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
        rw [heq, mul_sub, mul_div_cancel₀ _ hs1_ne, mul_div_cancel₀ _ hs1_ne]
      have hK_eq : K (y + dh) t - K y t = (∫ u in y..(y + dh), (u : ℂ) ^ s) / s := by
        dsimp only [K]
        change ((y + dh : ℝ) : ℂ) ^ (s + 1) / (s * (s + 1)) - (y : ℂ) ^ (s + 1) / (s * (s + 1)) = _
        rw [← sub_div, hftc]
        field_simp [hs_ne, hs1_ne]
      have hint_norm : ‖∫ u in y..(y + dh), (u : ℂ) ^ s‖ ≤ dh * (2 * y) ^ σ₂ := by
        have hle : ∀ u ∈ Set.uIoc y (y + dh), ‖(u : ℂ) ^ s‖ ≤ (2 * y) ^ σ₂ := by
          intro u hu
          rw [Set.uIoc_of_le (by linarith)] at hu
          have hu0 : 0 < u := by linarith [hu.1]
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hu0, hsre]
          exact Real.rpow_le_rpow hu0.le (by linarith [hu.2]) (by linarith)
        have hb := intervalIntegral.norm_integral_le_of_norm_le_const hle
        rw [add_sub_cancel_left, abs_of_pos hdh0, mul_comm] at hb
        exact hb
      have h2pow : (2 * y) ^ σ₂ ≤ 2 * y ^ σ₂ := by
        rw [Real.mul_rpow (by norm_num) hy0.le]
        have : (2 : ℝ) ^ σ₂ ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hσ2.le
        rw [Real.rpow_one] at this
        gcongr
      have hs_lower : (1 / 4 : ℝ) * (1 + |t|) ≤ ‖s‖ := by
        have hsq : ((1 / 4 : ℝ) * (1 + |t|)) ^ 2 ≤ ‖s‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp [s]
          nlinarith [sq_nonneg (|t| - 1), sq_abs t]
        nlinarith [norm_nonneg s, abs_nonneg t]
      have hlog_le : Real.log (|t| + 4) ≤ Real.log (5 * M + 4) :=
        Real.log_le_log (by linarith [abs_nonneg t]) (by linarith)
      rw [norm_mul, hK_eq, norm_div]
      calc ‖F t‖ * (‖∫ u in y..(y + dh), (u : ℂ) ^ s‖ / ‖s‖)
          ≤ (C * Real.log (5 * M + 4)) * ((dh * (2 * y ^ σ₂)) / ((1 / 4) * (1 + |t|))) := by
            have h1 : ‖F t‖ ≤ C * Real.log (5 * M + 4) := hF_bd.trans (by gcongr)
            have h2 : ‖∫ u in y..(y + dh), (u : ℂ) ^ s‖ ≤ dh * (2 * y ^ σ₂) :=
              hint_norm.trans (by gcongr)
            gcongr
        _ = c1 * (1 + |t|)⁻¹ := by
            dsimp only [c1]
            field_simp [(by positivity : (0 : ℝ) < 1 + |t|).ne']
            ring
    · simp only [g, if_neg htM]
      push_neg at htM
      have ht_pos : 0 < |t| := by linarith
      have ht_ge1 : 1 ≤ |t| := by linarith
      have hnum : ‖((y + dh : ℝ) : ℂ) ^ (s + 1) - (y : ℂ) ^ (s + 1)‖ ≤ 8 * y ^ (σ₂ + 1) := by
        have h1 : ‖((y + dh : ℝ) : ℂ) ^ (s + 1)‖ = (y + dh) ^ (σ₂ + 1) := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]; simp [s]
        have h2 : ‖(y : ℂ) ^ (s + 1)‖ = y ^ (σ₂ + 1) := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hy0]; simp [s]
        have h3 : (y + dh) ^ (σ₂ + 1) ≤ (2 * y) ^ (σ₂ + 1) :=
          Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
        have h4 : (2 * y) ^ (σ₂ + 1) ≤ 4 * y ^ (σ₂ + 1) := by
          rw [Real.mul_rpow (by norm_num) hy0.le]
          have : (2 : ℝ) ^ (σ₂ + 1) ≤ (2 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          rw [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num] at this
          gcongr
        have htri := norm_sub_le (((y + dh : ℝ) : ℂ) ^ (s + 1)) ((y : ℂ) ^ (s + 1))
        have hypos : 0 ≤ y ^ (σ₂ + 1) := Real.rpow_nonneg hy0.le _
        linarith
      have hden : t ^ 2 ≤ ‖s * (s + 1)‖ := by
        rw [norm_mul]
        have h1 : |t| ≤ ‖s‖ := by simpa [s] using Complex.abs_im_le_norm s
        have h2 : |t| ≤ ‖s + 1‖ := by simpa [s] using Complex.abs_im_le_norm (s + 1)
        nlinarith [sq_abs t]
      have hlog5 : Real.log (|t| + 4) ≤ Real.log (5 * |t|) :=
        Real.log_le_log (by linarith) (by linarith)
      have hK_eq : K (y + dh) t - K y t =
          (((y + dh : ℝ) : ℂ) ^ (s + 1) - (y : ℂ) ^ (s + 1)) / (s * (s + 1)) := by
        dsimp only [K]; rw [← sub_div]
      have ht2 : 0 < t ^ 2 := by
        have hsq : |t| ^ 2 = t ^ 2 := sq_abs t
        nlinarith
      have hlog0 : 0 ≤ Real.log (5 * |t|) := Real.log_nonneg (by linarith)
      have hF5 : ‖F t‖ ≤ C * Real.log (5 * |t|) := hF_bd.trans (mul_le_mul_of_nonneg_left hlog5 hC.le)
      have hdiv_le : ‖((y + dh : ℝ) : ℂ) ^ (s + 1) - (y : ℂ) ^ (s + 1)‖ / ‖s * (s + 1)‖ ≤
          (8 * y ^ (σ₂ + 1)) / t ^ 2 :=
        div_le_div₀ (by positivity) hnum ht2 hden
      rw [norm_mul, hK_eq, norm_div]
      calc ‖F t‖ * (‖((y + dh : ℝ) : ℂ) ^ (s + 1) - (y : ℂ) ^ (s + 1)‖ / ‖s * (s + 1)‖)
          ≤ (C * Real.log (5 * |t|)) * ((8 * y ^ (σ₂ + 1)) / t ^ 2) :=
            mul_le_mul hF5 hdiv_le (div_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg hC.le hlog0)
        _ = c2 * (Real.log (5 * |t|) / t ^ 2) := by dsimp only [c2]; ring
  obtain ⟨hg_int, hg_eval_raw⟩ := split_majorant_integral (c1 := c1) (c2 := c2) hM1
  have hg_eval : ∫ t : ℝ, g t =
      (16 * C * dh * y ^ σ₂ * Real.log (5 * M + 4)) * Real.log (M + 1) +
        (16 * C * y ^ (σ₂ + 1)) * ((Real.log (5 * M) + 1) / M) := by
    rw [hg_eval_raw]; dsimp only [c1, c2]; ring
  have hnorm_lhs : |(psi1 (y + dh) - ((y + dh) ^ 2 / 2 - (y + dh) + 1 / 2)) -
      (psi1 y - (y ^ 2 / 2 - y + 1 / 2))| ≤ (1 / (2 * Real.pi)) * ∫ t : ℝ, g t := by
    have h1 : ‖(((psi1 (y + dh) - ((y + dh) ^ 2 / 2 - (y + dh) + 1 / 2)) -
        (psi1 y - (y ^ 2 / 2 - y + 1 / 2)) : ℝ) : ℂ)‖ =
        |(psi1 (y + dh) - ((y + dh) ^ 2 / 2 - (y + dh) + 1 / 2)) -
          (psi1 y - (y ^ 2 / 2 - y + 1 / 2))| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [← h1, hdiff_eq, norm_mul]
    have hpi : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
      have hpos : (0 : ℝ) < 1 / (2 * Real.pi) := by positivity
      have hcast : ((1 / (2 * Real.pi) : ℝ) : ℂ) = (1 / (2 * Real.pi) : ℂ) := by push_cast; rfl
      rw [← hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    rw [hpi]
    gcongr
    calc ‖∫ t : ℝ, F t * (K (y + dh) t - K y t)‖
        ≤ ∫ t : ℝ, ‖F t * (K (y + dh) t - K y t)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t : ℝ, g t := by
          refine integral_mono ?_ hg_int hpt
          refine hg_int.mono' ?_ (Eventually.of_forall fun t => by
            rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hpt t)
          refine (Continuous.aestronglyMeasurable ?_).norm
          have ha0 : 0 < a := by linarith
          have hF_diff := differentiableOn_negLogDerivZetaSubPole ha0 h
          refine (hF_diff.continuousOn.comp_continuous (by fun_prop) (fun _ => by simp; linarith)).mul ?_
          have hKc : ∀ z : ℝ, 0 < z → Continuous (fun t : ℝ => K z t) := by
            intro z hz
            refine (Continuous.cpow continuous_const (by fun_prop)
              (fun _ => Complex.ofReal_mem_slitPlane.mpr hz)).div ?_ ?_
            · fun_prop
            · intro t
              refine mul_ne_zero ?_ ?_
              · intro h0; have := congrArg Complex.re h0; simp at this; linarith
              · intro h0; have := congrArg Complex.re h0; simp at this; linarith
          exact (hKc (y + dh) (by linarith)).sub (hKc y hy0)
  have hpi_le : 1 / (2 * Real.pi) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [Real.pi_gt_three]
  have hterm1 : (16 * C * dh * y ^ σ₂ * Real.log (5 * M + 4)) * Real.log (M + 1) ≤
      16 * C * dh * y ^ σ₂ * (Real.log (5 * M + 4)) ^ 2 := by
    have hlog : Real.log (M + 1) ≤ Real.log (5 * M + 4) :=
      Real.log_le_log (by linarith) (by linarith)
    have hpos : 0 ≤ 16 * C * dh * y ^ σ₂ * Real.log (5 * M + 4) := by
      have : 0 ≤ y ^ σ₂ := Real.rpow_nonneg hy0.le _
      positivity
    calc (16 * C * dh * y ^ σ₂ * Real.log (5 * M + 4)) * Real.log (M + 1)
        ≤ (16 * C * dh * y ^ σ₂ * Real.log (5 * M + 4)) * Real.log (5 * M + 4) := by gcongr
      _ = 16 * C * dh * y ^ σ₂ * (Real.log (5 * M + 4)) ^ 2 := by ring
  have hterm2 : (16 * C * y ^ (σ₂ + 1)) * ((Real.log (5 * M) + 1) / M) ≤
      32 * C * dh * y ^ σ₂ * (Real.log (5 * M + 4)) ^ 2 := by
    have hpow : y ^ (σ₂ + 1) = y ^ σ₂ * y := by
      rw [Real.rpow_add hy0, Real.rpow_one]
    have hyM : y / M = dh := by dsimp [M]; field_simp [hy0.ne', hdh0.ne']
    have hlog5 : Real.log (5 * M) ≤ Real.log (5 * M + 4) :=
      Real.log_le_log (by positivity) (by linarith)
    have hlog_sq : Real.log (5 * M) + 1 ≤ 2 * (Real.log (5 * M + 4)) ^ 2 := by
      nlinarith
    have hrew : (16 * C * y ^ (σ₂ + 1)) * ((Real.log (5 * M) + 1) / M) =
        16 * C * dh * y ^ σ₂ * (Real.log (5 * M) + 1) := by
      rw [hpow]
      calc (16 * C * (y ^ σ₂ * y)) * ((Real.log (5 * M) + 1) / M)
          = 16 * C * (y / M) * y ^ σ₂ * (Real.log (5 * M) + 1) := by ring
        _ = 16 * C * dh * y ^ σ₂ * (Real.log (5 * M) + 1) := by rw [hyM]
    rw [hrew]
    have hnonneg : 0 ≤ 16 * C * dh * y ^ σ₂ := by
      have : 0 ≤ y ^ σ₂ := Real.rpow_nonneg hy0.le _
      positivity
    calc 16 * C * dh * y ^ σ₂ * (Real.log (5 * M) + 1)
        ≤ 16 * C * dh * y ^ σ₂ * (2 * (Real.log (5 * M + 4)) ^ 2) :=
          mul_le_mul_of_nonneg_left hlog_sq hnonneg
      _ = 32 * C * dh * y ^ σ₂ * (Real.log (5 * M + 4)) ^ 2 := by ring
  have h5M : 5 * M + 4 = 5 * y / dh + 4 := by dsimp [M]; ring
  rw [← h5M]
  have hsum_le : ∫ t : ℝ, g t ≤ 48 * C * dh * y ^ σ₂ * (Real.log (5 * M + 4)) ^ 2 := by
    rw [hg_eval]; linarith
  have hpi6 : (1 / (2 * Real.pi)) * 48 ≤ 40 := by
    have hpi3 := Real.pi_gt_three
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith
  have hpos_rhs : 0 ≤ C * dh * y ^ σ₂ * (Real.log (5 * M + 4)) ^ 2 := by
    have : 0 ≤ y ^ σ₂ := Real.rpow_nonneg hy0.le _
    positivity
  calc |(psi1 (y + dh) - ((y + dh) ^ 2 / 2 - (y + dh) + 1 / 2)) -
        (psi1 y - (y ^ 2 / 2 - y + 1 / 2))|
      ≤ (1 / (2 * Real.pi)) * ∫ t : ℝ, g t := hnorm_lhs
    _ ≤ (1 / (2 * Real.pi)) * (48 * C * dh * y ^ σ₂ * (Real.log (5 * M + 4)) ^ 2) := by gcongr
    _ = ((1 / (2 * Real.pi)) * 48) * (C * dh * y ^ σ₂ * (Real.log (5 * M + 4)) ^ 2) := by ring
    _ ≤ 40 * (C * dh * y ^ σ₂ * (Real.log (5 * M + 4)) ^ 2) := by gcongr
    _ = (40 * C) * dh * y ^ σ₂ * (Real.log (5 * M + 4)) ^ 2 := by ring

/-- The genuine content: a zero-free half-plane `Re z > a` with `1/2 ≤ a < 1` gives
`ψ x - x = O(x^(a+ε))` (Perron formula plus contour shift to `Re s = a + ε`). -/
lemma case_mid (a : ℝ) (ha : 1 / 2 ≤ a) (ha1 : a < 1)
    (h : ∀ z : ℂ, z ≠ 1 → a < z.re → riemannZeta z ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    IsBigO atTop (fun x : ℝ => Chebyshev.psi x - x) (fun x : ℝ => x ^ (a + ε)) := by
  by_cases hsum : 1 ≤ a + ε
  · refine IsBigO.of_bound 8 ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    have hp := psi_le_seven_mul hx
    have hn := Chebyshev.psi_nonneg x
    have hxr : x ≤ x ^ (a + ε) := by
      have := Real.rpow_le_rpow_of_exponent_le hx hsum
      simpa using this
    have hpos : 0 < x ^ (a + ε) := Real.rpow_pos_of_pos hx0 _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos, abs_le]
    constructor <;> nlinarith
  push_neg at hsum
  set σ₂ : ℝ := a + ε / 2
  have hσ_gt : a < σ₂ := by dsimp [σ₂]; linarith
  have hσ_lt1 : σ₂ < 1 := by dsimp [σ₂]; linarith
  have hσ_pos : 0 < σ₂ := by linarith
  obtain ⟨C, hC, hbound⟩ := bound_negLogDerivZetaSubPole ha hσ_gt hσ_lt1 h
  set Klog : ℝ := (4 / ε) * 9 ^ (ε / 4)
  have hKlog : 0 < Klog := by positivity
  set B : ℝ := 2 + 40 * C * Klog ^ 2
  refine IsBigO.of_bound B ?_
  have hsmall : Tendsto (fun x : ℝ => x ^ (σ₂ - 1)) atTop (𝓝 0) := by
    have := tendsto_rpow_neg_atTop (by linarith : 0 < 1 - σ₂)
    simpa [show -(1 - σ₂) = σ₂ - 1 by ring] using this
  have hev_half : ∀ᶠ x : ℝ in atTop, x ^ σ₂ ≤ x / 2 := by
    have h1 := hsmall.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [h1, eventually_ge_atTop (1 : ℝ)] with x hx1 hx2
    have hx0 : 0 < x := by linarith
    have hmul : x ^ σ₂ = x ^ (σ₂ - 1) * x := by
      calc x ^ σ₂ = x ^ (σ₂ - 1 + 1) := by congr 1; ring
        _ = x ^ (σ₂ - 1) * x ^ (1 : ℝ) := Real.rpow_add hx0 _ _
        _ = x ^ (σ₂ - 1) * x := by rw [Real.rpow_one]
    rw [hmul]; nlinarith
  filter_upwards [hev_half, eventually_ge_atTop (4 : ℝ)] with x hx_half hx4
  have hx0 : 0 < x := by linarith
  set dh : ℝ := x ^ σ₂
  have hdh0 : 0 < dh := Real.rpow_pos_of_pos hx0 _
  have hdh_le : dh ≤ x / 2 := hx_half
  have hxmh_ge1 : 1 ≤ x - dh := by linarith
  have hdh_le_xmh : dh ≤ x - dh := by linarith
  have hlog_bd : ∀ y : ℝ, 1 ≤ y → y ≤ x → Real.log (5 * y / dh + 4) ≤ Klog * x ^ (ε / 4) := by
    intro y hy1 hyx
    have h1 : 5 * y / dh + 4 ≤ 9 * x := by
      have hdh1 : 1 ≤ dh := Real.one_le_rpow (by linarith) hσ_pos.le
      have hdiv : y / dh ≤ x := by
        rw [div_le_iff₀ hdh0]; nlinarith
      rw [mul_div_assoc]
      linarith
    have hpos9 : 0 < 9 * x := by positivity
    have hlog1 : Real.log (5 * y / dh + 4) ≤ Real.log (9 * x) :=
      Real.log_le_log (by positivity) h1
    have hlog2 : Real.log (9 * x) ≤ (4 / ε) * (9 * x) ^ (ε / 4) := by
      have hle := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hpos9 (ε / 4))
      rw [Real.log_rpow hpos9] at hle
      have hε4 : 0 < ε / 4 := by positivity
      have hmul : (ε / 4) * Real.log (9 * x) ≤ (9 * x) ^ (ε / 4) := by linarith
      calc Real.log (9 * x) = (4 / ε) * ((ε / 4) * Real.log (9 * x)) := by field_simp [hε.ne']
        _ ≤ (4 / ε) * (9 * x) ^ (ε / 4) := mul_le_mul_of_nonneg_left hmul (by positivity)
    rw [Real.mul_rpow (by norm_num) hx0.le] at hlog2
    dsimp [Klog]
    linarith
  have hlog_sq_bd : ∀ y : ℝ, 1 ≤ y → y ≤ x →
      (Real.log (5 * y / dh + 4)) ^ 2 ≤ Klog ^ 2 * x ^ (ε / 2) := by
    intro y hy1 hyx
    have h1 := hlog_bd y hy1 hyx
    have h5y : 0 ≤ 5 * y / dh := by positivity
    have hlog0 : 0 ≤ Real.log (5 * y / dh + 4) := Real.log_nonneg (by linarith)
    have hsq : (Real.log (5 * y / dh + 4)) ^ 2 ≤ (Klog * x ^ (ε / 4)) ^ 2 := by
      nlinarith
    have hpow : (x ^ (ε / 4)) ^ 2 = x ^ (ε / 2) := by
      rw [sq, ← Real.rpow_add hx0]; congr 1; ring
    calc (Real.log (5 * y / dh + 4)) ^ 2
        ≤ Klog ^ 2 * (x ^ (ε / 4)) ^ 2 := by nlinarith
      _ = Klog ^ 2 * x ^ (ε / 2) := by rw [hpow]
  have hpow_sum : x ^ σ₂ * x ^ (ε / 2) = x ^ (a + ε) := by
    rw [← Real.rpow_add hx0]; congr 1; dsimp [σ₂]; ring
  have hdh_le_rpow : dh ≤ x ^ (a + ε) := by
    dsimp [dh]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp [σ₂]; linarith)
  have hone_le_rpow : (1 : ℝ) ≤ x ^ (a + ε) :=
    Real.one_le_rpow (by linarith) (by linarith)
  -- Upper bound on ψ(x) - x
  have hupper : Chebyshev.psi x - x ≤ B * x ^ (a + ε) := by
    have h1 := psi_le_psi1_diff_div hx0.le hdh0
    have h2 := diff_psi1_sub_main_bound ha hσ_gt hσ_lt1 h hC hbound (by linarith : (1 : ℝ) ≤ x) hdh0 (by linarith)
    have hmain_diff : ((x + dh) ^ 2 / 2 - (x + dh) + 1 / 2) - (x ^ 2 / 2 - x + 1 / 2) =
        dh * (x + dh / 2 - 1) := by ring
    have hpsi1_diff : (psi1 (x + dh) - psi1 x) / dh =
        (x + dh / 2 - 1) +
          ((psi1 (x + dh) - ((x + dh) ^ 2 / 2 - (x + dh) + 1 / 2)) -
            (psi1 x - (x ^ 2 / 2 - x + 1 / 2))) / dh := by
      field_simp [hdh0.ne']
      linarith [hmain_diff]
    have herr : ((psi1 (x + dh) - ((x + dh) ^ 2 / 2 - (x + dh) + 1 / 2)) -
        (psi1 x - (x ^ 2 / 2 - x + 1 / 2))) / dh ≤
        40 * C * Klog ^ 2 * x ^ (a + ε) := by
      have hab := (abs_le.mp h2).2
      rw [div_le_iff₀ hdh0]
      have hsq := hlog_sq_bd x (by linarith) le_rfl
      calc (psi1 (x + dh) - ((x + dh) ^ 2 / 2 - (x + dh) + 1 / 2)) -
            (psi1 x - (x ^ 2 / 2 - x + 1 / 2))
          ≤ (40 * C) * dh * x ^ σ₂ * (Real.log (5 * x / dh + 4)) ^ 2 := hab
        _ ≤ (40 * C) * dh * x ^ σ₂ * (Klog ^ 2 * x ^ (ε / 2)) := by
            have : 0 ≤ (40 * C) * dh * x ^ σ₂ := by positivity
            gcongr
        _ = 40 * C * Klog ^ 2 * (x ^ σ₂ * x ^ (ε / 2)) * dh := by ring
        _ = 40 * C * Klog ^ 2 * x ^ (a + ε) * dh := by rw [hpow_sum]
    dsimp [B]
    linarith
  -- Lower bound on ψ(x) - x
  have hlower : -(B * x ^ (a + ε)) ≤ Chebyshev.psi x - x := by
    have h1 := psi1_diff_div_le_psi (x := x) (h := dh) (by linarith) hdh0
    have h2 := diff_psi1_sub_main_bound ha hσ_gt hσ_lt1 h hC hbound hxmh_ge1 hdh0 hdh_le_xmh
    have hadd : x - dh + dh = x := by ring
    rw [hadd] at h2
    have hmain_diff : (x ^ 2 / 2 - x + 1 / 2) - ((x - dh) ^ 2 / 2 - (x - dh) + 1 / 2) =
        dh * (x - dh / 2 - 1) := by ring
    have hpsi1_diff : (psi1 x - psi1 (x - dh)) / dh =
        (x - dh / 2 - 1) +
          ((psi1 x - (x ^ 2 / 2 - x + 1 / 2)) -
            (psi1 (x - dh) - ((x - dh) ^ 2 / 2 - (x - dh) + 1 / 2))) / dh := by
      field_simp [hdh0.ne']
      linarith [hmain_diff]
    have herr : -(40 * C * Klog ^ 2 * x ^ (a + ε)) ≤
        ((psi1 x - (x ^ 2 / 2 - x + 1 / 2)) -
          (psi1 (x - dh) - ((x - dh) ^ 2 / 2 - (x - dh) + 1 / 2))) / dh := by
      have hab := (abs_le.mp h2).1
      rw [le_div_iff₀ hdh0]
      have hsq := hlog_sq_bd (x - dh) hxmh_ge1 (by linarith)
      have hy_le : (x - dh) ^ σ₂ ≤ x ^ σ₂ :=
        Real.rpow_le_rpow (by linarith) (by linarith) hσ_pos.le
      have hbd : (40 * C) * dh * (x - dh) ^ σ₂ * (Real.log (5 * (x - dh) / dh + 4)) ^ 2 ≤
          40 * C * Klog ^ 2 * x ^ (a + ε) * dh := by
        calc (40 * C) * dh * (x - dh) ^ σ₂ * (Real.log (5 * (x - dh) / dh + 4)) ^ 2
            ≤ (40 * C) * dh * x ^ σ₂ * (Klog ^ 2 * x ^ (ε / 2)) := by
              have hlog0 : 0 ≤ (Real.log (5 * (x - dh) / dh + 4)) ^ 2 := sq_nonneg _
              have h1' : (40 * C) * dh * (x - dh) ^ σ₂ ≤ (40 * C) * dh * x ^ σ₂ := by gcongr
              have h2' : 0 ≤ (40 * C) * dh * x ^ σ₂ := by positivity
              exact mul_le_mul h1' hsq hlog0 h2'
          _ = 40 * C * Klog ^ 2 * (x ^ σ₂ * x ^ (ε / 2)) * dh := by ring
          _ = 40 * C * Klog ^ 2 * x ^ (a + ε) * dh := by rw [hpow_sum]
      linarith
    dsimp [B]
    linarith
  have hpos : 0 < x ^ (a + ε) := Real.rpow_pos_of_pos hx0 _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos, abs_le]
  exact ⟨hlower, hupper⟩

end OMA.Sol401407

theorem OMA.solution : type_of% @OMA.S_mo_401407.main := by
  intro a h ε hε
  by_cases h1 : 1 ≤ a
  · exact OMA.Sol401407.case_one_le a h1 ε hε
  by_cases h2 : 1 / 2 ≤ a
  · exact OMA.Sol401407.case_mid a h2 (lt_of_not_ge h1) h ε hε
  exfalso
  obtain ⟨z, hz1, hzre, hz0⟩ := OMA.Sol401407.exists_zero_re_ge_half
  exact h z hz1 (by linarith [lt_of_not_ge h2]) hz0
