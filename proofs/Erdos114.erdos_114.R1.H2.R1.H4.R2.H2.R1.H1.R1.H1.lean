import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H1_R1
import Mathlib

/-! Proof of OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H1_R1.H1: the reversed holomorphic
Moebius flow through a quartic. Port to Lean 4.33.1 of the global holomorphic ODE and Moebius
flow modules of the EHP formalization (Deformation/GlobalPolynomialFlow, FlowRestart,
CriticalPropagation and their dependencies). Construction: flow forward from G to H,
set p0 = H(-tau i) (real critical values), flow forward from p0 to F, and restart gives
F(tau i) = G. -/

noncomputable section

-- ==== EHP.Deformation.Picard



section

open Metric Filter
open scoped Topology

namespace EHP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Entire Picard iterates are obtained by integrating at each step.
Convergence is a separate assertion below. -/
theorem exists_entire_picard_iterates (V : E → E) (hV : Differentiable ℂ V) (a : E) :
    ∃ F : ℕ → ℂ → E,
      (∀ z, F 0 z = a) ∧
      (∀ k, F k 0 = a) ∧
      (∀ k, Differentiable ℂ (F k)) ∧
      (∀ k z, HasDerivAt (F (k + 1)) (V (F k z)) z) := by
  let A := {f : ℂ → E // Differentiable ℂ f}
  have hex (f : A) : ∃ g : ℂ → E, g 0 = a ∧ ∀ z, HasDerivAt g (V (f.val z)) z := by
    obtain ⟨g, hg0, hg⟩ := (hV.comp f.property).isExactOn_univ.with_val_at 0 a
    exact ⟨g, hg0, fun z => hg z (Set.mem_univ z)⟩
  choose g hg0 hg using hex
  let next (f : A) : A := ⟨g f, fun z => (hg f z).differentiableAt⟩
  let initial : A := ⟨fun _ => a, differentiable_const a⟩
  let F (k : ℕ) : A := next^[k] initial
  have hnext (k : ℕ) : F (k + 1) = next (F k) := Function.iterate_succ_apply' next k initial
  refine ⟨fun k => (F k).val, (fun z => rfl), ?_, (fun k => (F k).property), ?_⟩
  · intro k
    cases k with
    | zero => rfl
    | succ k =>
      change (F (k + 1)).val 0 = a
      rw [hnext]
      exact hg0 (F k)
  · intro k z
    change HasDerivAt (F (k + 1)).val (V ((F k).val z)) z
    rw [hnext]
    exact hg (F k) z

theorem picard_iterates_range (V : E → E) (a : E) (F : ℕ → ℂ → E)
    (hinit : ∀ z, F 0 z = a) (hzero : ∀ k, F k 0 = a)
    (hderiv : ∀ k z, HasDerivAt (F (k + 1)) (V (F k z)) z)
    (r R M : ℝ) (hr : 0 ≤ r) (hR : 0 ≤ R) (hM : 0 ≤ M) (hsize : M * r ≤ R)
    (hbound : ∀ x, ‖x - a‖ ≤ R → ‖V x‖ ≤ M) :
    ∀ k z, ‖z‖ ≤ r → ‖F k z - a‖ ≤ R := by
  intro k
  induction k with
  | zero => simp [hinit, hR]
  | succ k ih =>
    intro z hz
    have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w (_ : w ∈ closedBall (0 : ℂ) r) => (hderiv k w).hasDerivWithinAt)
      (fun w hw => hbound (F k w) (ih w (by simpa using hw)))
      (convex_closedBall (0 : ℂ) r) (mem_closedBall_self hr)
      (show z ∈ closedBall (0 : ℂ) r by simpa using hz)
    rw [hzero, sub_zero] at H
    exact H.trans ((mul_le_mul_of_nonneg_left hz hM).trans hsize)

theorem picard_iterates_difference (V : E → E) (a : E) (F : ℕ → ℂ → E)
    (hinit : ∀ z, F 0 z = a) (hzero : ∀ k, F k 0 = a)
    (hderiv : ∀ k z, HasDerivAt (F (k + 1)) (V (F k z)) z)
    (r R M L : ℝ) (hr : 0 ≤ r) (hR : 0 ≤ R) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hsize : M * r ≤ R)
    (hbound : ∀ x, ‖x - a‖ ≤ R → ‖V x‖ ≤ M)
    (hlip : ∀ x y, ‖x - a‖ ≤ R → ‖y - a‖ ≤ R → ‖V x - V y‖ ≤ L * ‖x - y‖) :
    ∀ k z, ‖z‖ ≤ r → ‖F (k + 1) z - F k z‖ ≤ (M * r) * (L * r) ^ k := by
  have hrange := picard_iterates_range V a F hinit hzero hderiv r R M hr hR hM hsize hbound
  intro k
  induction k with
  | zero =>
    intro z hz
    have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w (_ : w ∈ closedBall (0 : ℂ) r) => (hderiv 0 w).hasDerivWithinAt)
      (fun w hw => hbound (F 0 w) (hrange 0 w (by simpa using hw)))
      (convex_closedBall (0 : ℂ) r) (mem_closedBall_self hr)
      (show z ∈ closedBall (0 : ℂ) r by simpa using hz)
    simp only [hzero, sub_zero] at H
    simpa only [hinit, pow_zero, mul_one] using
      H.trans (mul_le_mul_of_nonneg_left hz hM)
  | succ k ih =>
    intro z hz
    have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w (_ : w ∈ closedBall (0 : ℂ) r) =>
        ((hderiv (k + 1) w).sub (hderiv k w)).hasDerivWithinAt)
      (fun w hw => (hlip (F (k + 1) w) (F k w)
        (hrange (k + 1) w (by simpa using hw)) (hrange k w (by simpa using hw))).trans
        (mul_le_mul_of_nonneg_left (ih w (by simpa using hw)) hL))
      (convex_closedBall (0 : ℂ) r) (mem_closedBall_self hr)
      (show z ∈ closedBall (0 : ℂ) r by simpa using hz)
    simp only [Pi.sub_apply, hzero, sub_self, sub_zero] at H
    calc
      _ ≤ (L * ((M * r) * (L * r) ^ k)) * ‖z‖ := H
      _ ≤ (L * ((M * r) * (L * r) ^ k)) * r :=
        mul_le_mul_of_nonneg_left hz (by positivity)
      _ = (M * r) * (L * r) ^ (k + 1) := by ring

end EHP
end

-- ==== EHP.Deformation.HolomorphicODE



section

open Metric Filter
open scoped Topology

namespace EHP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem uniform_limit_of_geometric_differences (F : ℕ → ℂ → E) (a : E)
    (hinit : ∀ z, F 0 z = a) (s : Set ℂ) (C q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hbound : ∀ k z, z ∈ s → ‖F (k + 1) z - F k z‖ ≤ C * q ^ k) :
    ∃ f : ℂ → E, TendstoUniformlyOn F f atTop s := by
  have hsum : Summable (fun k : ℕ => C * q ^ k) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left C
  have HU := tendstoUniformlyOn_tsum_nat hsum hbound
  have HC : TendstoUniformlyOn (fun _ : ℕ => fun _ : ℂ => a) (fun _ => a) atTop s :=
    tendsto_const_nhds.tendstoUniformlyOn_const s
  have H := HC.add HU
  refine ⟨fun z => a + ∑' k, (F (k + 1) z - F k z), ?_⟩
  convert H using 1
  all_goals first
    | rfl
    | (funext k z
       simp only [Pi.add_apply]
       rw [Finset.sum_range_sub (fun i => F i z), hinit]
       abel)

/-- Complex local existence is obtained from entire Picard iterates and
locally uniform convergence of both the functions and their derivatives. -/
theorem exists_holomorphic_ode_of_bounds (V : E → E) (hV : Differentiable ℂ V) (a : E)
    (r R M L : ℝ) (hr : 0 < r) (hR : 0 ≤ R) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hsize : M * r ≤ R) (hcontract : L * r < 1)
    (hbound : ∀ x, ‖x - a‖ ≤ R → ‖V x‖ ≤ M)
    (hlip : ∀ x y, ‖x - a‖ ≤ R → ‖y - a‖ ≤ R → ‖V x - V y‖ ≤ L * ‖x - y‖) :
    ∃ f : ℂ → E, f 0 = a ∧
      (∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z) ∧
      (∀ z ∈ closedBall (0 : ℂ) r, ‖f z - a‖ ≤ R) := by
  obtain ⟨F, hinit, hzero, hhol, hderiv⟩ := exists_entire_picard_iterates V hV a
  have hdiff := picard_iterates_difference V a F hinit hzero hderiv r R M L
    hr.le hR hM hL hsize hbound hlip
  obtain ⟨f, HU⟩ := uniform_limit_of_geometric_differences F a hinit (closedBall (0 : ℂ) r)
    (M * r) (L * r) (mul_nonneg hL hr.le) hcontract
    (fun k z hz => hdiff k z (by simpa using hz))
  have HL := (HU.mono ball_subset_closedBall).tendstoLocallyUniformlyOn
  have hhol' : ∀ᶠ k in atTop, DifferentiableOn ℂ (F k) (ball (0 : ℂ) r) :=
    Eventually.of_forall (fun k => (hhol k).differentiableOn)
  have hfhol := HL.differentiableOn hhol' isOpen_ball
  refine ⟨f, ?_, ?_, ?_⟩
  · have H := HU.tendsto_at (mem_closedBall_self hr.le)
    exact tendsto_nhds_unique H (by simpa only [hzero] using
      (tendsto_const_nhds (x := a) : Tendsto (fun _ : ℕ => a) atTop (𝓝 a)))
  · intro z hz
    have HD := (HL.deriv hhol' isOpen_ball).tendsto_at hz
    have HD' := HD.comp (tendsto_add_atTop_nat 1)
    have HV := (hV.continuous.continuousAt.tendsto.comp (HL.tendsto_at hz))
    have he : (fun k : ℕ => deriv (F (k + 1)) z) = fun k => V (F k z) :=
      funext (fun k => (hderiv k z).deriv)
    change Tendsto (fun k : ℕ => deriv (F (k + 1)) z) atTop (𝓝 (deriv f z)) at HD'
    rw [he] at HD'
    have hvalue : deriv f z = V (f z) := tendsto_nhds_unique HD' HV
    rw [← hvalue]
    exact (hfhol.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  · intro z hz
    have H := (HU.tendsto_at hz).sub_const a |>.norm
    apply le_of_tendsto H
    exact Eventually.of_forall (fun k =>
      picard_iterates_range V a F hinit hzero hderiv r R M hr.le hR hM hsize hbound
        k z (by simpa using hz))

theorem exists_holomorphic_ode (V : E → E) (hV : AnalyticOnNhd ℂ V Set.univ) (a : E) :
    ∃ r > (0 : ℝ), ∃ f : ℂ → E, f 0 = a ∧
      ∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z := by
  obtain ⟨L, s, hs, hLs⟩ := (hV a (Set.mem_univ a)).hasStrictFDerivAt.exists_lipschitzOnWith
  obtain ⟨R₀, hR₀, hRs⟩ := Metric.mem_nhds_iff.mp hs
  let R := R₀ / 2
  have hR : 0 < R := by dsimp [R]; positivity
  have hsubset : closedBall a R ⊆ s := by
    apply Set.Subset.trans _ hRs
    exact closedBall_subset_ball (by dsimp [R]; linarith)
  have hlip : ∀ x y, ‖x - a‖ ≤ R → ‖y - a‖ ≤ R →
      ‖V x - V y‖ ≤ (L : ℝ) * ‖x - y‖ := by
    intro x y hx hy
    simpa only [dist_eq_norm] using hLs.dist_le_mul x
      (hsubset (by simpa [mem_closedBall, dist_eq_norm] using hx)) y
      (hsubset (by simpa [mem_closedBall, dist_eq_norm] using hy))
  let M : ℝ := L * R + ‖V a‖
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hbound : ∀ x, ‖x - a‖ ≤ R → ‖V x‖ ≤ M := by
    intro x hx
    calc
      ‖V x‖ ≤ ‖V x - V a‖ + ‖V a‖ := norm_le_norm_sub_add _ _
      _ ≤ (L : ℝ) * ‖x - a‖ + ‖V a‖ :=
        add_le_add (hlip x a hx (by simpa using hR.le)) le_rfl
      _ ≤ M := add_le_add (mul_le_mul_of_nonneg_left hx L.coe_nonneg) le_rfl
  let r : ℝ := min (R / (M + 1)) (1 / (2 * ((L : ℝ) + 1)))
  have hr : 0 < r := by dsimp [r]; positivity
  have hsize : M * r ≤ R := by
    have H := (le_div_iff₀ (by positivity : 0 < M + 1)).mp (min_le_left
      (R / (M + 1)) (1 / (2 * ((L : ℝ) + 1))))
    change r * (M + 1) ≤ R at H
    nlinarith
  have hcontract : (L : ℝ) * r < 1 := by
    have H := (le_div_iff₀ (by positivity : 0 < 2 * ((L : ℝ) + 1))).mp (min_le_right
      (R / (M + 1)) (1 / (2 * ((L : ℝ) + 1))))
    change r * (2 * ((L : ℝ) + 1)) ≤ 1 at H
    nlinarith
  have hd : Differentiable ℂ V := differentiableOn_univ.mp hV.differentiableOn
  obtain ⟨f, hf0, hf, _⟩ := exists_holomorphic_ode_of_bounds V hd a r R M L hr hR.le hM
    L.coe_nonneg hsize hcontract hbound hlip
  exact ⟨r, hr, f, hf0, hf⟩

end EHP
end

-- ==== EHP.Deformation.ODEUniqueness



section

open Metric Filter
open scoped Topology

namespace EHP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem holomorphic_ode_unique_on_closedBall (V : ℂ → E → E) (f g : ℂ → E)
    (r L : ℝ) (hr : 0 ≤ r) (hL : 0 ≤ L) (hsmall : L * r < 1)
    (hf : ∀ z ∈ closedBall (0 : ℂ) r, HasDerivAt f (V z (f z)) z)
    (hg : ∀ z ∈ closedBall (0 : ℂ) r, HasDerivAt g (V z (g z)) z)
    (hfg : f 0 = g 0)
    (hbound : ∀ z ∈ closedBall (0 : ℂ) r, ‖V z (f z) - V z (g z)‖ ≤ L * ‖f z - g z‖) :
    Set.EqOn f g (closedBall (0 : ℂ) r) := by
  have hcontf : ContinuousOn f (closedBall (0 : ℂ) r) :=
    fun z hz => (hf z hz).continuousAt.continuousWithinAt
  have hcontg : ContinuousOn g (closedBall (0 : ℂ) r) :=
    fun z hz => (hg z hz).continuousAt.continuousWithinAt
  have hcont : ContinuousOn (fun z => ‖f z - g z‖) (closedBall (0 : ℂ) r) :=
    (hcontf.sub hcontg).norm
  obtain ⟨c, hc, hmax⟩ := (isCompact_closedBall (0 : ℂ) r).exists_isMaxOn
    ⟨0, mem_closedBall_self hr⟩ hcont
  have hnormc : ‖c‖ ≤ r := by simpa using hc
  have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => ((hf z hz).sub (hg z hz)).hasDerivWithinAt)
    (fun z hz => (hbound z hz).trans (mul_le_mul_of_nonneg_left (hmax hz) hL))
    (convex_closedBall (0 : ℂ) r) (mem_closedBall_self hr) hc
  simp only [Pi.sub_apply, hfg, sub_self, sub_zero] at H
  have H' : ‖f c - g c‖ ≤ (L * r) * ‖f c - g c‖ := by
    calc
      _ ≤ (L * ‖f c - g c‖) * ‖c‖ := H
      _ ≤ (L * ‖f c - g c‖) * r := mul_le_mul_of_nonneg_left hnormc (by positivity)
      _ = _ := by ring
  have hz : ‖f c - g c‖ = 0 := by nlinarith [norm_nonneg (f c - g c)]
  intro z hzr
  have Hlast := hmax hzr
  change ‖f z - g z‖ ≤ ‖f c - g c‖ at Hlast
  rw [hz] at Hlast
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm Hlast (norm_nonneg _)))

theorem holomorphic_ode_eventually_unique (V : E → E) (a : E)
    (hV : AnalyticAt ℂ V a) (f g : ℂ → E)
    (hf : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt f (V (f z)) z)
    (hg : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt g (V (g z)) z)
    (hf0 : f 0 = a) (hg0 : g 0 = a) : f =ᶠ[𝓝 (0 : ℂ)] g := by
  obtain ⟨L, U, hU, hLip⟩ := hV.hasStrictFDerivAt.exists_lipschitzOnWith
  have hfr : ∀ᶠ z in 𝓝 (0 : ℂ), f z ∈ U :=
    hf.self_of_nhds.continuousAt.tendsto.eventually (by
      change U ∈ 𝓝 (f 0)
      rw [hf0]
      exact hU)
  have hgr : ∀ᶠ z in 𝓝 (0 : ℂ), g z ∈ U :=
    hg.self_of_nhds.continuousAt.tendsto.eventually (by
      change U ∈ 𝓝 (g 0)
      rw [hg0]
      exact hU)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp ((hf.and hg).and (hfr.and hgr))
  let r : ℝ := min (ε / 2) (1 / (2 * ((L : ℝ) + 1)))
  have hr : 0 < r := by dsimp [r]; positivity
  have hre : r < ε := (min_le_left _ _).trans_lt (by linarith)
  have hsmall : (L : ℝ) * r < 1 := by
    have H := (le_div_iff₀ (by positivity : 0 < 2 * ((L : ℝ) + 1))).mp
      (min_le_right (ε / 2) (1 / (2 * ((L : ℝ) + 1))))
    change r * (2 * ((L : ℝ) + 1)) ≤ 1 at H
    nlinarith
  have hb (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) r) :=
    hball z (closedBall_subset_ball hre hz)
  have H := holomorphic_ode_unique_on_closedBall (fun _ => V) f g r L hr.le
    L.coe_nonneg hsmall (fun z hz => (hb z hz).1.1) (fun z hz => (hb z hz).1.2)
    (hf0.trans hg0.symm) (fun z hz => by
      simpa only [dist_eq_norm] using hLip.dist_le_mul (f z) (hb z hz).2.1
        (g z) (hb z hz).2.2)
  exact Filter.mem_of_superset (closedBall_mem_nhds (0 : ℂ) hr) H

theorem holomorphic_ode_unique (V : E → E) (a : E) (hV : AnalyticAt ℂ V a)
    (f g : ℂ → E) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hf : ∀ z ∈ U, HasDerivAt f (V (f z)) z)
    (hg : ∀ z ∈ U, HasDerivAt g (V (g z)) z)
    (hf0 : f 0 = a) (hg0 : g 0 = a) : Set.EqOn f g U := by
  have hfhol : AnalyticOnNhd ℂ f U :=
    (show DifferentiableOn ℂ f U from
      fun z hz => (hf z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  have hghol : AnalyticOnNhd ℂ g U :=
    (show DifferentiableOn ℂ g U from
      fun z hz => (hg z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  apply hfhol.eqOn_of_preconnected_of_eventuallyEq hghol hUc h0
  exact holomorphic_ode_eventually_unique V a hV f g
    (Filter.mem_of_superset (hU.mem_nhds h0) hf)
    (Filter.mem_of_superset (hU.mem_nhds h0) hg) hf0 hg0

end EHP
end

-- ==== EHP.Deformation.UniformExistence



section

open Metric

namespace EHP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [CompleteSpace E] [ProperSpace E]

/-- On a bounded set of initial states an entire vector field has a
uniform positive complex existence radius. -/
theorem exists_uniform_holomorphic_ode_radius_with_bounds (V : E → E)
    (hV : AnalyticOnNhd ℂ V Set.univ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ r > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∀ a : E, ‖a‖ ≤ B → ∃ f : ℂ → E, f 0 = a ∧
      (∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z) ∧
      (∀ z ∈ closedBall (0 : ℂ) r, ‖f z - a‖ ≤ 1) ∧
      (∀ z ∈ ball (0 : ℂ) r, ‖f z - a‖ ≤ M * ‖z‖) := by
  have hK := isCompact_closedBall (0 : E) (B + 1)
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn
    (hV.continuousOn.mono (Set.subset_univ _))
  obtain ⟨L₀, hL₀⟩ := hK.exists_bound_of_continuousOn
    (hV.fderiv.continuousOn.mono (Set.subset_univ _))
  let M : ℝ := max M₀ 0
  let L : ℝ := max L₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hL : 0 ≤ L := le_max_right _ _
  let r : ℝ := min (1 / (M + 1)) (1 / (2 * (L + 1)))
  have hr : 0 < r := by dsimp [r]; positivity
  have hsize : M * r ≤ 1 := by
    have H := (le_div_iff₀ (by positivity : 0 < M + 1)).mp
      (min_le_left (1 / (M + 1)) (1 / (2 * (L + 1))))
    change r * (M + 1) ≤ 1 at H
    nlinarith
  have hcontract : L * r < 1 := by
    have H := (le_div_iff₀ (by positivity : 0 < 2 * (L + 1))).mp
      (min_le_right (1 / (M + 1)) (1 / (2 * (L + 1))))
    change r * (2 * (L + 1)) ≤ 1 at H
    nlinarith
  refine ⟨r, hr, M, hM, fun a ha => ?_⟩
  have hsub (x : E) (hx : ‖x - a‖ ≤ 1) : x ∈ closedBall (0 : E) (B + 1) := by
    simp only [mem_closedBall, dist_zero_right]
    calc
      ‖x‖ ≤ ‖x - a‖ + ‖a‖ := norm_le_norm_sub_add _ _
      _ ≤ 1 + B := add_le_add hx ha
      _ = B + 1 := by ring
  have hbound (x : E) (hx : ‖x - a‖ ≤ 1) : ‖V x‖ ≤ M :=
    (hM₀ x (hsub x hx)).trans (le_max_left _ _)
  have hlip (x y : E) (hx : ‖x - a‖ ≤ 1) (hy : ‖y - a‖ ≤ 1) :
      ‖V x - V y‖ ≤ L * ‖x - y‖ := by
    exact (convex_closedBall (0 : E) (B + 1)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (hV z (Set.mem_univ _)).differentiableAt)
      (fun z hz => (hL₀ z hz).trans (le_max_left _ _)) (hsub y hy) (hsub x hx)
  obtain ⟨f, hf0, hf, hfb⟩ := exists_holomorphic_ode_of_bounds V
    (differentiableOn_univ.mp hV.differentiableOn) a r 1 M L hr zero_le_one hM hL
    hsize hcontract hbound hlip
  refine ⟨f, hf0, hf, hfb, ?_⟩
  intro z hz
  have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hf t ht).hasDerivWithinAt)
    (fun t ht => hbound (f t) (hfb t (ball_subset_closedBall ht)))
    (convex_ball (0 : ℂ) r) (mem_ball_self hr) hz
  simpa only [hf0, sub_zero] using H

theorem exists_uniform_holomorphic_ode_radius (V : E → E)
    (hV : AnalyticOnNhd ℂ V Set.univ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ r > (0 : ℝ), ∀ a : E, ‖a‖ ≤ B → ∃ f : ℂ → E, f 0 = a ∧
      ∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z := by
  obtain ⟨r, hr, _, _, H⟩ := exists_uniform_holomorphic_ode_radius_with_bounds V hV B hB
  refine ⟨r, hr, fun a ha => ?_⟩
  obtain ⟨f, h0, hf, _, _⟩ := H a ha
  exact ⟨f, h0, hf⟩

end EHP
end

-- ==== EHP.Deformation.Continuation



section

open Metric Filter Set
open scoped Topology

namespace EHP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem holomorphic_ode_unique_at (V : E → E) (hV : AnalyticOnNhd ℂ V univ)
    (f g : ℂ → E) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U)
    (c : ℂ) (hc : c ∈ U)
    (hf : ∀ z ∈ U, HasDerivAt f (V (f z)) z)
    (hg : ∀ z ∈ U, HasDerivAt g (V (g z)) z)
    (hfg : f c = g c) : EqOn f g U := by
  have hfhol : AnalyticOnNhd ℂ f U :=
    (show DifferentiableOn ℂ f U from
      fun z hz => (hf z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  have hghol : AnalyticOnNhd ℂ g U :=
    (show DifferentiableOn ℂ g U from
      fun z hz => (hg z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  have hnear : ∀ᶠ z in 𝓝 (0 : ℂ), c + z ∈ U := by
    have ht : Tendsto (fun z : ℂ => c + z) (𝓝 0) (𝓝 c) := by
      have H : Continuous (fun z : ℂ => c + z) := by fun_prop
      simpa only [add_zero] using H.tendsto 0
    exact ht.eventually (hU.mem_nhds hc)
  have hf' : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt (fun t => f (c + t)) (V (f (c + z))) z := by
    filter_upwards [hnear] with z hz
    simpa only [one_smul, Function.comp_apply] using!
      (hf (c + z) hz).scomp z ((hasDerivAt_id z).const_add c)
  have hg' : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt (fun t => g (c + t)) (V (g (c + z))) z := by
    filter_upwards [hnear] with z hz
    simpa only [one_smul, Function.comp_apply] using!
      (hg (c + z) hz).scomp z ((hasDerivAt_id z).const_add c)
  have H := holomorphic_ode_eventually_unique V (f c) (hV (f c) (mem_univ _))
    (fun t => f (c + t)) (fun t => g (c + t)) hf' hg'
    (by simp) (by simpa using hfg.symm)
  have ht : Tendsto (fun z : ℂ => z - c) (𝓝 c) (𝓝 0) := by
    have H : Continuous (fun z : ℂ => z - c) := by fun_prop
    simpa only [sub_self] using H.tendsto c
  have H' : f =ᶠ[𝓝 c] g := by
    filter_upwards [H.comp_tendsto ht] with z hz
    change f (c + (z - c)) = g (c + (z - c)) at hz
    have he : c + (z - c) = z := by ring
    simpa only [he] using hz
  exact hfhol.eqOn_of_preconnected_of_eventuallyEq hghol hUc hc H'

theorem glue_holomorphic_ode {ι : Type*} (V : E → E)
    (U : ι → Set ℂ) (hU : ∀ i, IsOpen (U i)) (f : ι → ℂ → E)
    (hf : ∀ i z, z ∈ U i → HasDerivAt (f i) (V (f i z)) z)
    (hcompat : ∀ i j z, z ∈ U i → z ∈ U j → f i z = f j z) :
    ∃ g : ℂ → E, (∀ i, EqOn g (f i) (U i)) ∧
      ∀ z ∈ ⋃ i, U i, HasDerivAt g (V (g z)) z := by
  classical
  let g : ℂ → E := fun z => if h : ∃ i, z ∈ U i then f h.choose z else 0
  have heq (i : ι) (z : ℂ) (hz : z ∈ U i) : g z = f i z := by
    have H : ∃ j, z ∈ U j := ⟨i, hz⟩
    dsimp [g]
    rw [dif_pos H]
    exact hcompat H.choose i z H.choose_spec hz
  refine ⟨g, heq, ?_⟩
  intro z hz
  obtain ⟨i, hi⟩ := mem_iUnion.mp hz
  have H : g =ᶠ[𝓝 z] f i := Filter.mem_of_superset ((hU i).mem_nhds hi) (heq i)
  rw [heq i z hi]
  exact (hf i z hi).congr_of_eventuallyEq H

/-- Uniform local existence extends a bounded solution on a disk by a
fixed positive amount. Agreement on overlaps follows from uniqueness. -/
theorem extend_holomorphic_ode_ball (V : E → E) (hV : AnalyticOnNhd ℂ V univ)
    (f : ℂ → E) (r δ B : ℝ) (hr : 0 < r) (hδ : 0 < δ)
    (hf : ∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z)
    (hbound : ∀ z ∈ ball (0 : ℂ) r, ‖f z‖ ≤ B)
    (hex : ∀ a : E, ‖a‖ ≤ B → ∃ g : ℂ → E, g 0 = a ∧
      ∀ z ∈ ball (0 : ℂ) δ, HasDerivAt g (V (g z)) z) :
    ∃ g : ℂ → E, EqOn g f (ball (0 : ℂ) r) ∧
      ∀ z ∈ ball (0 : ℂ) (r + δ), HasDerivAt g (V (g z)) z := by
  classical
  choose G hG0 hG using fun c : ball (0 : ℂ) r => hex (f c) (hbound c c.property)
  let H : ball (0 : ℂ) r → ℂ → E := fun c z => G c (z - c)
  have hH (c : ball (0 : ℂ) r) (z : ℂ) (hz : z ∈ ball (c : ℂ) δ) :
      HasDerivAt (H c) (V (H c z)) z := by
    have hz' : z - c ∈ ball (0 : ℂ) δ := by simpa [dist_eq_norm] using hz
    simpa only [H, one_smul, Function.comp_apply] using!
      (hG c (z - c) hz').scomp z ((hasDerivAt_id z).sub_const (c : ℂ))
  have hcenter (c : ball (0 : ℂ) r) : H c c = f c := by simpa [H] using hG0 c
  have hlocal (c : ball (0 : ℂ) r) : EqOn (H c) f (ball (c : ℂ) δ ∩ ball 0 r) :=
    holomorphic_ode_unique_at V hV (H c) f _ (isOpen_ball.inter isOpen_ball)
      ((convex_ball (c : ℂ) δ).inter (convex_ball 0 r)).isPreconnected c
      ⟨mem_ball_self hδ, c.property⟩
      (fun z hz => hH c z hz.1) (fun z hz => hf z hz.2) (hcenter c)
  have hcompat (c d : ball (0 : ℂ) r) (z : ℂ)
      (hc : z ∈ ball (c : ℂ) δ) (hd : z ∈ ball (d : ℂ) δ) : H c z = H d z := by
    let m : ℂ := midpoint ℝ (c : ℂ) (d : ℂ)
    have hdist : dist (c : ℂ) (d : ℂ) < 2 * δ := by
      have := dist_triangle (c : ℂ) z (d : ℂ)
      rw [dist_comm (c : ℂ) z] at this
      simp only [mem_ball] at hc hd
      linarith
    have hmc : m ∈ ball (c : ℂ) δ := by
      simp only [mem_ball, m, dist_midpoint_left, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
      linarith
    have hmd : m ∈ ball (d : ℂ) δ := by
      simp only [mem_ball, m, dist_midpoint_right, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
      linarith
    have hmr : m ∈ ball (0 : ℂ) r := (convex_ball (0 : ℂ) r).midpoint_mem c.property d.property
    have he := holomorphic_ode_unique_at V hV (H c) (H d) _
      (isOpen_ball.inter isOpen_ball)
      ((convex_ball (c : ℂ) δ).inter (convex_ball (d : ℂ) δ)).isPreconnected m ⟨hmc, hmd⟩
      (fun w hw => hH c w hw.1) (fun w hw => hH d w hw.2)
      ((hlocal c ⟨hmc, hmr⟩).trans (hlocal d ⟨hmd, hmr⟩).symm)
    exact he ⟨hc, hd⟩
  obtain ⟨g, heq, hg⟩ := glue_holomorphic_ode V (fun c : ball (0 : ℂ) r => ball (c : ℂ) δ)
    (fun _ => isOpen_ball) H hH hcompat
  refine ⟨g, ?_, ?_⟩
  · intro z hz
    exact (heq ⟨z, hz⟩ (mem_ball_self hδ)).trans (hcenter ⟨z, hz⟩)
  · intro z hz
    apply hg z
    obtain ⟨c, hc, hcz⟩ := exists_dist_lt_lt (x := (0 : ℂ)) (z := z) hr hδ (by
      simpa only [mem_ball, dist_comm, add_comm] using hz)
    exact mem_iUnion.mpr ⟨⟨c, by simpa only [mem_ball, dist_comm] using hc⟩,
      by simpa only [mem_ball, dist_comm] using hcz⟩

end EHP
end

-- ==== EHP.Deformation.GlobalExistence



section

open Metric Set

namespace EHP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [CompleteSpace E] [ProperSpace E]

/-- An a priori bound on all smaller disks gives complex existence on
the prescribed disk; no continuation theorem is assumed. -/
theorem exists_holomorphic_ode_on_ball_of_bound (V : E → E)
    (hV : AnalyticOnNhd ℂ V univ) (a : E) (R B : ℝ) (hR : 0 < R)
    (hbound : ∀ r : ℝ, 0 < r → r ≤ R → ∀ f : ℂ → E, f 0 = a →
      (∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z) →
      ∀ z ∈ ball (0 : ℂ) r, ‖f z‖ ≤ B) :
    ∃ f : ℂ → E, f 0 = a ∧
      ∀ z ∈ ball (0 : ℂ) R, HasDerivAt f (V (f z)) z := by
  obtain ⟨r₀, hr₀, f₀, hf₀0, hf₀⟩ := exists_holomorphic_ode V hV a
  have hab : ‖a‖ ≤ B := by
    have H := hbound (min r₀ R) (lt_min hr₀ hR) (min_le_right _ _) f₀ hf₀0
      (fun z hz => hf₀ z (ball_subset_ball (min_le_left _ _) hz)) 0
      (mem_ball_self (lt_min hr₀ hR))
    simpa only [hf₀0] using H
  obtain ⟨δ, hδ, hex⟩ := exists_uniform_holomorphic_ode_radius V hV B
    ((norm_nonneg a).trans hab)
  have H (k : ℕ) : ∃ f : ℂ → E, f 0 = a ∧
      ∀ z ∈ ball (0 : ℂ) (min (((k : ℝ) + 1) * δ) R), HasDerivAt f (V (f z)) z := by
    induction k with
    | zero =>
      obtain ⟨f, hf0, hf⟩ := hex a hab
      refine ⟨f, hf0, fun z hz => hf z ?_⟩
      apply ball_subset_ball (min_le_left δ R)
      simpa only [Nat.cast_zero, zero_add, one_mul] using hz
    | succ k ih =>
      obtain ⟨f, hf0, hf⟩ := ih
      let r : ℝ := min (((k : ℝ) + 1) * δ) R
      have hr : 0 < r := lt_min (mul_pos (by positivity) hδ) hR
      obtain ⟨g, hgf, hg⟩ := extend_holomorphic_ode_ball V hV f r δ B hr hδ hf
        (hbound r hr (min_le_right _ _) f hf0 hf) hex
      refine ⟨g, (hgf (mem_ball_self hr)).trans hf0, fun z hz => hg z ?_⟩
      apply ball_subset_ball (show min (((((k + 1 : ℕ) : ℝ)) + 1) * δ) R ≤ r + δ from ?_) hz
      dsimp [r]
      by_cases hk : ((k : ℝ) + 1) * δ ≤ R
      · rw [min_eq_left hk]
        have H := min_le_left (((((k + 1 : ℕ) : ℝ)) + 1) * δ) R
        push_cast at H ⊢
        nlinarith
      · rw [min_eq_right (le_of_not_ge hk)]
        exact (min_le_right _ _).trans (le_add_of_nonneg_right hδ.le)
  obtain ⟨k, hk⟩ := exists_nat_gt (R / δ)
  have hkR : R ≤ ((k : ℝ) + 1) * δ := by
    have H := (div_lt_iff₀ hδ).mp hk
    nlinarith
  simpa only [min_eq_right hkR] using H k

/-- Boundedness on each compact parameter subdisk yields a solution on
the open unit disk. -/
theorem exists_holomorphic_ode_on_unitDisk_of_bound (V : E → E)
    (hV : AnalyticOnNhd ℂ V univ) (a : E)
    (hbound : ∀ R : ℝ, 0 < R → R < 1 → ∃ B : ℝ,
      ∀ r : ℝ, 0 < r → r ≤ R → ∀ f : ℂ → E, f 0 = a →
      (∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z) →
      ∀ z ∈ ball (0 : ℂ) r, ‖f z‖ ≤ B) :
    ∃ f : ℂ → E, f 0 = a ∧
      ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt f (V (f z)) z := by
  classical
  have hex (R : {r : ℝ // 0 < r ∧ r < 1}) :
      ∃ f : ℂ → E, f 0 = a ∧
        ∀ z ∈ ball (0 : ℂ) R.val, HasDerivAt f (V (f z)) z := by
    obtain ⟨B, hB⟩ := hbound R R.property.1 R.property.2
    exact exists_holomorphic_ode_on_ball_of_bound V hV a R B R.property.1 hB
  choose F hF0 hF using hex
  have hcompat (R S : {r : ℝ // 0 < r ∧ r < 1}) (z : ℂ)
      (hRz : z ∈ ball (0 : ℂ) R.val) (hSz : z ∈ ball (0 : ℂ) S.val) : F R z = F S z := by
    have hmin : 0 < min R.val S.val := lt_min R.property.1 S.property.1
    have heq := holomorphic_ode_unique V a (hV a (mem_univ _)) (F R) (F S)
      (ball (0 : ℂ) (min R.val S.val)) isOpen_ball (convex_ball _ _).isPreconnected
      (mem_ball_self hmin)
      (fun w hw => hF R w (ball_subset_ball (min_le_left _ _) hw))
      (fun w hw => hF S w (ball_subset_ball (min_le_right _ _) hw)) (hF0 R) (hF0 S)
    exact heq (by simpa only [mem_ball, lt_min_iff] using And.intro hRz hSz)
  obtain ⟨f, heq, hf⟩ := glue_holomorphic_ode V
    (fun R : {r : ℝ // 0 < r ∧ r < 1} => ball (0 : ℂ) R.val) (fun _ => isOpen_ball)
    F hF hcompat
  refine ⟨f, ?_, ?_⟩
  · let R : {r : ℝ // 0 < r ∧ r < 1} := ⟨1 / 2, by norm_num⟩
    exact (heq R (mem_ball_self R.property.1)).trans (hF0 R)
  · intro z hz
    have hz1 : ‖z‖ < 1 := by simpa using hz
    let R : {r : ℝ // 0 < r ∧ r < 1} :=
      ⟨(‖z‖ + 1) / 2, by constructor <;> linarith [norm_nonneg z]⟩
    exact hf z (mem_iUnion.mpr ⟨R, by simp only [mem_ball, dist_zero_right, R]; linarith⟩)

end EHP
end

-- ==== EHP.Definitions


/-!
# The geometric statement of the EHP conjecture

Length is one-dimensional Hausdorff measure in the ordinary Euclidean
metric on `ℂ`. It is kept in `ℝ≥0∞`, so infinite length is never silently
converted to zero. The finiteness obligation is recorded explicitly.
-/


section

open Polynomial
open scoped MeasureTheory ENNReal

namespace EHP

/-- The polynomial lemniscate, as a set without traversal multiplicities. -/
def lemniscate (p : ℂ[X]) : Set ℂ := {z | ‖p.eval z‖ = 1}

/-- Geometric length, including the possibility of infinity. -/
def length (p : ℂ[X]) : ℝ≥0∞ := μH[1] (lemniscate p)

/-- The model of degree `n` appearing in the manuscript. -/
def model (n : ℕ) : ℂ[X] := X ^ n - 1

/-- The proposed equality family, with its unit constant written explicitly. -/
def extremalPolynomial (n : ℕ) (z₀ v : ℂ) : ℂ[X] := (X - C z₀) ^ n - C v

/-- Exact algebraic description of the equality family. -/
def IsExtremalForm (n : ℕ) (p : ℂ[X]) : Prop :=
  ∃ z₀ v : ℂ, ‖v‖ = 1 ∧ p = extremalPolynomial n z₀ v

/-- Finite length must be proved separately; it is not an implicit convention. -/
def LengthFiniteness : Prop :=
  ∀ p : ℂ[X], 1 ≤ p.natDegree → length p < ⊤

/-- This definition records the open main inequality; it is not a proof. -/
def MainInequality : Prop :=
  ∀ (n : ℕ) (p : ℂ[X]), 1 ≤ n → p.Monic → p.natDegree = n →
    length p ≤ length (model n)

/-- This definition records the open equality classification. -/
def EqualityClassification : Prop :=
  ∀ (n : ℕ) (p : ℂ[X]), 1 ≤ n → p.Monic → p.natDegree = n →
    (length p = length (model n) ↔ IsExtremalForm n p)

@[simp] theorem mem_lemniscate (p : ℂ[X]) (z : ℂ) :
    z ∈ lemniscate p ↔ ‖p.eval z‖ = 1 := Iff.rfl

@[simp] theorem model_eval (n : ℕ) (z : ℂ) :
    (model n).eval z = z ^ n - 1 := by simp [model]

@[simp] theorem extremalPolynomial_eval (n : ℕ) (z₀ v z : ℂ) :
    (extremalPolynomial n z₀ v).eval z = (z - z₀) ^ n - v := by
  simp [extremalPolynomial]

/-- The unit-modulus formulation is exactly the exponential formulation
in the paper; it does not enlarge the proposed equality family. -/
theorem isExtremalForm_iff_exp (n : ℕ) (p : ℂ[X]) :
    IsExtremalForm n p ↔
      ∃ (z₀ : ℂ) (θ : ℝ), p = (X - C z₀) ^ n - C (Complex.exp (θ * Complex.I)) := by
  constructor
  · rintro ⟨z₀, v, hv, hp⟩
    obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff v).mp hv
    exact ⟨z₀, θ, by simpa [extremalPolynomial, hθ] using hp⟩
  · rintro ⟨z₀, θ, hp⟩
    exact ⟨z₀, Complex.exp (θ * Complex.I), Complex.norm_exp_ofReal_mul_I θ, hp⟩

end EHP
end

-- ==== EHP.CriticalValues



section

open Polynomial

namespace EHP

def IsCriticalPoint (p : ℂ[X]) (ζ : ℂ) : Prop := p.derivative.eval ζ = 0

def criticalValues (p : ℂ[X]) : Set ℂ := p.eval '' {ζ | IsCriticalPoint p ζ}

/-- Multiplicities are not discarded in the proof: the derivative roots,
together with one copy of every distinct root, recover the entire root multiset. -/
theorem roots_derivative_add_dedup (p : ℂ[X]) (hp : p ≠ 0) (hn : 0 < p.natDegree)
    (hcrit : ∀ ζ : ℂ, p.derivative.IsRoot ζ → p.IsRoot ζ) :
    p.derivative.roots + p.roots.dedup = p.roots := by
  classical
  have hp' : p.derivative ≠ 0 := derivative_ne_zero.mpr hn.ne'
  apply Multiset.ext.mpr
  intro ζ
  by_cases hζ : ζ ∈ p.roots
  · have hr : p.IsRoot ζ := (mem_roots hp).mp hζ
    rw [Multiset.count_add, count_roots, Multiset.count_dedup,
      if_pos hζ, count_roots, derivative_rootMultiplicity_of_root hr]
    have hm : 0 < p.rootMultiplicity ζ := by
      rw [← count_roots]
      exact Multiset.count_pos.mpr hζ
    omega
  · have hζ' : ζ ∉ p.derivative.roots := by
      intro h
      exact hζ ((mem_roots hp).mpr (hcrit ζ ((mem_roots hp').mp h)))
    simp [hζ, hζ']

/-- If every critical point of a nonconstant monic polynomial is a zero,
then that polynomial is a power of a monic linear polynomial. -/
theorem eq_pow_of_critical_points_are_roots (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree)
    (hcrit : ∀ ζ : ℂ, p.derivative.IsRoot ζ → p.IsRoot ζ) :
    ∃ z₀ : ℂ, p = (X - C z₀) ^ p.natDegree := by
  classical
  have hsum := roots_derivative_add_dedup p hp.ne_zero hn hcrit
  have hcard := congrArg Multiset.card hsum
  rw [Multiset.card_add,
    ← (IsAlgClosed.splits p.derivative).natDegree_eq_card_roots,
    ← (IsAlgClosed.splits p).natDegree_eq_card_roots,
    natDegree_derivative] at hcard
  have hone : p.roots.dedup.card = 1 := by omega
  obtain ⟨z₀, hz₀⟩ := Multiset.card_eq_one.mp hone
  have hroots : p.roots = Multiset.replicate p.roots.card z₀ := by
    apply Multiset.eq_replicate_card.mpr
    intro z hz
    have hd : z ∈ p.roots.dedup := Multiset.mem_dedup.mpr hz
    rw [hz₀] at hd
    exact Multiset.mem_singleton.mp hd
  refine ⟨z₀, ?_⟩
  calc
    p = (p.roots.map fun z => X - C z).prod :=
      (IsAlgClosed.splits p).eq_prod_roots_of_monic hp
    _ = (X - C z₀) ^ p.roots.card := by rw [hroots]; simp
    _ = (X - C z₀) ^ p.natDegree := by
      rw [← (IsAlgClosed.splits p).natDegree_eq_card_roots]

/-- Algebraic classification of polynomials with one finite critical value.
For degree one the hypothesis is vacuous, and the conclusion still holds. -/
theorem single_critical_value (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (v : ℂ) (hv : ∀ ζ : ℂ, IsCriticalPoint p ζ → p.eval ζ = v) :
    ∃ z₀ : ℂ, p = (X - C z₀) ^ p.natDegree + C v := by
  have hq : (p - C v).Monic := by
    exact hp.sub_of_left ((degree_C_le).trans_lt (natDegree_pos_iff_degree_pos.mp hn))
  have hnq : 0 < (p - C v).natDegree := by simpa using hn
  have hc : ∀ ζ : ℂ, (p - C v).derivative.IsRoot ζ → (p - C v).IsRoot ζ := by
    intro ζ hζ
    have hpc : IsCriticalPoint p ζ := by simpa [IsCriticalPoint, IsRoot.def] using hζ
    simp [IsRoot.def, hv ζ hpc]
  obtain ⟨z₀, hz₀⟩ := eq_pow_of_critical_points_are_roots (p - C v) hq hnq hc
  refine ⟨z₀, ?_⟩
  simpa using (sub_eq_iff_eq_add.mp hz₀)

end EHP
end

-- ==== EHP.Symmetries



section

open Polynomial
open scoped MeasureTheory

namespace EHP

theorem lemniscate_comp_affine (p : ℂ[X]) (u a : ℂ) :
    lemniscate (p.comp (C u * X + C a)) =
      (fun z : ℂ => u * z + a) ⁻¹' lemniscate p := by
  ext z
  simp [lemniscate, Polynomial.eval_comp]

/-- Rotations and translations of the source preserve geometric length. -/
theorem length_comp_affine (p : ℂ[X]) {u : ℂ} (hu : ‖u‖ = 1) (a : ℂ) :
    length (p.comp (C u * X + C a)) = length p := by
  have hu₀ : u ≠ 0 := by
    intro h
    simp [h] at hu
  have hi : Isometry (fun z : ℂ => u * z + a) := by
    apply isometry_iff_dist_eq.mpr
    intro z w
    simp only [dist_eq_norm]
    calc
      ‖u * z + a - (u * w + a)‖ = ‖u * (z - w)‖ := by congr 1; ring
      _ = ‖z - w‖ := by rw [norm_mul, hu, one_mul]
  have hs : Function.Surjective (fun z : ℂ => u * z + a) := by
    intro w
    refine ⟨(w - a) / u, ?_⟩
    field_simp
    ring
  unfold length
  rw [lemniscate_comp_affine, hi.hausdorffMeasure_preimage (Or.inr hs)]
  simp [hs.range_eq]

theorem length_comp_translate (p : ℂ[X]) (a : ℂ) :
    length (p.comp (X + C a)) = length p := by
  simpa using length_comp_affine p (u := 1) (by simp) a

theorem lemniscate_mul_unit (p : ℂ[X]) {v : ℂ} (hv : ‖v‖ = 1) :
    lemniscate (C v * p) = lemniscate p := by
  ext z
  simp [lemniscate, hv]

/-- A rotation of the target does not change the lemniscate as a set. -/
theorem length_mul_unit (p : ℂ[X]) {v : ℂ} (hv : ‖v‖ = 1) :
    length (C v * p) = length p := by
  unfold length
  rw [lemniscate_mul_unit p hv]

/-- Every monic linear polynomial has the model length. -/
theorem length_eq_model_of_natDegree_one (p : ℂ[X]) (hp : p.Monic)
    (hn : p.natDegree = 1) : length p = length (model 1) := by
  have hpoly : (model 1).comp (X + C (p.coeff 0 + 1)) = p := by
    rw [hp.eq_X_add_C hn]
    simp [model]
    ring
  rw [← hpoly]
  exact length_comp_translate (model 1) (p.coeff 0 + 1)

/-- The equality classification has no exceptional linear case. -/
theorem isExtremalForm_of_natDegree_one (p : ℂ[X]) (hp : p.Monic)
    (hn : p.natDegree = 1) : IsExtremalForm 1 p := by
  refine ⟨-(p.coeff 0 + 1), 1, by simp, ?_⟩
  rw [hp.eq_X_add_C hn]
  simp [extremalPolynomial]
  ring

/-- Each member of the proposed equality family has exactly the model length.
This is the sufficiency direction, and uses no maximality assertion. -/
theorem length_extremalPolynomial (n : ℕ) (hn : 0 < n) (z₀ v : ℂ)
    (hv : ‖v‖ = 1) :
    length (extremalPolynomial n z₀ v) = length (model n) := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq v hn
  have hun : ‖u‖ ^ n = 1 := by
    rw [← norm_pow, hu, hv]
  have hu₁ : ‖u‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg u) hn.ne').mp hun
  have hpoly : (extremalPolynomial n z₀ v).comp (C u * X + C z₀) =
      C v * model n := by
    simp only [extremalPolynomial, sub_comp, pow_comp, X_comp, C_comp,
      add_sub_cancel_right, mul_pow, ← map_pow, hu, model]
    ring
  calc
    length (extremalPolynomial n z₀ v) =
        length ((extremalPolynomial n z₀ v).comp (C u * X + C z₀)) :=
      (length_comp_affine _ hu₁ _).symm
    _ = length (C v * model n) := by rw [hpoly]
    _ = length (model n) := length_mul_unit _ hv

theorem length_eq_model_of_isExtremalForm {n : ℕ} (hn : 0 < n) {p : ℂ[X]}
    (hp : IsExtremalForm n p) : length p = length (model n) := by
  rcases hp with ⟨z₀, v, hv, rfl⟩
  exact length_extremalPolynomial n hn z₀ v hv

theorem degree_one_comparison (p : ℂ[X]) (hp : p.Monic) (hn : p.natDegree = 1) :
    length p ≤ length (model 1) ∧
      (length p = length (model 1) ↔ IsExtremalForm 1 p) := by
  have h := length_eq_model_of_natDegree_one p hp hn
  exact ⟨h.le, ⟨fun _ => isExtremalForm_of_natDegree_one p hp hn, fun _ => h⟩⟩

end EHP
end

-- ==== EHP.Normalization



section

open Polynomial

namespace EHP

def IsCentered (p : ℂ[X]) : Prop := p.coeff (p.natDegree - 1) = 0

theorem isCentered_iff_sum_roots (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree) :
    IsCentered p ↔ p.roots.sum = 0 := by
  rw [IsCentered, ← nextCoeff_of_natDegree_pos hn,
    (IsAlgClosed.splits p).nextCoeff_eq_neg_sum_roots_of_monic hp, neg_eq_zero]

theorem monic_comp_translate (p : ℂ[X]) (hp : p.Monic) (a : ℂ) :
    (p.comp (X + C a)).Monic := by
  change (p.comp (X + C a)).leadingCoeff = 1
  rw [← taylor_apply, leadingCoeff_taylor]
  exact hp

theorem natDegree_comp_translate (p : ℂ[X]) (a : ℂ) :
    (p.comp (X + C a)).natDegree = p.natDegree := by
  rw [← taylor_apply, natDegree_taylor]

theorem nextCoeff_comp_translate (p : ℂ[X]) (hp : p.Monic) (a : ℂ) :
    (p.comp (X + C a)).nextCoeff = p.nextCoeff + p.natDegree * a := by
  have hr : (p.comp (X + C a)).roots = p.roots.map (fun z => z - a) := by
    simpa using roots_comp_C_mul_X_add_C p 1 a isUnit_one
  rw [(IsAlgClosed.splits _).nextCoeff_eq_neg_sum_roots_of_monic
    (monic_comp_translate p hp a), hr,
    (IsAlgClosed.splits p).nextCoeff_eq_neg_sum_roots_of_monic hp]
  simp only [Multiset.sum_map_sub, Multiset.map_id', Multiset.map_const',
    Multiset.sum_replicate, nsmul_eq_mul]
  rw [← (IsAlgClosed.splits p).natDegree_eq_card_roots]
  ring

/-- The translation used to center a monic polynomial. -/
def centeringShift (p : ℂ[X]) : ℂ := -p.nextCoeff / p.natDegree

def centeredPolynomial (p : ℂ[X]) : ℂ[X] := p.comp (X + C (centeringShift p))

/-- Centering is a translation, preserves the degree and monicity, and
preserves the geometric length exactly. -/
theorem centeredPolynomial_spec (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree) :
    (centeredPolynomial p).Monic ∧
      (centeredPolynomial p).natDegree = p.natDegree ∧
      IsCentered (centeredPolynomial p) ∧
      length (centeredPolynomial p) = length p := by
  have hn₀ : (p.natDegree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine ⟨monic_comp_translate p hp _, natDegree_comp_translate p _, ?_,
    length_comp_translate p _⟩
  unfold IsCentered
  rw [← nextCoeff_of_natDegree_pos (by simpa [centeredPolynomial,
    natDegree_comp_translate] using hn)]
  rw [centeredPolynomial, nextCoeff_comp_translate p hp, centeringShift]
  field_simp
  ring

end EHP
end

-- ==== EHP.Deformation.Algebra


/-!
# Polynomial division underlying the deformation

This module proves only the algebraic assertions. Existence and continuation
of the parameter-dependent polynomial and source flows are separate obligations.
-/


section

open Polynomial

namespace EHP

def deformationQuotient (p : ℂ[X]) : ℂ[X] := p ^ 2 / p.derivative

def deformationRemainder (p : ℂ[X]) : ℂ[X] := p ^ 2 % p.derivative

theorem deformation_division (p : ℂ[X]) :
    p ^ 2 = p.derivative * deformationQuotient p + deformationRemainder p := by
  exact (EuclideanDomain.div_add_mod (p ^ 2) p.derivative).symm

theorem deformationRemainder_natDegree_lt (p : ℂ[X]) (hn : 2 ≤ p.natDegree) :
    (deformationRemainder p).natDegree < p.natDegree - 1 := by
  have hd : p.derivative.natDegree ≠ 0 := by rw [natDegree_derivative]; omega
  simpa [deformationRemainder, natDegree_derivative] using natDegree_mod_lt (p ^ 2) hd

theorem deformationRemainder_eval_critical (p : ℂ[X]) (ζ : ℂ)
    (hζ : IsCriticalPoint p ζ) :
    (deformationRemainder p).eval ζ = (p.eval ζ) ^ 2 := by
  change p.derivative.eval ζ = 0 at hζ
  have h := congrArg (fun q : ℂ[X] => q.eval ζ) (deformation_division p)
  simpa [hζ] using h.symm

/-- Adding any multiple of the remainder preserves the two highest
coefficients. This is the infinitesimal algebra used by the polynomial flow. -/
theorem deformation_step_spec (p : ℂ[X]) (hp : p.Monic) (hn : 2 ≤ p.natDegree) (t : ℂ) :
    (p + C t * deformationRemainder p).Monic ∧
      (p + C t * deformationRemainder p).natDegree = p.natDegree ∧
      (p + C t * deformationRemainder p).coeff (p.natDegree - 1) =
        p.coeff (p.natDegree - 1) := by
  have hd : (C t * deformationRemainder p).natDegree < p.natDegree - 1 :=
    (natDegree_C_mul_le t _).trans_lt (deformationRemainder_natDegree_lt p hn)
  have hd' : (C t * deformationRemainder p).natDegree < p.natDegree := by omega
  refine ⟨hp.add_of_left (degree_lt_degree hd'),
    natDegree_add_eq_left_of_natDegree_lt hd', ?_⟩
  rw [coeff_add, coeff_eq_zero_of_natDegree_lt hd, add_zero]

theorem deformation_step_centered (p : ℂ[X]) (hp : p.Monic) (hn : 2 ≤ p.natDegree)
    (hc : IsCentered p) (t : ℂ) : IsCentered (p + C t * deformationRemainder p) := by
  obtain ⟨_, hd, hcoeff⟩ := deformation_step_spec p hp hn t
  unfold IsCentered
  rw [hd, hcoeff]
  exact hc

end EHP
end

-- ==== EHP.AlgebraicReduction



section

open Polynomial

namespace EHP

/-- A global maximizer, with the admissible degree and leading coefficient
included in its definition. This predicate does not assert existence. -/
def IsMaximizer (n : ℕ) (p : ℂ[X]) : Prop :=
  p.Monic ∧ p.natDegree = n ∧
    ∀ q : ℂ[X], q.Monic → q.natDegree = n → length q ≤ length p

theorem isExtremalForm_of_single_unit_critical_value (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (v : ℂ) (hv : ‖v‖ = 1)
    (hc : ∀ ζ : ℂ, IsCriticalPoint p ζ → p.eval ζ = v) :
    IsExtremalForm p.natDegree p := by
  obtain ⟨z₀, hz₀⟩ := single_critical_value p hp hn v hc
  refine ⟨z₀, -v, by simpa using hv, ?_⟩
  simpa [extremalPolynomial] using hz₀

theorem single_critical_value_centered (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) (hc : IsCentered p) (v : ℂ)
    (hv : ∀ ζ : ℂ, IsCriticalPoint p ζ → p.eval ζ = v) :
    p = X ^ p.natDegree + C v := by
  have hnpos : 0 < p.natDegree := by omega
  have hn₀ : (p.natDegree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hnpos.ne'
  obtain ⟨z₀, hz₀⟩ := single_critical_value p hp hnpos v hv
  have hsub : p - C v = (X - C z₀) ^ p.natDegree := sub_eq_iff_eq_add.mpr hz₀
  change p.coeff (p.natDegree - 1) = 0 at hc
  have hnext : (p - C v).nextCoeff = 0 := by
    rw [nextCoeff_of_natDegree_pos (by simpa using hnpos), natDegree_sub_C,
      coeff_sub, coeff_C]
    simp [show p.natDegree - 1 ≠ 0 by omega, hc]
  have hh := congrArg Polynomial.nextCoeff hsub
  rw [hnext, (monic_X_sub_C z₀).nextCoeff_pow, nextCoeff_X_sub_C,
    nsmul_eq_mul] at hh
  have hz : z₀ = 0 := by
    have hmul : (p.natDegree : ℂ) * (-z₀) = 0 := hh.symm
    exact neg_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hn₀)
  simpa [hz] using hz₀

/-- The exact algebraic last step of the length comparison. Its hypothesis
about a dominating polynomial is explicit and remains an analytic obligation. -/
theorem comparison_of_dominating_single_critical_value
    (n : ℕ) (hn : 0 < n) (p q : ℂ[X])
    (hq : q.Monic) (hqn : q.natDegree = n) (hdom : length p ≤ length q)
    (v : ℂ) (hv : ‖v‖ = 1)
    (hc : ∀ ζ : ℂ, IsCriticalPoint q ζ → q.eval ζ = v) :
    length p ≤ length (model n) := by
  have hform := isExtremalForm_of_single_unit_critical_value q hq (by omega) v hv hc
  rw [hqn] at hform
  exact hdom.trans_eq (length_eq_model_of_isExtremalForm hn hform)

/-- A polynomial attaining the model length is a maximizer once the
global inequality has been established. The inequality is not assumed silently. -/
theorem isMaximizer_of_model_equality
    (hmain : MainInequality) (n : ℕ) (hn : 1 ≤ n) (p : ℂ[X])
    (hp : p.Monic) (hpn : p.natDegree = n) (heq : length p = length (model n)) :
    IsMaximizer n p := by
  refine ⟨hp, hpn, fun q hq hqn => ?_⟩
  rw [heq]
  exact hmain n q hn hq hqn

end EHP
end

-- ==== EHP.RootContinuity



section

open Polynomial Filter
open scoped Topology

namespace EHP

/-- Coefficient convergence in a fixed degree allows each root of the limit,
including a multiple root, to be approached by roots of the sequence.
No continuous labeling of all roots is assumed. -/
theorem exists_tendsto_roots_of_coeff_tendsto (p : ℂ[X]) (P : ℕ → ℂ[X])
    (hp : p.Monic) (hP : ∀ k, (P k).Monic)
    (hdeg : ∀ k, (P k).natDegree = p.natDegree)
    (hcoeff : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    {a : ℂ} (ha : p.eval a = 0) :
    ∃ z : ℕ → ℂ, (∀ k, (P k).eval (z k) = 0) ∧ Tendsto z atTop (𝓝 a) := by
  classical
  let e : ℕ → (Fin (p.natDegree + 1) → ℂ) :=
    fun k j => (P k).coeff j - p.coeff j
  let δ : ℕ → ℝ := fun k => ‖e k‖ + 1 / ((k : ℝ) + 1)
  have hδpos : ∀ k, 0 < δ k := by
    intro k
    dsimp [δ]
    positivity
  have he : Tendsto e atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro j
    simpa [e] using (hcoeff j).sub (tendsto_const_nhds (x := p.coeff j))
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using he.norm.add tendsto_one_div_add_atTop_nhds_zero_nat
  have hclose : ∀ k j, ‖(P k).coeff j - p.coeff j‖ < δ k := by
    intro k j
    by_cases hj : j < p.natDegree + 1
    · have hle : ‖(P k).coeff j - p.coeff j‖ ≤ ‖e k‖ :=
        norm_le_pi_norm (e k) ⟨j, hj⟩
      exact hle.trans_lt (lt_add_of_pos_right _ (by positivity))
    · have hlt : p.natDegree < j := by omega
      rw [coeff_eq_zero_of_natDegree_lt (by rw [hdeg k]; exact hlt),
        coeff_eq_zero_of_natDegree_lt hlt, sub_self, norm_zero]
      exact hδpos k
  have hx : ∀ k, ∃ z ∈ (P k).roots,
      ‖a - z‖ < ((p.natDegree + 1) * δ k) ^ (p.natDegree : ℝ)⁻¹ * max ‖a‖ 1 := by
    intro k
    exact exists_roots_norm_sub_lt_of_norm_coeff_sub_lt (hδpos k) ha hp (hP k)
      (hdeg k) (hclose k) (IsAlgClosed.splits _)
  choose z hz hb using hx
  refine ⟨z, fun k => (mem_roots (hP k).ne_zero).mp (hz k), ?_⟩
  have hn : p.natDegree ≠ 0 := by
    intro h
    have hp1 := (hp.natDegree_eq_zero).mp h
    simp [hp1] at ha
  have hpow : 0 < (p.natDegree : ℝ)⁻¹ := by positivity
  have hbzero : Tendsto
      (fun k => ((p.natDegree + 1) * δ k) ^ (p.natDegree : ℝ)⁻¹ * max ‖a‖ 1)
      atTop (𝓝 0) := by
    have hm : Tendsto (fun k => ((p.natDegree : ℝ) + 1) * δ k) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (p.natDegree : ℝ) + 1)).mul hδ
    have h := (Real.continuousAt_rpow_const 0 (p.natDegree : ℝ)⁻¹
      (Or.inr hpow.le)).tendsto.comp hm
    simpa [Real.zero_rpow hpow.ne'] using h.mul_const (max ‖a‖ 1)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun k => norm_nonneg _) (fun k => by simpa [norm_sub_rev] using (hb k).le)
    hbzero

/-- Evaluation is continuous when the coefficients and evaluation points
converge and all degrees are bounded by one fixed integer. -/
theorem tendsto_eval_of_coeff_tendsto (P : ℕ → ℂ[X]) (p : ℂ[X]) (n : ℕ)
    (hP : ∀ k, (P k).natDegree ≤ n) (hp : p.natDegree ≤ n)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (z : ℕ → ℂ) (a : ℂ) (hz : Tendsto z atTop (𝓝 a)) :
    Tendsto (fun k => (P k).eval (z k)) atTop (𝓝 (p.eval a)) := by
  have he : ∀ k, (P k).eval (z k) =
      ∑ j ∈ Finset.range (n + 1), (P k).coeff j * z k ^ j :=
    fun k => eval_eq_sum_range' ((hP k).trans_lt (Nat.lt_succ_self n)) _
  simp_rw [he, eval_eq_sum_range' (hp.trans_lt (Nat.lt_succ_self n))]
  exact tendsto_finsetSum _ fun j _ => (hc j).mul (hz.pow j)

/-- A monic normalization of the derivative, used only in positive degree. -/
def normalizedDerivative (p : ℂ[X]) : ℂ[X] :=
  C (p.natDegree : ℂ)⁻¹ * p.derivative

theorem normalizedDerivative_monic (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree) :
    (normalizedDerivative p).Monic := by
  have hnz : (p.natDegree : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [normalizedDerivative, Monic, leadingCoeff_mul, hp.leadingCoeff, hnz]

theorem normalizedDerivative_natDegree (p : ℂ[X]) (hn : 0 < p.natDegree) :
    (normalizedDerivative p).natDegree = p.natDegree - 1 := by
  have hnz : (p.natDegree : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [normalizedDerivative, natDegree_C_mul (inv_ne_zero hnz), natDegree_derivative]

theorem normalizedDerivative_eval_zero_iff (p : ℂ[X]) (hn : 0 < p.natDegree) (ζ : ℂ) :
    (normalizedDerivative p).eval ζ = 0 ↔ IsCriticalPoint p ζ := by
  have hnz : (p.natDegree : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [normalizedDerivative, IsCriticalPoint, hnz]

theorem exists_tendsto_criticalPoints_of_coeff_tendsto (p : ℂ[X]) (P : ℕ → ℂ[X])
    (hp : p.Monic) (hn : 0 < p.natDegree) (hP : ∀ k, (P k).Monic)
    (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    {ζ : ℂ} (hζ : IsCriticalPoint p ζ) :
    ∃ z : ℕ → ℂ, (∀ k, IsCriticalPoint (P k) (z k)) ∧ Tendsto z atTop (𝓝 ζ) := by
  have hkn : ∀ k, 0 < (P k).natDegree := fun k => by rw [hd k]; exact hn
  obtain ⟨z, hz, hlim⟩ := exists_tendsto_roots_of_coeff_tendsto
    (normalizedDerivative p) (fun k => normalizedDerivative (P k))
    (normalizedDerivative_monic p hp hn)
    (fun k => normalizedDerivative_monic (P k) (hP k) (hkn k))
    (fun k => by rw [normalizedDerivative_natDegree _ (hkn k),
      normalizedDerivative_natDegree _ hn, hd k])
    (fun j => by
      simp only [normalizedDerivative, coeff_C_mul, coeff_derivative, hd]
      exact tendsto_const_nhds.mul ((hc (j + 1)).mul tendsto_const_nhds))
    ((normalizedDerivative_eval_zero_iff p hn ζ).mpr hζ)
  exact ⟨z, fun k => (normalizedDerivative_eval_zero_iff (P k) (hkn k) (z k)).mp (hz k),
    hlim⟩

/-- The critical-value bound is sequentially closed in fixed monic degree;
multiple critical points are included. -/
theorem critical_value_bound_of_coeff_tendsto (p : ℂ[X]) (P : ℕ → ℂ[X])
    (hp : p.Monic) (hn : 0 < p.natDegree) (hP : ∀ k, (P k).Monic)
    (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (M : ℝ) (hM : ∀ k ζ, IsCriticalPoint (P k) ζ → ‖(P k).eval ζ‖ ≤ M)
    {ζ : ℂ} (hζ : IsCriticalPoint p ζ) : ‖p.eval ζ‖ ≤ M := by
  obtain ⟨z, hz, hlim⟩ := exists_tendsto_criticalPoints_of_coeff_tendsto
    p P hp hn hP hd hc hζ
  have he := tendsto_eval_of_coeff_tendsto P p p.natDegree
    (fun k => (hd k).le) le_rfl hc z ζ hlim
  exact le_of_tendsto he.norm (Filter.Eventually.of_forall (fun k => hM k (z k) (hz k)))

theorem critical_value_bound_of_coeff_tendsto_variable (p : ℂ[X]) (P : ℕ → ℂ[X])
    (hp : p.Monic) (hn : 0 < p.natDegree) (hP : ∀ k, (P k).Monic)
    (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (M : ℕ → ℝ) (m : ℝ) (hlimM : Tendsto M atTop (𝓝 m))
    (hM : ∀ k ζ, IsCriticalPoint (P k) ζ → ‖(P k).eval ζ‖ ≤ M k)
    {ζ : ℂ} (hζ : IsCriticalPoint p ζ) : ‖p.eval ζ‖ ≤ m := by
  obtain ⟨z, hz, hlim⟩ := exists_tendsto_criticalPoints_of_coeff_tendsto
    p P hp hn hP hd hc hζ
  have he := tendsto_eval_of_coeff_tendsto P p p.natDegree
    (fun k => (hd k).le) le_rfl hc z ζ hlim
  exact le_of_tendsto_of_tendsto he.norm hlimM
    (Filter.Eventually.of_forall (fun k => hM k (z k) (hz k)))

/-- The contradiction limit in the compactness argument: a centered monic
limit with vanishing critical values must be the power map. -/
theorem eq_power_of_critical_values_vanish (p : ℂ[X]) (P : ℕ → ℂ[X])
    (hp : p.Monic) (hn : 2 ≤ p.natDegree) (hcenter : IsCentered p)
    (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (M : ℕ → ℝ) (hlimM : Tendsto M atTop (𝓝 0))
    (hM : ∀ k ζ, IsCriticalPoint (P k) ζ → ‖(P k).eval ζ‖ ≤ M k) :
    p = X ^ p.natDegree := by
  have hcrit : ∀ ζ, IsCriticalPoint p ζ → p.eval ζ = 0 := by
    intro ζ hζ
    exact norm_eq_zero.mp (le_antisymm
      (critical_value_bound_of_coeff_tendsto_variable p P hp (by omega) hP hd hc M 0
        hlimM hM hζ) (norm_nonneg _))
  simpa using single_critical_value_centered p hp hn hcenter 0 hcrit

end EHP
end

-- ==== EHP.CoefficientSpace



section

open Polynomial Filter
open scoped Topology

namespace EHP

/-- Coordinates for all monic degree-`n` polynomials; centering is the
vanishing of the final entry. -/
def monicFromCoefficients (n : ℕ) (a : Fin n → ℂ) : ℂ[X] :=
  X ^ n + Polynomial.ofFn n a

theorem monicFromCoefficients_monic (n : ℕ) (a : Fin n → ℂ) :
    (monicFromCoefficients n a).Monic := by
  apply (monic_X_pow n).add_of_left
  simpa only [degree_X_pow] using Polynomial.ofFn_degree_lt a

theorem monicFromCoefficients_natDegree (n : ℕ) (a : Fin n → ℂ) :
    (monicFromCoefficients n a).natDegree = n := by
  rw [monicFromCoefficients, natDegree_add_eq_left_of_degree_lt]
  · simp
  · simpa only [degree_X_pow] using Polynomial.ofFn_degree_lt a

theorem monicFromCoefficients_coeff_low (n : ℕ) (a : Fin n → ℂ) (j : Fin n) :
    (monicFromCoefficients n a).coeff j = a j := by
  simp [monicFromCoefficients, coeff_X_pow, j.isLt.ne, Polynomial.ofFn_coeff_eq_val_of_lt a j.isLt]

theorem monicFromCoefficients_coeff_high (n : ℕ) (a : Fin n → ℂ) (j : ℕ)
    (hj : n ≤ j) :
    (monicFromCoefficients n a).coeff j = if j = n then 1 else 0 := by
  simp [monicFromCoefficients, Polynomial.ofFn_coeff_eq_zero_of_ge a hj, coeff_X_pow]

theorem continuous_monicFromCoefficients_coeff (n j : ℕ) :
    Continuous (fun a : Fin n → ℂ => (monicFromCoefficients n a).coeff j) := by
  by_cases hj : j < n
  · have he : (fun a : Fin n → ℂ => (monicFromCoefficients n a).coeff j) =
        fun a => a ⟨j, hj⟩ := by
      funext a
      exact monicFromCoefficients_coeff_low n a ⟨j, hj⟩
    rw [he]
    exact continuous_apply _
  · have he : (fun a : Fin n → ℂ => (monicFromCoefficients n a).coeff j) =
        fun _ => if j = n then 1 else 0 := by
      funext a
      exact monicFromCoefficients_coeff_high n a j (by omega)
    rw [he]
    exact continuous_const

theorem monicFromCoefficients_centered (n : ℕ) (hn : 0 < n) (a : Fin n → ℂ) :
    IsCentered (monicFromCoefficients n a) ↔ a ⟨n - 1, by omega⟩ = 0 := by
  rw [IsCentered, monicFromCoefficients_natDegree]
  exact congrArg (fun z : ℂ => z = 0)
    (monicFromCoefficients_coeff_low n a ⟨n - 1, by omega⟩) |>.to_iff

theorem monicFromCoefficients_eq_power_iff (n : ℕ) (a : Fin n → ℂ) :
    monicFromCoefficients n a = X ^ n ↔ a = 0 := by
  constructor
  · intro h
    funext j
    have hc := congrArg (fun p : ℂ[X] => p.coeff j) h
    rw [monicFromCoefficients_coeff_low] at hc
    simpa [coeff_X_pow, j.isLt.ne] using hc
  · rintro rfl
    simp [monicFromCoefficients]

theorem monicFromCoefficients_toFn (p : ℂ[X]) (hp : p.Monic) :
    monicFromCoefficients p.natDegree (Polynomial.toFn p.natDegree p) = p := by
  ext j
  by_cases hj : j < p.natDegree
  · rw [monicFromCoefficients_coeff_low _ _ ⟨j, hj⟩]
    rfl
  · rw [monicFromCoefficients_coeff_high _ _ j (by omega)]
    by_cases h : j = p.natDegree
    · subst j
      simp [hp.coeff_natDegree]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp [h]

/-- The coefficient-space set occurring in the critical compactness lemma. -/
def criticalBoundedCoefficients (n : ℕ) (M : ℝ) : Set (Fin n → ℂ) :=
  {a | IsCentered (monicFromCoefficients n a) ∧
    ∀ ζ, IsCriticalPoint (monicFromCoefficients n a) ζ →
      ‖(monicFromCoefficients n a).eval ζ‖ ≤ M}

theorem isClosed_criticalBoundedCoefficients (n : ℕ) (hn : 0 < n) (M : ℝ) :
    IsClosed (criticalBoundedCoefficients n M) := by
  apply isSeqClosed_iff_isClosed.mp
  intro a v hv hlim
  have hc : ∀ j, Tendsto (fun k => (monicFromCoefficients n (a k)).coeff j) atTop
      (𝓝 ((monicFromCoefficients n v).coeff j)) :=
    fun j => (continuous_monicFromCoefficients_coeff n j).tendsto v |>.comp hlim
  refine ⟨?_, ?_⟩
  · change (monicFromCoefficients n v).coeff ((monicFromCoefficients n v).natDegree - 1) = 0
    rw [monicFromCoefficients_natDegree]
    have hz : ∀ k, (monicFromCoefficients n (a k)).coeff (n - 1) = 0 := by
      intro k
      simpa [IsCentered, monicFromCoefficients_natDegree] using (hv k).1
    exact tendsto_nhds_unique (hc (n - 1))
      (by simpa only [hz] using (tendsto_const_nhds (x := (0 : ℂ))))
  · exact fun ζ hζ => critical_value_bound_of_coeff_tendsto
      (monicFromCoefficients n v) (fun k => monicFromCoefficients n (a k))
      (monicFromCoefficients_monic n v) (by rwa [monicFromCoefficients_natDegree])
      (fun k => monicFromCoefficients_monic n (a k))
      (fun k => by simp only [monicFromCoefficients_natDegree]) hc M
      (fun k => (hv k).2) hζ

/-- A uniform nonzero critical-value bound on the normalized coefficient
sphere. This is the qualitative estimate needed for properness. -/
theorem exists_critical_value_lower_bound (n : ℕ) (hn : 2 ≤ n) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a : Fin n → ℂ,
      IsCentered (monicFromCoefficients n a) → ‖a‖ = 1 →
      ∃ ζ : ℂ, IsCriticalPoint (monicFromCoefficients n a) ζ ∧
        ε < ‖(monicFromCoefficients n a).eval ζ‖ := by
  classical
  by_contra! h
  have hex : ∀ k : ℕ, ∃ a : Fin n → ℂ,
      IsCentered (monicFromCoefficients n a) ∧ ‖a‖ = 1 ∧
      ∀ ζ, IsCriticalPoint (monicFromCoefficients n a) ζ →
        ‖(monicFromCoefficients n a).eval ζ‖ ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    exact h (1 / ((k : ℝ) + 1)) (by positivity)
  choose a hac han hab using hex
  obtain ⟨v, hv, φ, hφ, hlim⟩ := (isCompact_sphere (0 : Fin n → ℂ) 1).tendsto_subseq
    (fun k => by simpa [Metric.mem_sphere, dist_zero_right] using han k)
  have hcoeff : ∀ j, Tendsto
      (fun k => (monicFromCoefficients n (a (φ k))).coeff j) atTop
      (𝓝 ((monicFromCoefficients n v).coeff j)) :=
    fun j => (continuous_monicFromCoefficients_coeff n j).tendsto v |>.comp hlim
  have hcenter : IsCentered (monicFromCoefficients n v) := by
    change (monicFromCoefficients n v).coeff ((monicFromCoefficients n v).natDegree - 1) = 0
    rw [monicFromCoefficients_natDegree]
    have hz : ∀ k, (monicFromCoefficients n (a (φ k))).coeff (n - 1) = 0 := by
      intro k
      simpa [IsCentered, monicFromCoefficients_natDegree] using hac (φ k)
    exact tendsto_nhds_unique (hcoeff (n - 1))
      (by simpa only [hz] using (tendsto_const_nhds (x := (0 : ℂ))))
  have heq : monicFromCoefficients n v = X ^ n := by
    have hvanish := eq_power_of_critical_values_vanish
      (monicFromCoefficients n v) (fun k => monicFromCoefficients n (a (φ k)))
      (monicFromCoefficients_monic n v) (by simpa only [monicFromCoefficients_natDegree])
      hcenter (fun k => monicFromCoefficients_monic n (a (φ k)))
      (fun k => by simp only [monicFromCoefficients_natDegree]) hcoeff
      (fun k => 1 / ((φ k : ℝ) + 1))
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
      (fun k => hab (φ k))
    simpa only [monicFromCoefficients_natDegree] using hvanish
  have hvzero := (monicFromCoefficients_eq_power_iff n v).mp heq
  simp [hvzero] at hv

end EHP
end

-- ==== EHP.Deformation.Coefficients



section

open Polynomial

namespace EHP

/-- A single polynomial over the coefficient ring represents the whole
space of monic degree-n polynomials. -/
def universalMonic (n : ℕ) : (MvPolynomial (Fin n) ℂ)[X] :=
  X ^ n + Polynomial.ofFn n (fun j => MvPolynomial.X j)

theorem universalMonic_monic (n : ℕ) : (universalMonic n).Monic := by
  apply (monic_X_pow n).add_of_left
  simpa only [degree_X_pow] using Polynomial.ofFn_degree_lt (fun j : Fin n =>
    (MvPolynomial.X j : MvPolynomial (Fin n) ℂ))

theorem universalMonic_natDegree (n : ℕ) : (universalMonic n).natDegree = n := by
  rw [universalMonic, natDegree_add_eq_left_of_degree_lt]
  · simp
  · simpa only [degree_X_pow] using Polynomial.ofFn_degree_lt (fun j : Fin n =>
      (MvPolynomial.X j : MvPolynomial (Fin n) ℂ))

theorem universalMonic_specialize (n : ℕ) (a : Fin n → ℂ) :
    (universalMonic n).map (MvPolynomial.eval a) = monicFromCoefficients n a := by
  ext j
  by_cases hj : j < n
  · simp [universalMonic, monicFromCoefficients, coeff_X_pow, hj.ne,
      Polynomial.ofFn_coeff_eq_val_of_lt _ hj]
  · simp [universalMonic, monicFromCoefficients,
      Polynomial.ofFn_coeff_eq_zero_of_ge _ (by omega : n ≤ j)]

def universalNormalizedDerivative (n : ℕ) : (MvPolynomial (Fin n) ℂ)[X] :=
  C (MvPolynomial.C (n : ℂ)⁻¹) * (universalMonic n).derivative

theorem universalNormalizedDerivative_monic (n : ℕ) (hn : 0 < n) :
    (universalNormalizedDerivative n).Monic := by
  apply monic_C_mul_of_mul_leadingCoeff_eq_one
  rw [leadingCoeff_derivative, (universalMonic_monic n).leadingCoeff,
    universalMonic_natDegree, one_mul]
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simpa only [← map_natCast (MvPolynomial.C : ℂ →+* MvPolynomial (Fin n) ℂ),
    ← map_mul, inv_mul_cancel₀ hnc, map_one]

theorem universalNormalizedDerivative_specialize (n : ℕ) (a : Fin n → ℂ) :
    (universalNormalizedDerivative n).map (MvPolynomial.eval a) =
      C (n : ℂ)⁻¹ * (monicFromCoefficients n a).derivative := by
  simp only [universalNormalizedDerivative, Polynomial.map_mul, Polynomial.map_C,
    MvPolynomial.eval_C, ← derivative_map, universalMonic_specialize]

theorem polynomial_mod_C_mul (p q : ℂ[X]) (a : ℂ) (ha : a ≠ 0) :
    p % (C a * q) = p % q := by
  rw [EuclideanDomain.mod_eq_sub_mul_div, EuclideanDomain.mod_eq_sub_mul_div, div_C_mul]
  congr 1
  rw [mul_assoc, mul_left_comm q, ← mul_assoc, ← C_mul, mul_inv_cancel₀ ha, C_1, one_mul]

/-- Division by the derivative is represented over a polynomial
coefficient ring; no division by a moving coefficient is needed. -/
def universalTargetRemainder (n : ℕ) (G : ℂ[X]) : (MvPolynomial (Fin n) ℂ)[X] :=
  (G.map MvPolynomial.C).comp (universalMonic n) %ₘ universalNormalizedDerivative n

theorem universalTargetRemainder_specialize (n : ℕ) (hn : 0 < n)
    (G : ℂ[X]) (a : Fin n → ℂ) :
    (universalTargetRemainder n G).map (MvPolynomial.eval a) =
      G.comp (monicFromCoefficients n a) % (monicFromCoefficients n a).derivative := by
  rw [universalTargetRemainder, map_modByMonic _ (universalNormalizedDerivative_monic n hn)]
  have hg : (G.map MvPolynomial.C).map (MvPolynomial.eval a) = G := by
    ext j
    simp
  rw [Polynomial.map_comp, hg, universalMonic_specialize,
    universalNormalizedDerivative_specialize]
  have hmon : (C (n : ℂ)⁻¹ * (monicFromCoefficients n a).derivative).Monic := by
    rw [← universalNormalizedDerivative_specialize n a]
    exact (universalNormalizedDerivative_monic n hn).map (MvPolynomial.eval a)
  rw [modByMonic_eq_mod _ hmon]
  exact polynomial_mod_C_mul _ _ _ (inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne'))

theorem analytic_targetRemainder_coeff (n : ℕ) (hn : 0 < n) (G : ℂ[X]) (j : ℕ) :
    AnalyticOnNhd ℂ
      (fun a : Fin n → ℂ =>
        (G.comp (monicFromCoefficients n a) % (monicFromCoefficients n a).derivative).coeff j)
      Set.univ := by
  have h := AnalyticOnNhd.eval_mvPolynomial ((universalTargetRemainder n G).coeff j)
  refine h.congr isOpen_univ ?_
  intro a _
  have he := congrArg (fun p : ℂ[X] => p.coeff j)
    (universalTargetRemainder_specialize n hn G a)
  simpa only [coeff_map] using he

end EHP
end

-- ==== EHP.Deformation.PolynomialFlow



section

open Polynomial Metric

namespace EHP

def targetRemainder (G p : ℂ[X]) : ℂ[X] := G.comp p % p.derivative

def targetVectorField (n : ℕ) (G : ℂ[X]) (a : Fin n → ℂ) : Fin n → ℂ :=
  fun j => (targetRemainder G (monicFromCoefficients n a)).coeff j

theorem analytic_targetVectorField (n : ℕ) (hn : 0 < n) (G : ℂ[X]) :
    AnalyticOnNhd ℂ (targetVectorField n G) Set.univ :=
  AnalyticOnNhd.pi (fun j : Fin n => analytic_targetRemainder_coeff n hn G j)

theorem targetRemainder_natDegree_lt (G p : ℂ[X]) (hn : 2 ≤ p.natDegree) :
    (targetRemainder G p).natDegree < p.natDegree - 1 := by
  have hd : p.derivative.natDegree ≠ 0 := by rw [natDegree_derivative]; omega
  simpa only [targetRemainder, natDegree_derivative] using natDegree_mod_lt (G.comp p) hd

theorem targetVectorField_top (n : ℕ) (hn : 2 ≤ n) (G : ℂ[X]) (a : Fin n → ℂ) :
    targetVectorField n G a ⟨n - 1, by omega⟩ = 0 := by
  apply coeff_eq_zero_of_natDegree_lt
  simpa only [monicFromCoefficients_natDegree] using targetRemainder_natDegree_lt G
    (monicFromCoefficients n a) (by simpa only [monicFromCoefficients_natDegree])

/-- Local existence of the polynomial half of the target deformation.
The source flow and global continuation are distinct obligations. -/
theorem exists_local_polynomial_flow (n : ℕ) (hn : 2 ≤ n) (G p : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p) :
    ∃ r > (0 : ℝ), ∃ F : ℂ → ℂ[X], F 0 = p ∧
      (∀ β ∈ ball (0 : ℂ) r, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β)) ∧
      (∀ j β, β ∈ ball (0 : ℂ) r →
        HasDerivAt (fun t => (F t).coeff j) ((targetRemainder G (F β)).coeff j) β) := by
  let a₀ : Fin n → ℂ := Polynomial.toFn n p
  have ha₀ : monicFromCoefficients n a₀ = p := by
    subst n
    exact monicFromCoefficients_toFn p hp
  obtain ⟨r, hr, a, ha0, ha⟩ := exists_holomorphic_ode (targetVectorField n G)
    (analytic_targetVectorField n (by omega) G) a₀
  have hcoord (j : Fin n) (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) :
      HasDerivAt (fun t => a t j) (targetVectorField n G (a β) j) β := by
    exact (ContinuousLinearMap.proj j : (Fin n → ℂ) →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt β (ha β hβ)
  have htop (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) : a β ⟨n - 1, by omega⟩ = 0 := by
    have hd0 (t : ℂ) (ht : t ∈ ball (0 : ℂ) r) :
        HasDerivAt (fun t => a t ⟨n - 1, by omega⟩) 0 t := by
      simpa only [targetVectorField_top n hn G] using hcoord ⟨n - 1, by omega⟩ t ht
    have H := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) r).isPreconnected
      (fun t ht => (hd0 t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hd0 t ht).deriv) hβ (mem_ball_self hr)
    rw [ha0] at H
    have hc0 : a₀ ⟨n - 1, by omega⟩ = 0 := by
      change p.coeff (n - 1) = 0
      simpa only [IsCentered, hd] using hc
    exact H.trans hc0
  refine ⟨r, hr, (fun β => monicFromCoefficients n (a β)), ?_, ?_, ?_⟩
  · simpa only [ha0] using ha₀
  · intro β hβ
    exact ⟨monicFromCoefficients_monic n _, monicFromCoefficients_natDegree n _,
      (monicFromCoefficients_centered n (by omega) _).mpr (htop β hβ)⟩
  · intro j β hβ
    by_cases hj : j < n
    · simpa only [monicFromCoefficients_coeff_low n _ ⟨j, hj⟩, targetVectorField] using
        hcoord ⟨j, hj⟩ β hβ
    · have hR : (targetRemainder G (monicFromCoefficients n (a β))).coeff j = 0 := by
        apply coeff_eq_zero_of_natDegree_lt
        have H := targetRemainder_natDegree_lt G (monicFromCoefficients n (a β))
          (by simpa only [monicFromCoefficients_natDegree])
        rw [monicFromCoefficients_natDegree] at H
        omega
      simp only [monicFromCoefficients_coeff_high n _ j (by omega), hR]
      exact hasDerivAt_const β _

end EHP
end

-- ==== EHP.Deformation.CoefficientTrajectory



section

open Polynomial

namespace EHP

theorem toFn_monicFromCoefficients (n : ℕ) (a : Fin n → ℂ) :
    Polynomial.toFn n (monicFromCoefficients n a) = a := by
  funext j
  exact monicFromCoefficients_coeff_low n a j

theorem coefficient_trajectory_properties (n : ℕ) (hn : 2 ≤ n) (G : ℂ[X])
    (a : ℂ → Fin n → ℂ) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U)
    (h0 : 0 ∈ U) (hcenter : IsCentered (monicFromCoefficients n (a 0)))
    (ha : ∀ β ∈ U, HasDerivAt a (targetVectorField n G (a β)) β) :
    (∀ β ∈ U, IsCentered (monicFromCoefficients n (a β))) ∧
    (∀ j β, β ∈ U → HasDerivAt (fun t => (monicFromCoefficients n (a t)).coeff j)
      ((targetRemainder G (monicFromCoefficients n (a β))).coeff j) β) := by
  have hcoord (j : Fin n) (β : ℂ) (hβ : β ∈ U) :
      HasDerivAt (fun t => a t j) (targetVectorField n G (a β) j) β :=
    (ContinuousLinearMap.proj j : (Fin n → ℂ) →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt β (ha β hβ)
  constructor
  · intro β hβ
    apply (monicFromCoefficients_centered n (by omega) _).mpr
    have hd0 (t : ℂ) (ht : t ∈ U) : HasDerivAt (fun t => a t ⟨n - 1, by omega⟩) 0 t := by
      simpa only [targetVectorField_top n hn G] using hcoord ⟨n - 1, by omega⟩ t ht
    have H := hU.is_const_of_deriv_eq_zero hUc
      (fun t ht => (hd0 t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hd0 t ht).deriv) hβ h0
    exact H.trans ((monicFromCoefficients_centered n (by omega) _).mp hcenter)
  · intro j β hβ
    by_cases hj : j < n
    · simpa only [monicFromCoefficients_coeff_low n _ ⟨j, hj⟩, targetVectorField] using
        hcoord ⟨j, hj⟩ β hβ
    · have hR : (targetRemainder G (monicFromCoefficients n (a β))).coeff j = 0 := by
        apply coeff_eq_zero_of_natDegree_lt
        have H := targetRemainder_natDegree_lt G (monicFromCoefficients n (a β))
          (by simpa only [monicFromCoefficients_natDegree])
        rw [monicFromCoefficients_natDegree] at H
        omega
      simp only [monicFromCoefficients_coeff_high n _ j (by omega), hR]
      exact hasDerivAt_const β _

end EHP
end

-- ==== EHP.Deformation.Quotient



section

open Polynomial

namespace EHP

def universalTargetQuotient (n : ℕ) (G : ℂ[X]) : (MvPolynomial (Fin n) ℂ)[X] :=
  C (MvPolynomial.C (n : ℂ)⁻¹) *
    ((G.map MvPolynomial.C).comp (universalMonic n) /ₘ universalNormalizedDerivative n)

theorem universalTargetQuotient_specialize (n : ℕ) (hn : 0 < n)
    (G : ℂ[X]) (a : Fin n → ℂ) :
    (universalTargetQuotient n G).map (MvPolynomial.eval a) =
      G.comp (monicFromCoefficients n a) / (monicFromCoefficients n a).derivative := by
  rw [universalTargetQuotient, Polynomial.map_mul, Polynomial.map_C,
    MvPolynomial.eval_C, map_divByMonic _ (universalNormalizedDerivative_monic n hn)]
  have hg : (G.map MvPolynomial.C).map (MvPolynomial.eval a) = G := by
    ext j
    simp
  rw [Polynomial.map_comp, hg, universalMonic_specialize,
    universalNormalizedDerivative_specialize]
  have hmon : (C (n : ℂ)⁻¹ * (monicFromCoefficients n a).derivative).Monic := by
    rw [← universalNormalizedDerivative_specialize n a]
    exact (universalNormalizedDerivative_monic n hn).map (MvPolynomial.eval a)
  rw [divByMonic_eq_div _ hmon, div_C_mul, inv_inv, ← mul_assoc, ← C_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), C_1, one_mul]

theorem analytic_universal_eval (n : ℕ) (Q : (MvPolynomial (Fin n) ℂ)[X]) :
    AnalyticOnNhd ℂ
      (fun x : (Fin n → ℂ) × ℂ => (Q.map (MvPolynomial.eval x.1)).eval x.2)
      Set.univ := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
      simpa only [Polynomial.map_add, eval_add, Pi.add_apply] using! hp.add hq
  | monomial j a =>
      have ha := AnalyticOnNhd.eval_continuousLinearMap
        (ContinuousLinearMap.fst ℂ (Fin n → ℂ) ℂ) a
      have hz : AnalyticOnNhd ℂ (fun x : (Fin n → ℂ) × ℂ => x.2) Set.univ :=
        fun x _ => (ContinuousLinearMap.snd ℂ (Fin n → ℂ) ℂ).analyticAt x
      simpa only [map_monomial, eval_monomial, Pi.pow_apply] using! ha.mul (hz.pow j)

theorem analytic_targetQuotient_eval (n : ℕ) (hn : 0 < n) (G : ℂ[X]) :
    AnalyticOnNhd ℂ
      (fun x : (Fin n → ℂ) × ℂ =>
        (G.comp (monicFromCoefficients n x.1) /
          (monicFromCoefficients n x.1).derivative).eval x.2) Set.univ := by
  simpa only [universalTargetQuotient_specialize n hn G] using
    analytic_universal_eval n (universalTargetQuotient n G)

end EHP
end

-- ==== EHP.Deformation.SourceFlow



section

open Polynomial Metric

namespace EHP

def coupledTargetVectorField (n : ℕ) (G : ℂ[X]) (x : (Fin n → ℂ) × ℂ) :
    (Fin n → ℂ) × ℂ :=
  (targetVectorField n G x.1,
    (G.comp (monicFromCoefficients n x.1) /
      (monicFromCoefficients n x.1).derivative).eval x.2)

theorem analytic_coupledTargetVectorField (n : ℕ) (hn : 0 < n) (G : ℂ[X]) :
    AnalyticOnNhd ℂ (coupledTargetVectorField n G) Set.univ := by
  have ha : AnalyticOnNhd ℂ
      (fun x : (Fin n → ℂ) × ℂ => targetVectorField n G x.1) Set.univ :=
    (analytic_targetVectorField n hn G).comp
      (fun x _ => (ContinuousLinearMap.fst ℂ (Fin n → ℂ) ℂ).analyticAt x)
      (Set.mapsTo_univ _ _)
  exact ha.prod (analytic_targetQuotient_eval n hn G)

theorem monicFromCoefficients_toFn_of_degree (p : ℂ[X]) (n : ℕ)
    (hp : p.Monic) (hd : p.natDegree = n) :
    monicFromCoefficients n (Polynomial.toFn n p) = p := by
  subst n
  exact monicFromCoefficients_toFn p hp

/-- Each initial source point has a holomorphic local trajectory for the
same polynomial family. A common spatial neighborhood and continuation
are not asserted here. -/
theorem exists_local_source_trajectory (n : ℕ) (hn : 2 ≤ n) (G : ℂ[X])
    (F : ℂ → ℂ[X]) (r : ℝ) (hr : 0 < r)
    (hF : ∀ β ∈ ball (0 : ℂ) r, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ ball (0 : ℂ) r →
      HasDerivAt (fun t => (F t).coeff j) ((targetRemainder G (F β)).coeff j) β)
    (z : ℂ) :
    ∃ ρ > (0 : ℝ), ρ ≤ r ∧ ∃ φ : ℂ → ℂ, φ 0 = z ∧
      ∀ β ∈ ball (0 : ℂ) ρ,
        HasDerivAt φ ((G.comp (F β) / (F β).derivative).eval (φ β)) β := by
  let a : ℂ → Fin n → ℂ := fun β => Polynomial.toFn n (F β)
  have haeq (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) :
      monicFromCoefficients n (a β) = F β :=
    monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2
  have ha (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) :
      HasDerivAt a (targetVectorField n G (a β)) β := by
    apply hasDerivAt_pi.mpr
    intro j
    simpa only [targetVectorField, haeq β hβ] using! hder j β hβ
  obtain ⟨s, hs, γ, hγ0, hγ⟩ := exists_holomorphic_ode (coupledTargetVectorField n G)
    (analytic_coupledTargetVectorField n (by omega) G) (a 0, z)
  let ρ : ℝ := min r s
  have hρ : 0 < ρ := lt_min hr hs
  have hρr : ρ ≤ r := min_le_left _ _
  have hρs : ρ ≤ s := min_le_right _ _
  have heq : Set.EqOn a (fun β => (γ β).1) (ball (0 : ℂ) ρ) := by
    apply holomorphic_ode_unique (targetVectorField n G) (a 0)
      (analytic_targetVectorField n (by omega) G (a 0) (Set.mem_univ _))
      a (fun β => (γ β).1) (ball (0 : ℂ) ρ) isOpen_ball
      (convex_ball (0 : ℂ) ρ).isPreconnected (mem_ball_self hρ)
    · intro β hβ
      exact ha β (ball_subset_ball hρr hβ)
    · intro β hβ
      exact (hγ β (ball_subset_ball hρs hβ)).fst
    · rfl
    · simpa only [hγ0]
  refine ⟨ρ, hρ, hρr, (fun β => (γ β).2), ?_, ?_⟩
  · simpa only [hγ0]
  · intro β hβ
    have H := (hγ β (ball_subset_ball hρs hβ)).snd
    change HasDerivAt (fun β => (γ β).2)
      ((G.comp (monicFromCoefficients n (γ β).1) /
        (monicFromCoefficients n (γ β).1).derivative).eval (γ β).2) β at H
    have he : a β = (γ β).1 := heq hβ
    rwa [← he, haeq β (ball_subset_ball hρr hβ)] at H

end EHP
end

-- ==== EHP.Deformation.Evaluation



section

open Polynomial Filter
open scoped Topology

namespace EHP

theorem polynomial_family_eval_hasDerivAt (F : ℂ → ℂ[X]) (R : ℂ[X])
    (φ : ℂ → ℂ) (φ' β : ℂ) (N : ℕ)
    (hN : ∀ᶠ t in 𝓝 β, (F t).natDegree < N) (hR : R.natDegree < N)
    (hF : ∀ j < N, HasDerivAt (fun t => (F t).coeff j) (R.coeff j) β)
    (hφ : HasDerivAt φ φ' β) :
    HasDerivAt (fun t => (F t).eval (φ t))
      (R.eval (φ β) + (F β).derivative.eval (φ β) * φ') β := by
  have H := HasDerivAt.fun_sum (u := Finset.range N)
    (fun j hj => (hF j (Finset.mem_range.mp hj)).mul (hφ.pow j))
  simp only [Pi.mul_apply, Pi.pow_apply] at H
  have he : (∑ j ∈ Finset.range N,
      (R.coeff j * φ β ^ j + (F β).coeff j * ((j : ℂ) * φ β ^ (j - 1) * φ'))) =
      R.eval (φ β) + (F β).derivative.eval (φ β) * φ' := by
    rw [Finset.sum_add_distrib, ← eval_eq_sum_range' hR,
      Polynomial.derivative_eval, Polynomial.sum_over_range' _ (by simp) N hN.self_of_nhds,
      Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [he] at H
  apply H.congr_of_eventuallyEq
  filter_upwards [hN] with t ht
  exact eval_eq_sum_range' ht (φ t)

theorem polynomial_source_flow_eval (F : ℂ → ℂ[X]) (φ : ℂ → ℂ) (G : ℂ[X])
    (β : ℂ) (n : ℕ) (hn : 2 ≤ n)
    (hdegree : ∀ᶠ t in 𝓝 β, (F t).natDegree = n)
    (hF : ∀ j, HasDerivAt (fun t => (F t).coeff j)
      ((targetRemainder G (F β)).coeff j) β)
    (hφ : HasDerivAt φ ((G.comp (F β) / (F β).derivative).eval (φ β)) β) :
    HasDerivAt (fun t => (F t).eval (φ t)) (G.eval ((F β).eval (φ β))) β := by
  have hd : (F β).natDegree = n := hdegree.self_of_nhds
  have hR : (targetRemainder G (F β)).natDegree < n + 1 := by
    have H := targetRemainder_natDegree_lt G (F β) (by omega)
    omega
  have H := polynomial_family_eval_hasDerivAt F (targetRemainder G (F β)) φ _ β (n + 1)
    (hdegree.mono (fun t ht => by omega)) hR (fun j _ => hF j) hφ
  convert H using 1
  have he := congrArg (fun p : ℂ[X] => p.eval (φ β))
    (EuclideanDomain.div_add_mod (G.comp (F β)) (F β).derivative)
  simpa only [eval_add, eval_mul, eval_comp, targetRemainder, add_comm] using he.symm

end EHP
end

-- ==== EHP.Deformation.Mobius



section

namespace EHP

/-- The target-plane deformation. Statements involving its pole always
include the necessary nonvanishing hypothesis. -/
def mobius (β w : ℂ) : ℂ := w / (1 - β * w)

theorem mobius_denominator_ne_zero {β w : ℂ} (hβ : ‖β‖ < 1) (hw : ‖w‖ ≤ 1) :
    1 - β * w ≠ 0 := by
  intro h
  have hm : β * w = 1 := (sub_eq_zero.mp h).symm
  have hlt : ‖β * w‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg β) hw).trans_lt hβ
  simp [hm] at hlt

theorem mobius_inverse {β w : ℂ} (hw : 1 - β * w ≠ 0) :
    mobius (-β) (mobius β w) = w := by
  have hi : 1 - (-β) * mobius β w = (1 - β * w)⁻¹ := by
    dsimp [mobius]
    field_simp
    ring
  rw [mobius, hi, div_inv_eq_mul, mobius, div_mul_cancel₀ _ hw]

theorem mobius_injOn (β : ℂ) :
    Set.InjOn (mobius β) {w | 1 - β * w ≠ 0} := by
  intro w hw v hv h
  have := congrArg (mobius (-β)) h
  simpa [mobius_inverse hw, mobius_inverse hv] using this

theorem mobius_hasDerivAt {β w : ℂ} (hw : 1 - β * w ≠ 0) :
    HasDerivAt (mobius β) (1 / (1 - β * w) ^ 2) w := by
  have h := (hasDerivAt_id w).div
    ((hasDerivAt_const w (1 : ℂ)).sub ((hasDerivAt_id w).const_mul β)) hw
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => rfl)
  simp only [Pi.sub_apply, Pi.div_apply, id_eq]
  field_simp
  ring

theorem mobius_parameter_hasDerivAt {β w : ℂ} (hw : 1 - β * w ≠ 0) :
    HasDerivAt (fun t : ℂ => mobius t w) (mobius β w ^ 2) β := by
  have h := (hasDerivAt_const β w).div
    ((hasDerivAt_const β (1 : ℂ)).sub ((hasDerivAt_id β).mul_const w)) hw
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => rfl)
  simp only [Pi.sub_apply, Pi.div_apply, id_eq, mobius]
  field_simp
  ring

/-- Applying the same Möbius map to the value and to the target circle
does not move the original source points. -/
theorem mem_mobius_unitCircle_iff {β w : ℂ} (hβ : ‖β‖ < 1)
    (hw : 1 - β * w ≠ 0) :
    mobius β w ∈ mobius β '' {v : ℂ | ‖v‖ = 1} ↔ ‖w‖ = 1 := by
  constructor
  · rintro ⟨v, hv, h⟩
    have he := mobius_injOn β (mobius_denominator_ne_zero hβ hv.le) hw h
    simpa [← he] using hv
  · intro h
    exact ⟨w, h, rfl⟩

theorem norm_sq_one_add (z : ℂ) :
    ‖1 + z‖ ^ 2 = 1 + 2 * z.re + ‖z‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
  ring

theorem norm_eq_norm_one_add_iff (β u : ℂ) :
    ‖u‖ = ‖1 + β * u‖ ↔
      (1 - ‖β‖ ^ 2) * ‖u‖ ^ 2 - 2 * (β * u).re = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg u) (norm_nonneg (1 + β * u)),
    norm_sq_one_add, norm_mul, mul_pow]
  constructor <;> intro h <;> nlinarith

theorem moving_circle_eq (β : ℂ) (hβ : ‖β‖ < 1) :
    mobius β '' {w : ℂ | ‖w‖ = 1} =
      {u : ℂ | (1 - ‖β‖ ^ 2) * ‖u‖ ^ 2 - 2 * (β * u).re = 1} := by
  ext u
  constructor
  · rintro ⟨w, hw, rfl⟩
    apply (norm_eq_norm_one_add_iff β (mobius β w)).mp
    have hd := mobius_denominator_ne_zero hβ hw.le
    have he : mobius β w = w * (1 + β * mobius β w) := by
      have hcancel : mobius β w * (1 - β * w) = w := by
        exact div_mul_cancel₀ w hd
      linear_combination hcancel
    calc
      ‖mobius β w‖ = ‖w * (1 + β * mobius β w)‖ := congrArg norm he
      _ = ‖1 + β * mobius β w‖ := by rw [norm_mul, hw, one_mul]
  · intro h
    have he := (norm_eq_norm_one_add_iff β u).mpr h
    have hd : 1 + β * u ≠ 0 := by
      intro hz
      have hu : u = 0 := norm_eq_zero.mp (by simpa [hz] using he)
      simp [hu] at hz
    refine ⟨mobius (-β) u, ?_, ?_⟩
    · dsimp [mobius]
      rw [neg_mul, sub_neg_eq_add, norm_div, he, div_self (norm_ne_zero_iff.mpr hd)]
    · simpa using mobius_inverse (β := -β) (w := u) (by simpa using hd)

theorem limiting_circle_eq_line {β : ℂ} (hβ : ‖β‖ = 1) :
    {u : ℂ | (1 - ‖β‖ ^ 2) * ‖u‖ ^ 2 - 2 * (β * u).re = 1} =
      {u : ℂ | (β * u).re = -(1 / 2 : ℝ)} := by
  ext u
  simp only [Set.mem_ofPred_eq, hβ, one_pow, sub_self, zero_mul, zero_sub]
  constructor <;> intro h <;> linarith

end EHP
end

-- ==== EHP.Deformation.LocalLift



section

open Polynomial Metric Filter
open scoped Topology

namespace EHP

theorem riccati_solution_eq_mobius (f : ℂ → ℂ) (w : ℂ) (r : ℝ) (hr : 0 < r)
    (hf : ∀ β ∈ ball (0 : ℂ) r, HasDerivAt f (f β ^ 2) β)
    (hf0 : f 0 = w) (hpole : ∀ β ∈ ball (0 : ℂ) r, 1 - β * w ≠ 0) :
    Set.EqOn f (fun β => mobius β w) (ball (0 : ℂ) r) := by
  apply holomorphic_ode_unique (fun u : ℂ => u ^ 2) w (analyticAt_id.pow 2)
    f (fun β => mobius β w) (ball (0 : ℂ) r) isOpen_ball
    (convex_ball (0 : ℂ) r).isPreconnected (mem_ball_self hr) hf
  · intro β hβ
    exact mobius_parameter_hasDerivAt (hpole β hβ)
  · exact hf0
  · simp [mobius]

theorem mobius_denominator_ne_zero_of_norm_lt (β w : ℂ)
    (hβ : ‖β‖ < 1 / (‖w‖ + 1)) : 1 - β * w ≠ 0 := by
  have H := (lt_div_iff₀ (by positivity : 0 < ‖w‖ + 1)).mp hβ
  have hnorm : ‖β * w‖ < 1 := by
    rw [norm_mul]
    nlinarith [norm_nonneg β]
  intro he
  have hm : β * w = 1 := (sub_eq_zero.mp he).symm
  rw [hm, norm_one] at hnorm
  exact lt_irrefl _ hnorm

/-- A genuine local lift of the Mobius flow, separately at every initial
source point. The statement deliberately distinguishes this from a flow
on a uniform neighborhood of the entire lemniscate. -/
theorem exists_local_mobius_lift (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p) :
    ∃ r > (0 : ℝ), ∃ F : ℂ → ℂ[X], F 0 = p ∧
      (∀ β ∈ ball (0 : ℂ) r, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β)) ∧
      (∀ j β, β ∈ ball (0 : ℂ) r → HasDerivAt (fun t => (F t).coeff j)
        ((deformationRemainder (F β)).coeff j) β) ∧
      ∀ z : ℂ, ∃ ρ > (0 : ℝ), ρ ≤ r ∧ ∃ φ : ℂ → ℂ, φ 0 = z ∧
        (∀ β ∈ ball (0 : ℂ) ρ, HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β) ∧
        (∀ β ∈ ball (0 : ℂ) ρ, (F β).eval (φ β) = mobius β (p.eval z)) := by
  obtain ⟨r, hr, F, hF0, hF, hder⟩ := exists_local_polynomial_flow n hn (X ^ 2) p hp hd hc
  refine ⟨r, hr, F, hF0, hF, ?_, ?_⟩
  · simpa only [targetRemainder, pow_comp, X_comp, deformationRemainder] using hder
  · intro z
    obtain ⟨s, hs, hsr, φ, hφ0, hφ⟩ := exists_local_source_trajectory n hn (X ^ 2) F r hr
      (fun β hβ => ⟨(hF β hβ).1, (hF β hβ).2.1⟩) hder z
    let ρ : ℝ := min s (1 / (‖p.eval z‖ + 1))
    have hρ : 0 < ρ := by dsimp [ρ]; positivity
    have hρs : ρ ≤ s := min_le_left _ _
    have hρr : ρ ≤ r := hρs.trans hsr
    have heval (β : ℂ) (hβ : β ∈ ball (0 : ℂ) ρ) :
        HasDerivAt (fun t => (F t).eval (φ t)) ((F β).eval (φ β) ^ 2) β := by
      have hb : β ∈ ball (0 : ℂ) r := ball_subset_ball hρr hβ
      have hdeg : ∀ᶠ t in 𝓝 β, (F t).natDegree = n :=
        Filter.mem_of_superset (isOpen_ball.mem_nhds hb) (fun t ht => (hF t ht).2.1)
      simpa only [eval_pow, eval_X] using polynomial_source_flow_eval F φ (X ^ 2) β n hn
        hdeg (fun j => hder j β hb) (hφ β (ball_subset_ball hρs hβ))
    refine ⟨ρ, hρ, hρr, φ, hφ0, ?_, ?_⟩
    · intro β hβ
      simpa only [pow_comp, X_comp, deformationQuotient] using
        hφ β (ball_subset_ball hρs hβ)
    · apply riccati_solution_eq_mobius (fun t => (F t).eval (φ t)) (p.eval z) ρ hρ heval
      · simp only [hF0, hφ0]
      · intro β hβ
        apply mobius_denominator_ne_zero_of_norm_lt
        have H : ‖β‖ < ρ := by simpa using hβ
        exact H.trans_le (min_le_right _ _)

end EHP
end

-- ==== EHP.Deformation.LinearODE



section

namespace EHP

theorem holomorphic_linear_ode_zero (A f : ℂ → ℂ) (U : Set ℂ)
    (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hA : AnalyticAt ℂ A 0)
    (hf : ∀ z ∈ U, HasDerivAt f (A z * f z) z) (hf0 : f 0 = 0) :
    ∀ z ∈ U, f z = 0 := by
  let V : ℂ × ℂ → ℂ × ℂ := fun x => (1, A x.1 * x.2)
  have hV : AnalyticAt ℂ V (0, 0) := by
    have hAfst : AnalyticAt ℂ (fun x : ℂ × ℂ => A x.1) (0, 0) :=
      hA.comp_of_eq ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt (0, 0)) rfl
    exact analyticAt_const.prod (hAfst.mul
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt (0, 0)))
  have H := holomorphic_ode_unique V (0, 0) hV
    (fun z : ℂ => (z, f z)) (fun z : ℂ => (z, 0)) U hU hUc h0
    (fun z hz => (hasDerivAt_id z).prodMk (hf z hz))
    (fun z _ => by simpa only [V, mul_zero] using!
      (hasDerivAt_id z).prodMk (hasDerivAt_const z (0 : ℂ)))
    (by simp only [hf0]) rfl
  intro z hz
  exact congrArg Prod.snd (H hz)

end EHP
end

-- ==== EHP.Deformation.CriticalTrajectory



section

open Polynomial Filter
open scoped Topology

namespace EHP

theorem target_division_derivative (G p : ℂ[X]) :
    (targetRemainder G p).derivative + p.derivative.derivative * (G.comp p / p.derivative) =
      (G.derivative.comp p - (G.comp p / p.derivative).derivative) * p.derivative := by
  have H := congrArg Polynomial.derivative (EuclideanDomain.div_add_mod (G.comp p) p.derivative)
  simp only [derivative_add, derivative_mul, derivative_comp] at H
  dsimp only [targetRemainder]
  linear_combination H

theorem analytic_targetQuotient_derivative_eval (n : ℕ) (hn : 0 < n) (G : ℂ[X]) :
    AnalyticOnNhd ℂ
      (fun x : (Fin n → ℂ) × ℂ =>
        (G.comp (monicFromCoefficients n x.1) /
          (monicFromCoefficients n x.1).derivative).derivative.eval x.2) Set.univ := by
  have H := analytic_universal_eval n (universalTargetQuotient n G).derivative
  simpa only [← derivative_map, universalTargetQuotient_specialize n hn G] using H

theorem polynomial_derivative_source_flow (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (φ : ℂ → ℂ) (G : ℂ[X]) (β : ℂ)
    (hdegree : ∀ᶠ t in 𝓝 β, (F t).natDegree = n)
    (hF : ∀ j, HasDerivAt (fun t => (F t).coeff j)
      ((targetRemainder G (F β)).coeff j) β)
    (hφ : HasDerivAt φ ((G.comp (F β) / (F β).derivative).eval (φ β)) β) :
    HasDerivAt (fun t => (F t).derivative.eval (φ t))
      ((G.derivative.eval ((F β).eval (φ β)) -
        (G.comp (F β) / (F β).derivative).derivative.eval (φ β)) *
        (F β).derivative.eval (φ β)) β := by
  have hd : (F β).natDegree = n := hdegree.self_of_nhds
  have hR : (targetRemainder G (F β)).derivative.natDegree < n + 1 := by
    have H := targetRemainder_natDegree_lt G (F β) (by omega)
    have H' := natDegree_derivative_le (targetRemainder G (F β))
    omega
  have hFd (j : ℕ) : HasDerivAt (fun t => (F t).derivative.coeff j)
      ((targetRemainder G (F β)).derivative.coeff j) β := by
    simpa only [coeff_derivative, Nat.cast_add, Nat.cast_one] using!
      (hF (j + 1)).mul_const ((j + 1 : ℕ) : ℂ)
  have H := polynomial_family_eval_hasDerivAt (fun t => (F t).derivative)
    (targetRemainder G (F β)).derivative φ _ β (n + 1)
    (hdegree.mono (fun t ht => by rw [natDegree_derivative, ht]; omega))
    hR (fun j _ => hFd j) hφ
  convert H using 1
  have he := congrArg (fun p : ℂ[X] => p.eval (φ β)) (target_division_derivative G (F β))
  simpa only [eval_add, eval_mul, eval_sub, eval_comp] using he.symm

theorem critical_point_along_source_trajectory (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (φ : ℂ → ℂ) (G : ℂ[X]) (U : Set ℂ)
    (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((targetRemainder G (F β)).coeff j) β)
    (hφ : ∀ β ∈ U, HasDerivAt φ ((G.comp (F β) / (F β).derivative).eval (φ β)) β)
    (hcrit : IsCriticalPoint (F 0) (φ 0)) :
    ∀ β ∈ U, IsCriticalPoint (F β) (φ β) := by
  let a : ℂ → Fin n → ℂ := fun β => Polynomial.toFn n (F β)
  have haeq (β : ℂ) (hβ : β ∈ U) : monicFromCoefficients n (a β) = F β :=
    monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2
  have ha : AnalyticOnNhd ℂ a U := by
    apply AnalyticOnNhd.pi
    intro j
    exact (show DifferentiableOn ℂ (fun t => a t j) U from
      fun β hβ => (hder j β hβ).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  have hφa : AnalyticOnNhd ℂ φ U :=
    (show DifferentiableOn ℂ φ U from
      fun β hβ => (hφ β hβ).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  have heval : AnalyticOnNhd ℂ (fun β => (F β).eval (φ β)) U := by
    have H := (analytic_universal_eval n (universalMonic n)).comp (ha.prod hφa)
      (Set.mapsTo_univ _ _)
    simp only [universalMonic_specialize] at H
    apply AnalyticOnNhd.congr hU H
    intro β hβ
    change (monicFromCoefficients n (a β)).eval (φ β) = (F β).eval (φ β)
    rw [haeq β hβ]
  have hQ : AnalyticOnNhd ℂ
      (fun β => (G.comp (F β) / (F β).derivative).derivative.eval (φ β)) U := by
    have H := (analytic_targetQuotient_derivative_eval n (by omega) G).comp
      (ha.prod hφa) (Set.mapsTo_univ _ _)
    apply AnalyticOnNhd.congr hU H
    intro β hβ
    change (G.comp (monicFromCoefficients n (a β)) /
      (monicFromCoefficients n (a β)).derivative).derivative.eval (φ β) = _
    rw [haeq β hβ]
  have hA : AnalyticAt ℂ
      (fun β => G.derivative.eval ((F β).eval (φ β)) -
        (G.comp (F β) / (F β).derivative).derivative.eval (φ β)) 0 :=
    (((AnalyticOnNhd.eval_polynomial G.derivative).comp heval
      (Set.mapsTo_univ _ _)).sub hQ) 0 h0
  change ∀ β ∈ U, (F β).derivative.eval (φ β) = 0
  apply holomorphic_linear_ode_zero _ (fun β => (F β).derivative.eval (φ β))
    U hU hUc h0 hA _ hcrit
  intro β hβ
  exact polynomial_derivative_source_flow n hn F φ G β
    (Filter.mem_of_superset (hU.mem_nhds hβ) (fun t ht => (hF t ht).2))
    (fun j => hder j β hβ) (hφ β hβ)

end EHP
end

-- ==== EHP.Deformation.JetAlgebra



section

open Polynomial

namespace EHP

theorem polynomial_iterate_derivative_add (m : ℕ) (p q : ℂ[X]) :
    Polynomial.derivative^[m] (p + q) =
      Polynomial.derivative^[m] p + Polynomial.derivative^[m] q := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [Function.iterate_succ_apply', ih, derivative_add]

theorem iterate_derivative_mul_eval_two (p q : ℂ[X]) (z : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (hp : ∀ j < m - 1, (Polynomial.derivative^[j] p).eval z = 0) :
    (Polynomial.derivative^[m] (p * q)).eval z =
      (Polynomial.derivative^[m] p).eval z * q.eval z +
        (m : ℂ) * (Polynomial.derivative^[m - 1] p).eval z * q.derivative.eval z := by
  classical
  rw [iterate_derivative_mul]
  simp only [eval_finsetSum, eval_smul, eval_mul, nsmul_eq_mul, eval_natCast]
  have hs : ({0, 1} : Finset ℕ) ⊆ Finset.range (m + 1) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> simp only [Finset.mem_range] <;> omega
  rw [← Finset.sum_subset hs]
  · simp [Function.iterate_zero_apply, Function.iterate_one, mul_assoc]
  · intro j hj hnot
    have hjm : j ≤ m := by simpa using hj
    have hj2 : 2 ≤ j := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      omega
    rw [hp (m - j) (by omega)]
    simp

theorem iterate_derivative_sq_eval (p : ℂ[X]) (z : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (hp : ∀ j, 1 ≤ j → j < m → (Polynomial.derivative^[j] p).eval z = 0) :
    (Polynomial.derivative^[m] (p ^ 2)).eval z =
      2 * p.eval z * (Polynomial.derivative^[m] p).eval z := by
  classical
  rw [pow_two, iterate_derivative_mul]
  simp only [eval_finsetSum, eval_smul, eval_mul, nsmul_eq_mul, eval_natCast]
  have hs : ({0, m} : Finset ℕ) ⊆ Finset.range (m + 1) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> simp
  rw [← Finset.sum_subset hs]
  · simp only [Finset.sum_pair (by omega : (0 : ℕ) ≠ m), Nat.choose_zero_right,
      Nat.sub_zero, Function.iterate_zero_apply, Nat.cast_one, one_mul,
      Nat.choose_self, Nat.sub_self, eval_one]
    ring
  · intro j hj hnot
    have hjm : j ≤ m := by simpa using hj
    have hj0 : j ≠ 0 := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact hnot.1
    have hjne : j ≠ m := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact hnot.2
    rw [hp j (by omega) (by omega)]
    simp

theorem deformation_jet_algebra (p : ℂ[X]) (z : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (hp : ∀ j, 1 ≤ j → j < m → (Polynomial.derivative^[j] p).eval z = 0) :
    (Polynomial.derivative^[m] (deformationRemainder p)).eval z +
        (Polynomial.derivative^[m + 1] p).eval z * (deformationQuotient p).eval z =
      (2 * p.eval z - (m : ℂ) * (deformationQuotient p).derivative.eval z) *
        (Polynomial.derivative^[m] p).eval z := by
  have H := congrArg (fun q : ℂ[X] => (Polynomial.derivative^[m] q).eval z)
    (deformation_division p)
  rw [polynomial_iterate_derivative_add, eval_add,
    iterate_derivative_sq_eval p z m hm hp,
    iterate_derivative_mul_eval_two p.derivative (deformationQuotient p) z m hm] at H
  · have he (j : ℕ) : Polynomial.derivative^[j] p.derivative =
        Polynomial.derivative^[j + 1] p := (Function.iterate_succ_apply _ j p).symm
    rw [he m, he (m - 1), Nat.sub_add_cancel hm] at H
    linear_combination -H
  · intro j hj
    have he : Polynomial.derivative^[j] p.derivative =
        Polynomial.derivative^[j + 1] p := (Function.iterate_succ_apply _ j p).symm
    rw [he]
    exact hp (j + 1) (by omega) (by omega)

end EHP
end

-- ==== EHP.Deformation.JetTrajectory



section

open Polynomial Filter
open scoped Topology

namespace EHP

theorem polynomial_family_jet_hasDerivAt (F : ℂ → ℂ[X]) (R : ℂ[X])
    (φ : ℂ → ℂ) (φ' β : ℂ) (N m : ℕ)
    (hN : ∀ᶠ t in 𝓝 β, (F t).natDegree < N) (hR : R.natDegree < N)
    (hF : ∀ j, HasDerivAt (fun t => (F t).coeff j) (R.coeff j) β)
    (hφ : HasDerivAt φ φ' β) :
    HasDerivAt (fun t => (Polynomial.derivative^[m] (F t)).eval (φ t))
      ((Polynomial.derivative^[m] R).eval (φ β) +
        (Polynomial.derivative^[m + 1] (F β)).eval (φ β) * φ') β := by
  have hN' : ∀ᶠ t in 𝓝 β, (Polynomial.derivative^[m] (F t)).natDegree < N := by
    filter_upwards [hN] with t ht
    exact (natDegree_iterate_derivative (F t) m).trans_lt ((Nat.sub_le _ _).trans_lt ht)
  have hR' : (Polynomial.derivative^[m] R).natDegree < N :=
    (natDegree_iterate_derivative R m).trans_lt ((Nat.sub_le _ _).trans_lt hR)
  have hcoeff (j : ℕ) : HasDerivAt
      (fun t => (Polynomial.derivative^[m] (F t)).coeff j)
      ((Polynomial.derivative^[m] R).coeff j) β := by
    simpa only [coeff_iterate_derivative, nsmul_eq_mul] using!
      (hF (j + m)).const_mul ((j + m).descFactorial m : ℂ)
  have H := polynomial_family_eval_hasDerivAt (fun t => Polynomial.derivative^[m] (F t))
    (Polynomial.derivative^[m] R) φ φ' β N hN' hR' (fun j _ => hcoeff j) hφ
  simpa only [Function.iterate_succ_apply'] using H

theorem deformation_jet_hasDerivAt (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (φ : ℂ → ℂ) (β : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (hdegree : ∀ᶠ t in 𝓝 β, (F t).natDegree = n)
    (hF : ∀ j, HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hφ : HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β)
    (hlower : ∀ j, 1 ≤ j → j < m →
      (Polynomial.derivative^[j] (F β)).eval (φ β) = 0) :
    HasDerivAt (fun t => (Polynomial.derivative^[m] (F t)).eval (φ t))
      ((2 * (F β).eval (φ β) - (m : ℂ) * (deformationQuotient (F β)).derivative.eval (φ β)) *
        (Polynomial.derivative^[m] (F β)).eval (φ β)) β := by
  have hd : (F β).natDegree = n := hdegree.self_of_nhds
  have hR : (deformationRemainder (F β)).natDegree < n + 1 := by
    have H := deformationRemainder_natDegree_lt (F β) (by omega)
    omega
  have H := polynomial_family_jet_hasDerivAt F (deformationRemainder (F β)) φ _ β (n + 1) m
    (hdegree.mono (fun t ht => by omega)) hR hF hφ
  rwa [deformation_jet_algebra (F β) (φ β) m hm hlower] at H

theorem critical_jets_along_source_trajectory (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (φ : ℂ → ℂ) (U : Set ℂ)
    (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hφ : ∀ β ∈ U, HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β)
    (M : ℕ) (hinit : ∀ j, 1 ≤ j → j ≤ M →
      (Polynomial.derivative^[j] (F 0)).eval (φ 0) = 0) :
    ∀ m, 1 ≤ m → m ≤ M → ∀ β ∈ U,
      (Polynomial.derivative^[m] (F β)).eval (φ β) = 0 := by
  let a : ℂ → Fin n → ℂ := fun β => Polynomial.toFn n (F β)
  have haeq (β : ℂ) (hβ : β ∈ U) : monicFromCoefficients n (a β) = F β :=
    monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2
  have ha : AnalyticOnNhd ℂ a U := by
    apply AnalyticOnNhd.pi
    intro j
    exact (show DifferentiableOn ℂ (fun t => a t j) U from
      fun β hβ => (hder j β hβ).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  have hφa : AnalyticOnNhd ℂ φ U :=
    (show DifferentiableOn ℂ φ U from
      fun β hβ => (hφ β hβ).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  have heval : AnalyticOnNhd ℂ (fun β => (F β).eval (φ β)) U := by
    have H := (analytic_universal_eval n (universalMonic n)).comp (ha.prod hφa)
      (Set.mapsTo_univ _ _)
    simp only [universalMonic_specialize] at H
    apply AnalyticOnNhd.congr hU H
    intro β hβ
    change (monicFromCoefficients n (a β)).eval (φ β) = (F β).eval (φ β)
    rw [haeq β hβ]
  have hQ : AnalyticOnNhd ℂ
      (fun β => (deformationQuotient (F β)).derivative.eval (φ β)) U := by
    have H := (analytic_targetQuotient_derivative_eval n (by omega) (X ^ 2)).comp
      (ha.prod hφa) (Set.mapsTo_univ _ _)
    apply AnalyticOnNhd.congr hU H
    intro β hβ
    change ((X ^ 2).comp (monicFromCoefficients n (a β)) /
      (monicFromCoefficients n (a β)).derivative).derivative.eval (φ β) = _
    simp only [haeq β hβ, pow_comp, X_comp, deformationQuotient]
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm hMm
    have hA : AnalyticAt ℂ
        (fun β => 2 * (F β).eval (φ β) -
          (m : ℂ) * (deformationQuotient (F β)).derivative.eval (φ β)) 0 :=
      ((analyticOnNhd_const.mul heval).sub (analyticOnNhd_const.mul hQ)) 0 h0
    apply holomorphic_linear_ode_zero _ _ U hU hUc h0 hA _ (hinit m hm hMm)
    intro β hβ
    exact deformation_jet_hasDerivAt n hn F φ β m hm
      (Filter.mem_of_superset (hU.mem_nhds hβ) (fun t ht => (hF t ht).2))
      (fun j => hder j β hβ) (hφ β hβ)
      (fun j hj hjm => ih j hjm hj (by omega) β hβ)

end EHP
end

-- ==== EHP.Deformation.CriticalMultiplicity



section

open Polynomial

namespace EHP

theorem critical_multiplicity_along_source_trajectory (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (φ : ℂ → ℂ) (U : Set ℂ)
    (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hφ : ∀ β ∈ U, HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β) :
    ∀ β ∈ U, (F 0).derivative.rootMultiplicity (φ 0) ≤
      (F β).derivative.rootMultiplicity (φ β) := by
  let M := (F 0).derivative.rootMultiplicity (φ 0)
  have hinit (j : ℕ) (hj : 1 ≤ j) (hjM : j ≤ M) :
      (Polynomial.derivative^[j] (F 0)).eval (φ 0) = 0 := by
    have H := isRoot_iterate_derivative_of_lt_rootMultiplicity
      (p := (F 0).derivative) (t := φ 0) (n := j - 1) (by dsimp [M] at hjM; omega)
    change (Polynomial.derivative^[j - 1] (F 0).derivative).eval (φ 0) = 0 at H
    rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hj] at H
    exact H
  have H := critical_jets_along_source_trajectory n hn F φ U hU hUc h0 hF hder hφ M hinit
  intro β hβ
  by_cases hM : M = 0
  · change M ≤ _
    simp only [hM, Nat.zero_le]
  · have hneq : (F β).derivative ≠ 0 := derivative_ne_zero.mpr (by
      rw [(hF β hβ).2]
      omega)
    have Hmult := lt_rootMultiplicity_of_isRoot_iterate_derivative
      (p := (F β).derivative) (t := φ β) (n := M - 1) hneq (fun j hj => by
        change (Polynomial.derivative^[j] (F β).derivative).eval (φ β) = 0
        rw [← Function.iterate_succ_apply]
        exact H (j + 1) (by omega) (by omega) β hβ)
    change M ≤ _
    omega

end EHP
end

-- ==== EHP.Deformation.CriticalValuesFlow



section

open Polynomial Metric Filter
open scoped Topology

namespace EHP

theorem roots_map_of_multiplicity_bounds (p q : ℂ[X]) (f : ℂ → ℂ)
    (hd : p.natDegree = q.natDegree)
    (hinj : Set.InjOn f {z | z ∈ p.roots})
    (hm : ∀ z ∈ p.roots, p.rootMultiplicity z ≤ q.rootMultiplicity (f z)) :
    p.roots.map f = q.roots := by
  classical
  apply Multiset.eq_of_le_of_card_le
  · apply Multiset.le_iff_count.mpr
    intro w
    by_cases hw : w ∈ p.roots.map f
    · obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hw
      rw [Multiset.count_map_eq_count f p.roots hinj z hz, count_roots, count_roots]
      exact hm z hz
    · simp only [Multiset.count_eq_zero_of_notMem hw, Nat.zero_le]
  · rw [Multiset.card_map, ← (IsAlgClosed.splits p).natDegree_eq_card_roots,
      ← (IsAlgClosed.splits q).natDegree_eq_card_roots, hd]

theorem finite_trajectories_eventually_injective (S : Finset ℂ) (φ : ℂ → ℂ → ℂ)
    (hinit : ∀ z ∈ S, φ z 0 = z) (hcont : ∀ z ∈ S, ContinuousAt (φ z) 0) :
    ∀ᶠ β in 𝓝 (0 : ℂ), Set.InjOn (fun z => φ z β) (S : Set ℂ) := by
  classical
  have H : ∀ᶠ β in 𝓝 (0 : ℂ), ∀ z ∈ S, ∀ w ∈ S, φ z β = φ w β → z = w := by
    apply (eventually_all_finset S).mpr
    intro z hz
    apply (eventually_all_finset S).mpr
    intro w hw
    by_cases hzw : z = w
    · exact Eventually.of_forall (fun _ _ => hzw)
    · have Hne := ((hcont z hz).ne_iff_eventually_ne (hcont w hw)).mp
        (by simpa only [hinit z hz, hinit w hw] using hzw)
      filter_upwards [Hne] with β hβ
      exact fun h => False.elim (hβ h)
  exact H

/-- The local flow transports the complete multiset of critical values.
The proof retains repeated critical points, using jet preservation and
the fixed degree of the derivative. -/
theorem exists_local_mobius_critical_values (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p) :
    ∃ r > (0 : ℝ), ∃ F : ℂ → ℂ[X], F 0 = p ∧
      (∀ β ∈ ball (0 : ℂ) r, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β)) ∧
      (∀ j β, β ∈ ball (0 : ℂ) r → HasDerivAt (fun t => (F t).coeff j)
        ((deformationRemainder (F β)).coeff j) β) ∧
      ∀ᶠ β in 𝓝 (0 : ℂ),
        (F β).derivative.roots.map (F β).eval =
          p.derivative.roots.map (fun z => mobius β (p.eval z)) := by
  classical
  obtain ⟨r, hr, F, hF0, hF, hder, hsource⟩ := exists_local_mobius_lift n hn p hp hd hc
  choose ρ hρ hρr φ hφ0 hφ hcomp using hsource
  let S := p.derivative.roots.toFinset
  have hcont (z : ℂ) : ContinuousAt (φ z) 0 := (hφ z 0 (mem_ball_self (hρ z))).continuousAt
  have hinj := finite_trajectories_eventually_injective S φ
    (fun z _ => hφ0 z) (fun z _ => hcont z)
  have hballs : ∀ᶠ β in 𝓝 (0 : ℂ), ∀ z ∈ S, β ∈ ball (0 : ℂ) (ρ z) :=
    (eventually_all_finset S).mpr (fun z _ => ball_mem_nhds (0 : ℂ) (hρ z))
  refine ⟨r, hr, F, hF0, hF, hder, ?_⟩
  filter_upwards [hinj, hballs, ball_mem_nhds (0 : ℂ) hr] with β hinjβ hballsβ hβ
  have hm (z : ℂ) (hz : z ∈ p.derivative.roots) :
      p.derivative.rootMultiplicity z ≤ (F β).derivative.rootMultiplicity (φ z β) := by
    have H := critical_multiplicity_along_source_trajectory n hn F (φ z)
      (ball (0 : ℂ) (ρ z)) isOpen_ball (convex_ball (0 : ℂ) (ρ z)).isPreconnected
      (mem_ball_self (hρ z))
      (fun t ht => ⟨(hF t (ball_subset_ball (hρr z) ht)).1,
        (hF t (ball_subset_ball (hρr z) ht)).2.1⟩)
      (fun j t ht => hder j t (ball_subset_ball (hρr z) ht)) (hφ z)
      β (hballsβ z (by simpa [S] using hz))
    simpa only [hF0, hφ0 z] using H
  have hmap := roots_map_of_multiplicity_bounds p.derivative (F β).derivative
    (fun z => φ z β) (by rw [natDegree_derivative, natDegree_derivative, hd, (hF β hβ).2.1])
    (fun x hx y hy hxy => hinjβ (by simpa [S] using hx) (by simpa [S] using hy) hxy) hm
  rw [← hmap, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro z hz
  exact hcomp z β (hballsβ z (by simpa [S] using hz))

end EHP
end

-- ==== EHP.Deformation.CriticalResultant



section

open Polynomial

namespace EHP

def universalCriticalResultant (n : ℕ) (w : ℂ) : MvPolynomial (Fin n) ℂ :=
  Polynomial.resultant (universalNormalizedDerivative n)
    (universalMonic n - C (MvPolynomial.C w)) (n - 1) n

def criticalResultant (n : ℕ) (p : ℂ[X]) (w : ℂ) : ℂ :=
  Polynomial.resultant (C (n : ℂ)⁻¹ * p.derivative) (p - C w) (n - 1) n

theorem universalCriticalResultant_specialize (n : ℕ) (a : Fin n → ℂ) (w : ℂ) :
    MvPolynomial.eval a (universalCriticalResultant n w) =
      criticalResultant n (monicFromCoefficients n a) w := by
  have h₁ := universalNormalizedDerivative_specialize n a
  have h₂ : (universalMonic n - C (MvPolynomial.C w)).map (MvPolynomial.eval a) =
      monicFromCoefficients n a - C w := by
    rw [Polynomial.map_sub, universalMonic_specialize, Polynomial.map_C, MvPolynomial.eval_C]
  exact (resultant_map_map (universalNormalizedDerivative n)
    (universalMonic n - C (MvPolynomial.C w)) (n - 1) n (MvPolynomial.eval a)).symm.trans
      (congrArg₂ (fun f g : ℂ[X] => Polynomial.resultant f g (n - 1) n) h₁ h₂)

theorem analytic_criticalResultant (n : ℕ) (w : ℂ) :
    AnalyticOnNhd ℂ (fun a : Fin n → ℂ => criticalResultant n (monicFromCoefficients n a) w)
      Set.univ := by
  simpa only [universalCriticalResultant_specialize] using
    AnalyticOnNhd.eval_mvPolynomial (universalCriticalResultant n w)

theorem criticalResultant_eq_product (n : ℕ) (hn : 1 ≤ n) (p : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) (w : ℂ) :
    criticalResultant n p w =
      (p.derivative.roots.map (fun z => p.eval z - w)).prod := by
  have hn0 : 0 < p.natDegree := by omega
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnorm : C (n : ℂ)⁻¹ * p.derivative = normalizedDerivative p := by
    simp only [normalizedDerivative, hd]
  have hdegree : (p - C w).natDegree ≤ n := by
    simpa only [hd, natDegree_C, Nat.max_zero] using natDegree_sub_le p (C w)
  have H := resultant_eq_prod_eval (normalizedDerivative p) (p - C w) n hdegree
    (IsAlgClosed.splits _)
  rw [normalizedDerivative_natDegree p hn0, hd,
    (normalizedDerivative_monic p hp hn0).leadingCoeff, one_pow, one_mul] at H
  change Polynomial.resultant (C (n : ℂ)⁻¹ * p.derivative) (p - C w) (n - 1) n = _
  rw [hnorm, H]
  simp only [normalizedDerivative, hd, roots_C_mul _ (inv_ne_zero hnc),
    eval_sub, eval_C]

theorem criticalResultant_eq_zero_of_critical (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) (z : ℂ) (hz : IsCriticalPoint p z) :
    criticalResultant n p (p.eval z) = 0 := by
  rw [criticalResultant_eq_product n (by omega) p hp hd]
  apply Multiset.prod_eq_zero
  apply Multiset.mem_map.mpr
  exact ⟨z, (mem_roots (derivative_ne_zero.mpr (by omega))).mpr hz, sub_self _⟩

end EHP
end

-- ==== EHP.Deformation.FlowUniqueness



section

open Polynomial

namespace EHP

theorem polynomial_flows_unique (n : ℕ) (hn : 1 ≤ n) (G : ℂ[X])
    (F H : ℂ → ℂ[X]) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hH : ∀ β ∈ U, (H β).Monic ∧ (H β).natDegree = n)
    (hdF : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((targetRemainder G (F β)).coeff j) β)
    (hdH : ∀ j β, β ∈ U → HasDerivAt (fun t => (H t).coeff j)
      ((targetRemainder G (H β)).coeff j) β)
    (hinit : F 0 = H 0) : Set.EqOn F H U := by
  let a : ℂ → Fin n → ℂ := fun β => Polynomial.toFn n (F β)
  let b : ℂ → Fin n → ℂ := fun β => Polynomial.toFn n (H β)
  have haeq (β : ℂ) (hβ : β ∈ U) : monicFromCoefficients n (a β) = F β :=
    monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2
  have hbeq (β : ℂ) (hβ : β ∈ U) : monicFromCoefficients n (b β) = H β :=
    monicFromCoefficients_toFn_of_degree (H β) n (hH β hβ).1 (hH β hβ).2
  have ha (β : ℂ) (hβ : β ∈ U) : HasDerivAt a (targetVectorField n G (a β)) β := by
    apply hasDerivAt_pi.mpr
    intro j
    simpa only [targetVectorField, haeq β hβ] using! hdF j β hβ
  have hb (β : ℂ) (hβ : β ∈ U) : HasDerivAt b (targetVectorField n G (b β)) β := by
    apply hasDerivAt_pi.mpr
    intro j
    simpa only [targetVectorField, hbeq β hβ] using! hdH j β hβ
  have hba : b 0 = a 0 := by simp only [a, b, hinit]
  have heq := holomorphic_ode_unique (targetVectorField n G) (a 0)
    (analytic_targetVectorField n (by omega) G (a 0) (Set.mem_univ _))
    a b U hU hUc h0 ha hb rfl hba
  intro β hβ
  rw [← haeq β hβ, ← hbeq β hβ, heq hβ]

end EHP
end

-- ==== EHP.Deformation.CriticalPropagation



section

open Polynomial Metric Filter
open scoped Topology

namespace EHP

theorem analytic_multiset_product (s : Multiset ℂ) (f : ℂ → ℂ → ℂ) (U : Set ℂ)
    (hf : ∀ z ∈ s, AnalyticOnNhd ℂ (f z) U) :
    AnalyticOnNhd ℂ (fun β => (s.map (fun z => f z β)).prod) U := by
  induction s using Multiset.induction_on with
  | empty => simpa only [Multiset.map_zero, Multiset.prod_zero] using
      (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : ℂ => (1 : ℂ)) U)
  | @cons z s ih =>
    have hz := hf z (Multiset.mem_cons_self _ _)
    have hs := ih (fun w hw => hf w (Multiset.mem_cons_of_mem hw))
    simpa only [Multiset.map_cons, Multiset.prod_cons] using! hz.mul hs

theorem mobius_flow_local_critical_values (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (U : Set ℂ) (hU : IsOpen U) (h0 : 0 ∈ U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hcenter : IsCentered (F 0))
    (hder : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β) :
    ∀ᶠ β in 𝓝 (0 : ℂ), (F β).derivative.roots.map (F β).eval =
      (F 0).derivative.roots.map (fun z => mobius β ((F 0).eval z)) := by
  obtain ⟨r, hr, H, hH0, hH, hdH, hcv⟩ := exists_local_mobius_critical_values n hn
    (F 0) (hF 0 h0).1 (hF 0 h0).2 hcenter
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0)
  let ρ : ℝ := min r ε
  have hρ : 0 < ρ := lt_min hr hε
  have hsubr : ball (0 : ℂ) ρ ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
  have hsubU : ball (0 : ℂ) ρ ⊆ U := (ball_subset_ball (min_le_right _ _)).trans hεU
  have heq := polynomial_flows_unique n (by omega) (X ^ 2) F H
    (ball (0 : ℂ) ρ) isOpen_ball (convex_ball (0 : ℂ) ρ).isPreconnected (mem_ball_self hρ)
    (fun β hβ => hF β (hsubU hβ))
    (fun β hβ => ⟨(hH β (hsubr hβ)).1, (hH β (hsubr hβ)).2.1⟩)
    (fun j β hβ => by
      simpa only [targetRemainder, pow_comp, X_comp, deformationRemainder]
        using (hder j β (hsubU hβ)))
    (fun j β hβ => by
      simpa only [targetRemainder, pow_comp, X_comp, deformationRemainder]
        using (hdH j β (hsubr hβ))) hH0.symm
  filter_upwards [hcv, ball_mem_nhds (0 : ℂ) hρ] with β hcvβ hβ
  rw [heq hβ]
  exact hcvβ

/-- Resultants extend the critical-value identity from the initial germ
to every point in a connected domain on which no original critical value
is sent to infinity. -/
theorem mobius_flow_critical_resultant (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hcenter : IsCentered (F 0))
    (hder : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hpole : ∀ β ∈ U, ∀ z ∈ (F 0).derivative.roots, 1 - β * (F 0).eval z ≠ 0)
    (w : ℂ) :
    ∀ β ∈ U, criticalResultant n (F β) w =
      ((F 0).derivative.roots.map (fun z => mobius β ((F 0).eval z) - w)).prod := by
  let a : ℂ → Fin n → ℂ := fun β => Polynomial.toFn n (F β)
  have haeq (β : ℂ) (hβ : β ∈ U) : monicFromCoefficients n (a β) = F β :=
    monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2
  have ha : AnalyticOnNhd ℂ a U := by
    apply AnalyticOnNhd.pi
    intro j
    exact (show DifferentiableOn ℂ (fun t => a t j) U from
      fun β hβ => (hder j β hβ).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  have hl : AnalyticOnNhd ℂ (fun β => criticalResultant n (F β) w) U := by
    have H := (analytic_criticalResultant n w).comp ha (Set.mapsTo_univ _ _)
    apply AnalyticOnNhd.congr hU H
    intro β hβ
    change criticalResultant n (monicFromCoefficients n (a β)) w = _
    rw [haeq β hβ]
  have hr : AnalyticOnNhd ℂ
      (fun β => ((F 0).derivative.roots.map (fun z => mobius β ((F 0).eval z) - w)).prod) U := by
    apply analytic_multiset_product
    intro z hz
    apply AnalyticOnNhd.sub _ analyticOnNhd_const
    exact (show DifferentiableOn ℂ (fun β => mobius β ((F 0).eval z)) U from
      fun β hβ => (mobius_parameter_hasDerivAt (hpole β hβ z hz)).differentiableAt.differentiableWithinAt
      ).analyticOnNhd hU
  apply hl.eqOn_of_preconnected_of_eventuallyEq hr hUc h0
  have hcv := mobius_flow_local_critical_values n hn F U hU h0 hF hcenter hder
  filter_upwards [hcv, hU.mem_nhds h0] with β hcvβ hβ
  rw [criticalResultant_eq_product n (by omega) (F β) (hF β hβ).1 (hF β hβ).2]
  have H := congrArg (fun s : Multiset ℂ => (s.map (fun v => v - w)).prod) hcvβ
  simpa only [Multiset.map_map, Function.comp_apply] using H

theorem critical_value_of_mobius_flow (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hcenter : IsCentered (F 0))
    (hder : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hpole : ∀ β ∈ U, ∀ z ∈ (F 0).derivative.roots, 1 - β * (F 0).eval z ≠ 0)
    (β : ℂ) (hβ : β ∈ U) (ζ : ℂ) (hζ : IsCriticalPoint (F β) ζ) :
    ∃ z, IsCriticalPoint (F 0) z ∧ (F β).eval ζ = mobius β ((F 0).eval z) := by
  have H := mobius_flow_critical_resultant n hn F U hU hUc h0 hF hcenter hder hpole
    ((F β).eval ζ) β hβ
  rw [criticalResultant_eq_zero_of_critical n hn (F β) (hF β hβ).1 (hF β hβ).2 ζ hζ] at H
  obtain ⟨z, hz, he⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp H.symm)
  refine ⟨z, (mem_roots (derivative_ne_zero.mpr (by rw [(hF 0 h0).2]; omega))).mp hz, ?_⟩
  exact (sub_eq_zero.mp he).symm

end EHP
end

-- ==== EHP.CriticalCompactness



section

open Polynomial Filter
open scoped Topology

namespace EHP

/-- Scaling the source by `s` while preserving the monic leading term. -/
def scaledCoefficients (n : ℕ) (s : ℝ) (a : Fin n → ℂ) : Fin n → ℂ :=
  fun j => (s : ℂ) ^ (n - j.val) * a j

@[simp] theorem scaledCoefficients_zero (n : ℕ) (a : Fin n → ℂ) :
    scaledCoefficients n 0 a = 0 := by
  funext j
  simp [scaledCoefficients, show n - j.val ≠ 0 by omega]

@[simp] theorem scaledCoefficients_one (n : ℕ) (a : Fin n → ℂ) :
    scaledCoefficients n 1 a = a := by
  funext j
  simp [scaledCoefficients]

theorem continuous_scaledCoefficients (n : ℕ) (a : Fin n → ℂ) :
    Continuous (fun s : ℝ => scaledCoefficients n s a) := by
  apply continuous_pi
  intro j
  exact (Complex.continuous_ofReal.pow _).mul continuous_const

theorem scaledCoefficients_centered (n : ℕ) (hn : 0 < n) (s : ℝ) (a : Fin n → ℂ)
    (hc : IsCentered (monicFromCoefficients n a)) :
    IsCentered (monicFromCoefficients n (scaledCoefficients n s a)) := by
  rw [monicFromCoefficients_centered n hn] at hc ⊢
  simp [scaledCoefficients, hc]

theorem monicFromCoefficients_scaled (n : ℕ) (s : ℝ) (hs : s ≠ 0)
    (a : Fin n → ℂ) :
    monicFromCoefficients n (scaledCoefficients n s a) =
      C ((s : ℂ) ^ n) * (monicFromCoefficients n a).comp (C (s : ℂ)⁻¹ * X) := by
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  ext j
  rw [coeff_C_mul, comp_C_mul_X_coeff]
  by_cases hj : j < n
  · rw [monicFromCoefficients_coeff_low n (scaledCoefficients n s a) ⟨j, hj⟩,
      monicFromCoefficients_coeff_low n a ⟨j, hj⟩]
    simp only [scaledCoefficients, pow_sub₀ _ hsc hj.le, inv_pow]
    ring
  · rw [monicFromCoefficients_coeff_high n _ j (by omega),
      monicFromCoefficients_coeff_high n _ j (by omega)]
    split_ifs with h
    · subst j
      simp [inv_pow, pow_ne_zero n hsc]
    · simp

theorem scaledCoefficients_critical_bound (n : ℕ) (s : ℝ) (hs : 0 < s)
    (a : Fin n → ℂ) (M : ℝ)
    (hM : ∀ ζ, IsCriticalPoint (monicFromCoefficients n a) ζ →
      ‖(monicFromCoefficients n a).eval ζ‖ ≤ M) :
    ∀ ζ, IsCriticalPoint (monicFromCoefficients n (scaledCoefficients n s a)) ζ →
      ‖(monicFromCoefficients n (scaledCoefficients n s a)).eval ζ‖ ≤ s ^ n * M := by
  intro ζ hζ
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  rw [IsCriticalPoint, monicFromCoefficients_scaled n s hs.ne',
    derivative_mul, derivative_C, zero_mul, zero_add, derivative_comp] at hζ
  have hcrit : IsCriticalPoint (monicFromCoefficients n a) ((s : ℂ)⁻¹ * ζ) := by
    simpa [IsCriticalPoint, hsc] using hζ
  rw [monicFromCoefficients_scaled n s hs.ne', eval_mul, eval_C, eval_comp,
    eval_mul, eval_C, eval_X, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  exact mul_le_mul_of_nonneg_left (hM _ hcrit) (pow_nonneg hs.le n)

theorem exists_normalized_scaledCoefficients (n : ℕ) (a : Fin n → ℂ) (ha : 1 < ‖a‖) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ‖scaledCoefficients n s a‖ = 1 := by
  have hcont := (continuous_scaledCoefficients n a).norm
  have hm : (1 : ℝ) ∈ Set.Icc (‖scaledCoefficients n 0 a‖) (‖scaledCoefficients n 1 a‖) := by
    simp only [scaledCoefficients_zero, norm_zero, scaledCoefficients_one, Set.mem_Icc]
    exact ⟨by norm_num, ha.le⟩
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
    hcont.continuousOn hm
  refine ⟨s, lt_of_le_of_ne hs.1 ?_, hs.2, he⟩
  intro hz
  simp [← hz] at he

theorem norm_le_inv_pow_of_scaled_norm_one (n : ℕ) (s : ℝ) (hs : 0 < s)
    (hs1 : s ≤ 1) (a : Fin n → ℂ) (hnorm : ‖scaledCoefficients n s a‖ = 1) :
    ‖a‖ ≤ (s ^ n)⁻¹ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  have hle := norm_le_pi_norm (scaledCoefficients n s a) j
  rw [hnorm] at hle
  have hc : s ^ (n - j.val) * ‖a j‖ ≤ 1 := by
    simpa [scaledCoefficients, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hs] using hle
  have hp : s ^ n ≤ s ^ (n - j.val) := pow_le_pow_of_le_one hs.le hs1 (Nat.sub_le _ _)
  rw [inv_eq_one_div]
  apply (le_div_iff₀ (pow_pos hs n)).mpr
  nlinarith [mul_le_mul_of_nonneg_right hp (norm_nonneg (a j))]

theorem exists_norm_bound_of_critical_values (n : ℕ) (hn : 2 ≤ n) (M : ℝ) :
    ∃ B : ℝ, ∀ a ∈ criticalBoundedCoefficients n M, ‖a‖ ≤ B := by
  obtain ⟨ε, hε, hgap⟩ := exists_critical_value_lower_bound n hn
  refine ⟨max 1 (M / ε), ?_⟩
  intro a ha
  by_cases ha1 : ‖a‖ ≤ 1
  · exact ha1.trans (le_max_left _ _)
  · obtain ⟨s, hs, hs1, hnorm⟩ := exists_normalized_scaledCoefficients n a (lt_of_not_ge ha1)
    obtain ⟨ζ, hζ, hζgap⟩ := hgap (scaledCoefficients n s a)
      (scaledCoefficients_centered n (by omega) s a ha.1) hnorm
    have hb := scaledCoefficients_critical_bound n s hs a M ha.2 ζ hζ
    have hεM : ε < s ^ n * M := hζgap.trans_le hb
    have hinv : (s ^ n)⁻¹ ≤ M / ε := by
      apply (le_div_iff₀ hε).mpr
      apply (mul_le_mul_iff_right₀ (pow_pos hs n)).mp
      simpa [mul_assoc, mul_comm, mul_left_comm, pow_ne_zero n hs.ne'] using hεM.le
    exact (norm_le_inv_pow_of_scaled_norm_one n s hs hs1 a hnorm).trans
      (hinv.trans (le_max_right _ _))

/-- The critical-value compactness lemma, in the standard lower-coefficient
coordinates for centered monic polynomials of fixed degree. -/
theorem critical_value_compactness (n : ℕ) (hn : 2 ≤ n) (M : ℝ) :
    IsCompact (criticalBoundedCoefficients n M) := by
  obtain ⟨B, hB⟩ := exists_norm_bound_of_critical_values n hn M
  exact (isCompact_closedBall (0 : Fin n → ℂ) B).of_isClosed_subset
    (isClosed_criticalBoundedCoefficients n (by omega) M)
    (fun a ha => by simpa [Metric.mem_closedBall, dist_zero_right] using hB a ha)

end EHP
end

-- ==== EHP.Deformation.FlowBounds



section

open Polynomial Metric

namespace EHP

theorem mobius_denominator_norm_lower (β v : ℂ) (r : ℝ)
    (hβ : ‖β‖ ≤ r) (hv : ‖v‖ ≤ 1) :
    1 - r ≤ ‖1 - β * v‖ := by
  have H : ‖β * v‖ ≤ r := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left hv (norm_nonneg β)).trans (by simpa using hβ)
  have H' := norm_sub_norm_le (1 : ℂ) (β * v)
  simp only [norm_one] at H'
  linarith

theorem mobius_norm_bound (β v : ℂ) (r : ℝ) (hr : r < 1)
    (hβ : ‖β‖ ≤ r) (hv : ‖v‖ ≤ 1) :
    ‖mobius β v‖ ≤ 1 / (1 - r) := by
  have hd := mobius_denominator_norm_lower β v r hβ hv
  have hp : 0 < 1 - r := by linarith
  have hdp : 0 < ‖1 - β * v‖ := hp.trans_le hd
  simp only [mobius, norm_div]
  exact div_le_div₀ zero_le_one hv hp hd

theorem mobius_flow_critical_value_bound (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hcenter : IsCentered (F 0))
    (hder : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hinit : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ ≤ 1)
    (r : ℝ) (hr : r < 1) (hUr : U ⊆ closedBall (0 : ℂ) r) :
    ∀ β ∈ U, ∀ ζ, IsCriticalPoint (F β) ζ → ‖(F β).eval ζ‖ ≤ 1 / (1 - r) := by
  have hpole (β : ℂ) (hβ : β ∈ U) (z : ℂ) (hz : z ∈ (F 0).derivative.roots) :
      1 - β * (F 0).eval z ≠ 0 := by
    have hcv := hinit z ((mem_roots (derivative_ne_zero.mpr
      (by rw [(hF 0 h0).2]; omega))).mp hz)
    have H := mobius_denominator_norm_lower β ((F 0).eval z) r
      (by simpa using hUr hβ) hcv
    exact norm_pos_iff.mp (lt_of_lt_of_le (by linarith : 0 < 1 - r) H)
  intro β hβ ζ hζ
  obtain ⟨z, hz, he⟩ := critical_value_of_mobius_flow n hn F U hU hUc h0 hF
    hcenter hder hpole β hβ ζ hζ
  rw [he]
  exact mobius_norm_bound β ((F 0).eval z) r hr (by simpa using hUr hβ) (hinit z hz)

/-- The coefficient bound is uniform over every solution on a subdomain
of a fixed smaller parameter disk. -/
theorem exists_mobius_flow_coefficient_bound (n : ℕ) (hn : 2 ≤ n)
    (r : ℝ) (hr : r < 1) :
    ∃ B : ℝ, ∀ (F : ℂ → ℂ[X]) (U : Set ℂ),
      IsOpen U → IsPreconnected U → 0 ∈ U →
      (∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β)) →
      (∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
        ((deformationRemainder (F β)).coeff j) β) →
      (∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ ≤ 1) →
      U ⊆ closedBall (0 : ℂ) r → ∀ β ∈ U, ‖Polynomial.toFn n (F β)‖ ≤ B := by
  obtain ⟨B, hB⟩ := exists_norm_bound_of_critical_values n hn (1 / (1 - r))
  refine ⟨B, ?_⟩
  intro F U hU hUc h0 hF hder hinit hUr β hβ
  apply hB
  have heq := monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2.1
  change IsCentered (monicFromCoefficients n (Polynomial.toFn n (F β))) ∧ _
  rw [heq]
  exact ⟨(hF β hβ).2.2, mobius_flow_critical_value_bound n hn F U hU hUc h0
    (fun t ht => ⟨(hF t ht).1, (hF t ht).2.1⟩) (hF 0 h0).2.2 hder hinit r hr hUr β hβ⟩

end EHP
end

-- ==== EHP.Deformation.GlobalPolynomialFlow



section

open Polynomial Metric Set

namespace EHP

/-- The polynomial part of the Möbius deformation exists throughout the
open parameter disk, including repeated critical points. -/
theorem exists_global_mobius_polynomial_flow (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1) :
    ∃ F : ℂ → ℂ[X], F 0 = p ∧
      (∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β)) ∧
      (∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
        ((deformationRemainder (F β)).coeff j) β) := by
  let a₀ : Fin n → ℂ := Polynomial.toFn n p
  have ha₀ : monicFromCoefficients n a₀ = p :=
    monicFromCoefficients_toFn_of_degree p n hp hd
  have hex := exists_holomorphic_ode_on_unitDisk_of_bound (targetVectorField n (X ^ 2))
    (analytic_targetVectorField n (by omega) (X ^ 2)) a₀
  obtain ⟨a, ha0, ha⟩ := hex (by
    intro R hR hR1
    obtain ⟨B, hB⟩ := exists_mobius_flow_coefficient_bound n hn R hR1
    refine ⟨B, ?_⟩
    intro r hr hrR f hf0 hf
    let F : ℂ → ℂ[X] := fun β => monicFromCoefficients n (f β)
    have hinit : F 0 = p := by simp only [F, hf0, ha₀]
    obtain ⟨hcen, hder⟩ := coefficient_trajectory_properties n hn (X ^ 2) f
      (ball (0 : ℂ) r) isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected (mem_ball_self hr)
      (by simpa only [hf0, ha₀]) hf
    have hF (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) :
        (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β) :=
      ⟨monicFromCoefficients_monic n _, monicFromCoefficients_natDegree n _, hcen β hβ⟩
    have hder' : ∀ j β, β ∈ ball (0 : ℂ) r → HasDerivAt (fun t => (F t).coeff j)
        ((deformationRemainder (F β)).coeff j) β := by
      simpa only [F, targetRemainder, pow_comp, X_comp, deformationRemainder] using hder
    have H := hB F (ball (0 : ℂ) r) isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected
      (mem_ball_self hr) hF hder' (by simpa only [hinit])
      ((ball_subset_ball hrR).trans ball_subset_closedBall)
    simpa only [F, toFn_monicFromCoefficients] using H)
  obtain ⟨hcenter, hder⟩ := coefficient_trajectory_properties n hn (X ^ 2) a
    (ball (0 : ℂ) 1) isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected
    (mem_ball_self zero_lt_one) (by simpa only [ha0, ha₀]) ha
  refine ⟨fun β => monicFromCoefficients n (a β), ?_, ?_, ?_⟩
  · simpa only [ha0] using ha₀
  · intro β hβ
    exact ⟨monicFromCoefficients_monic n _, monicFromCoefficients_natDegree n _, hcenter β hβ⟩
  · simpa only [targetRemainder, pow_comp, X_comp, deformationRemainder] using hder

end EHP
end

-- ==== EHP.Deformation.FlowRestart



section

open Polynomial Complex Set Metric
open scoped Topology

namespace EHP

/-- Two autonomous polynomial flows can be compared after translating
the parameter; the overlap is an explicitly connected lens. -/
theorem mobius_flow_restart (n : ℕ) (hn : 2 ≤ n) (F H : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0:ℂ) 1, (F β).Monic ∧ (F β).natDegree = n)
    (hH : ∀ β ∈ ball (0:ℂ) 1, (H β).Monic ∧ (H β).natDegree = n)
    (hdF : ∀ j β, β ∈ ball (0:ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hdH : ∀ j β, β ∈ ball (0:ℂ) 1 → HasDerivAt (fun t => (H t).coeff j)
      ((deformationRemainder (H β)).coeff j) β)
    (b : ℂ) (hb : ‖b‖ < 1) (hinit : F 0 = H (-b)) : F b = H 0 := by
  let U : Set ℂ := ball 0 1 ∩ ball b 1
  have hU : IsOpen U := isOpen_ball.inter isOpen_ball
  have hUc : IsPreconnected U := ((convex_ball (0:ℂ) 1).inter (convex_ball b 1)).isPreconnected
  have h0 : (0:ℂ) ∈ U := ⟨mem_ball_self zero_lt_one, by simpa only [mem_ball, dist_zero_left] using hb⟩
  have hbU : b ∈ U := ⟨by simpa only [mem_ball, dist_zero_right] using hb, mem_ball_self zero_lt_one⟩
  have hshift (z : ℂ) (hz : z ∈ U) : z-b ∈ ball (0:ℂ) 1 := by
    simpa only [mem_ball, dist_zero_right, dist_eq_norm, sub_zero] using hz.2
  have he := polynomial_flows_unique n (by omega) (X^2) F (fun z => H (z-b)) U hU hUc h0
    (fun z hz => hF z hz.1) (fun z hz => hH (z-b) (hshift z hz))
    (fun j z hz => by
      simpa only [targetRemainder, pow_comp, X_comp, deformationRemainder] using hdF j z hz.1)
    (by
      intro j z hz
      have hh := (hdH j (z-b) (hshift z hz)).comp z ((hasDerivAt_id z).sub_const b)
      simpa only [Function.comp_def, id_eq, mul_one, targetRemainder, pow_comp, X_comp,
        deformationRemainder] using! hh)
    (by simpa only [zero_sub] using hinit)
  simpa only [sub_self] using he hbU

end EHP
end


-- ==== Final assembly: reversed holomorphic Möbius flow for the quartic

namespace EHP.QuarticReversedFlow

open Polynomial Complex Set Metric EHP

theorem norm_mobius_real_le (τ r : ℝ) (hr : |r| ≤ 1) :
    ‖mobius ((τ:ℂ)*I) (r:ℂ)‖ ≤ 1 := by
  have hre : (1 - (τ:ℂ)*I*(r:ℂ)).re = 1 := by simp
  have hden : 1 ≤ ‖1 - (τ:ℂ)*I*(r:ℂ)‖ := by
    calc (1:ℝ) = |(1 - (τ:ℂ)*I*(r:ℂ)).re| := by rw [hre, abs_one]
      _ ≤ ‖1 - (τ:ℂ)*I*(r:ℂ)‖ := Complex.abs_re_le_norm _
  rw [mobius, norm_div, Complex.norm_real, Real.norm_eq_abs]
  exact (div_le_one (lt_of_lt_of_le zero_lt_one hden)).mpr (hr.trans hden)

theorem real_mobius_denom_ne_zero (τ r : ℝ) : 1 - (τ:ℂ)*I*(r:ℂ) ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  simp at hr

theorem coeff_three_of_centered (p : ℂ[X]) (hd : p.natDegree = 4) :
    IsCentered p ↔ p.coeff 3 = 0 := by
  unfold IsCentered
  rw [hd]

/-- The reversed holomorphic Möbius flow through a quartic with Möbius-real
critical values. -/
theorem reversed_quartic_flow (G : ℂ[X]) (hGm : G.Monic) (hGd : G.natDegree = 4)
    (hG3 : G.coeff 3 = 0) (τ : ℝ) (hτ : 0 < τ) (hτs : τ ≤ 1/72)
    (hcv : ∀ ζ, G.derivative.IsRoot ζ → ∃ r : ℝ, |r| ≤ 1 ∧
      G.eval ζ = (r:ℂ)/(1-(τ:ℂ)*I*(r:ℂ)))
    (hneg : ∃ ζ, G.derivative.IsRoot ζ ∧ G.eval ζ = (-1:ℂ)/(1-(τ:ℂ)*I*(-1)))
    (hpos : ∃ ζ, G.derivative.IsRoot ζ ∧ G.eval ζ = (1:ℂ)/(1-(τ:ℂ)*I*1)) :
    ∃ F : ℂ → ℂ[X],
      F ((τ:ℂ)*I) = G ∧
      (∀ β ∈ ball (0:ℂ) 1, (F β).Monic ∧ (F β).natDegree = 4 ∧ (F β).coeff 3 = 0) ∧
      (∀ j β, β ∈ ball (0:ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
        (((F β)^2 % (F β).derivative).coeff j) β) ∧
      (∀ ζ, (F 0).derivative.IsRoot ζ → ∃ r : ℝ, |r| ≤ 1 ∧ (F 0).eval ζ = (r:ℂ)) ∧
      diam {v : ℂ | ∃ ζ, (F 0).derivative.IsRoot ζ ∧ (F 0).eval ζ = v} = 2 := by
  set b : ℂ := (τ:ℂ)*I with hb_def
  have hbn : ‖b‖ = τ := by
    simp [b, abs_of_pos hτ]
  have hb1 : ‖b‖ < 1 := by rw [hbn]; linarith
  have hbU : b ∈ ball (0:ℂ) 1 := by simpa only [mem_ball, dist_zero_right] using hb1
  have hnbU : -b ∈ ball (0:ℂ) 1 := by
    simpa only [mem_ball, dist_zero_right, norm_neg] using hb1
  have h0U : (0:ℂ) ∈ ball (0:ℂ) 1 := mem_ball_self zero_lt_one
  have hGc : IsCentered G := (coeff_three_of_centered G hGd).mpr hG3
  -- critical values of G are Möbius images of real points of [-1, 1]
  have hGcv' : ∀ ζ, IsCriticalPoint G ζ → ∃ r : ℝ, |r| ≤ 1 ∧ G.eval ζ = mobius b (r:ℂ) :=
    fun ζ hζ => hcv ζ hζ
  have hGunit : ∀ ζ, IsCriticalPoint G ζ → ‖G.eval ζ‖ ≤ 1 := by
    intro ζ hζ
    obtain ⟨r, hr, he⟩ := hGcv' ζ hζ
    rw [he]
    exact norm_mobius_real_le τ r hr
  -- forward flow from G
  obtain ⟨H, hH0, hHp, hHd⟩ :=
    exists_global_mobius_polynomial_flow 4 (by norm_num) G hGm hGd hGc hGunit
  set p0 : ℂ[X] := H (-b) with hp0_def
  have hp0 := hHp (-b) hnbU
  have hHpole : ∀ β ∈ ball (0:ℂ) 1, ∀ z ∈ (H 0).derivative.roots, 1 - β * (H 0).eval z ≠ 0 := by
    intro β hβ z hz
    apply mobius_denominator_ne_zero (by simpa only [mem_ball, dist_zero_right] using hβ)
    rw [hH0]
    rw [hH0] at hz
    exact hGunit z ((mem_roots (derivative_ne_zero.mpr (by rw [hGd]; norm_num))).mp hz)
  -- critical values of p0 are real points of [-1, 1]
  have hp0cv : ∀ ζ, IsCriticalPoint p0 ζ → ∃ r : ℝ, |r| ≤ 1 ∧ p0.eval ζ = (r:ℂ) := by
    intro ζ hζ
    obtain ⟨z, hz, he⟩ := critical_value_of_mobius_flow 4 (by norm_num) H (ball (0:ℂ) 1)
      isOpen_ball (convex_ball (0:ℂ) 1).isPreconnected h0U
      (fun β hβ => ⟨(hHp β hβ).1, (hHp β hβ).2.1⟩) (by rw [hH0]; exact hGc) hHd hHpole
      (-b) hnbU ζ hζ
    rw [hH0] at he hz
    obtain ⟨r, hr, hzr⟩ := hGcv' z hz
    refine ⟨r, hr, ?_⟩
    rw [he, hzr]
    have := mobius_inverse (β := b) (w := (r:ℂ)) (real_mobius_denom_ne_zero τ r)
    exact this
  have hp0unit : ∀ ζ, IsCriticalPoint p0 ζ → ‖p0.eval ζ‖ ≤ 1 := by
    intro ζ hζ
    obtain ⟨r, hr, he⟩ := hp0cv ζ hζ
    rw [he, Complex.norm_real, Real.norm_eq_abs]
    exact hr
  -- flow from p0
  obtain ⟨F, hF0, hFp, hFd⟩ :=
    exists_global_mobius_polynomial_flow 4 (by norm_num) p0 hp0.1 hp0.2.1 hp0.2.2 hp0unit
  have hFb : F b = G := by
    have h := mobius_flow_restart 4 (by norm_num) F H
      (fun β hβ => ⟨(hFp β hβ).1, (hFp β hβ).2.1⟩)
      (fun β hβ => ⟨(hHp β hβ).1, (hHp β hβ).2.1⟩) hFd hHd b hb1 hF0
    rw [h, hH0]
  have hFpole : ∀ β ∈ ball (0:ℂ) 1, ∀ z ∈ (F 0).derivative.roots, 1 - β * (F 0).eval z ≠ 0 := by
    intro β hβ z hz
    apply mobius_denominator_ne_zero (by simpa only [mem_ball, dist_zero_right] using hβ)
    rw [hF0]
    rw [hF0] at hz
    exact hp0unit z ((mem_roots (derivative_ne_zero.mpr (by rw [hp0.2.1]; norm_num))).mp hz)
  -- the endpoints ±1 are critical values of F 0
  have hend : ∀ e : ℝ, (∃ ζ, G.derivative.IsRoot ζ ∧ G.eval ζ = mobius b (e:ℂ)) →
      ∃ z, (F 0).derivative.IsRoot z ∧ (F 0).eval z = (e:ℂ) := by
    intro e ⟨ζ, hζ, hζe⟩
    have hζ' : IsCriticalPoint (F b) ζ := by rw [hFb]; exact hζ
    obtain ⟨z, hz, he⟩ := critical_value_of_mobius_flow 4 (by norm_num) F (ball (0:ℂ) 1)
      isOpen_ball (convex_ball (0:ℂ) 1).isPreconnected h0U
      (fun β hβ => ⟨(hFp β hβ).1, (hFp β hβ).2.1⟩) (by rw [hF0]; exact hp0.2.2) hFd hFpole
      b hbU ζ hζ'
    rw [hFb, hζe] at he
    have hz' : IsCriticalPoint p0 z := by rw [← hF0]; exact hz
    obtain ⟨r, hr, hzr⟩ := hp0cv z hz'
    rw [hF0, hzr] at he
    have h1 := congrArg (mobius (-b)) he
    rw [mobius_inverse (real_mobius_denom_ne_zero τ e),
      mobius_inverse (real_mobius_denom_ne_zero τ r)] at h1
    refine ⟨z, hz, ?_⟩
    rw [hF0, hzr, h1]
  obtain ⟨zp, hzp, hzpe⟩ := hend 1 (by
    obtain ⟨ζ, hζ, he⟩ := hpos
    exact ⟨ζ, hζ, by rw [he]; simp [mobius, b]⟩)
  obtain ⟨zm, hzm, hzme⟩ := hend (-1) (by
    obtain ⟨ζ, hζ, he⟩ := hneg
    exact ⟨ζ, hζ, by rw [he]; simp [mobius, b]⟩)
  have hF0cv : ∀ ζ, (F 0).derivative.IsRoot ζ → ∃ r : ℝ, |r| ≤ 1 ∧ (F 0).eval ζ = (r:ℂ) := by
    intro ζ hζ
    rw [hF0] at hζ ⊢
    exact hp0cv ζ hζ
  refine ⟨F, hFb, ?_, ?_, hF0cv, ?_⟩
  · intro β hβ
    obtain ⟨h1, h2, h3⟩ := hFp β hβ
    exact ⟨h1, h2, (coeff_three_of_centered (F β) h2).mp h3⟩
  · intro j β hβ
    exact hFd j β hβ
  · set S : Set ℂ := {v : ℂ | ∃ ζ, (F 0).derivative.IsRoot ζ ∧ (F 0).eval ζ = v} with hS
    have hSsub : ∀ v ∈ S, ‖v‖ ≤ 1 := by
      rintro v ⟨ζ, hζ, rfl⟩
      obtain ⟨r, hr, he⟩ := hF0cv ζ hζ
      rw [he, Complex.norm_real, Real.norm_eq_abs]
      exact hr
    have hbdd : Bornology.IsBounded S := by
      refine (isBounded_closedBall (x := (0:ℂ)) (r := 1)).subset ?_
      intro v hv
      simpa only [mem_closedBall, dist_zero_right] using hSsub v hv
    apply le_antisymm
    · apply diam_le_of_forall_dist_le (by norm_num)
      intro x hx y hy
      rw [dist_eq_norm]
      calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
        _ ≤ 1 + 1 := add_le_add (hSsub x hx) (hSsub y hy)
        _ = 2 := by norm_num
    · have h1 : ((1:ℝ):ℂ) ∈ S := ⟨zp, hzp, hzpe⟩
      have h2 : ((-1:ℝ):ℂ) ∈ S := ⟨zm, hzm, hzme⟩
      have hd := dist_le_diam_of_mem hbdd h1 h2
      have h12 : dist ((1:ℝ):ℂ) ((-1:ℝ):ℂ) = 2 := by
        rw [dist_eq_norm]
        norm_num
      linarith

end EHP.QuarticReversedFlow

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H1_R1.H1 :=
  fun G hGm hGd hG3 τ hτ hτs hcv hneg hpos =>
    EHP.QuarticReversedFlow.reversed_quartic_flow G hGm hGd hG3 τ hτ hτs hcv hneg hpos
