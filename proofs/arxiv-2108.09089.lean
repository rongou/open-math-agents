/-
SPDX-License-Identifier: Apache-2.0
Formal statement by Marcus Buffett (upstream commit 6f68e8a1fe02cedf0e1f7bbc8a7e22719e4a36b7).
Proof from @marcusbuffett (PR #121252, commit 0451fd36656e478ef1f171c39d831c77e225c7c9).
Source: https://github.com/lefttosolve2/open-math-agents/blob/0451fd36656e478ef1f171c39d831c77e225c7c9/proofs/arxiv-2108.09089.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_arxiv_2108_09089

/-!
# A unique large solution without a Dini lower envelope

Source: https://arxiv.org/abs/2108.09089 (conjecture after Theorem 1.1).
Credit: @marcusbuffett

On the unit ball of ℝ⁴, put `s = 1 - ‖x‖²` and take
`U = 100 exp(1/s) / s⁴`. The absorption `H = ΔU/U²` is positive and
radially nonincreasing. Dilations smaller and larger than one give a
subsolution and a supersolution, respectively. Comparison on interior
balls and passage to the limit squeeze any large solution to `U`.

The constant envelope 100 is admissible. Since the absorption is at most
`exp(-1/(2d))`, where `d` is the distance to the sphere, every admissible
envelope is at least 1/2 near zero. Its Dini integral diverges.
-/

open Set Filter MeasureTheory
open scoped NNReal Topology BigOperators
open OMA.S_arxiv_2108_09089

noncomputable section

namespace LargeSolutionCounterexample

private abbrev E := Space 4

private def B : Set E := Metric.ball 0 1
private def z (x : E) : ℝ := 1 - ‖x‖ ^ 2
private def P (s : ℝ) : ℝ := 1 + 9 * s + 12 * s^2 - 12 * s^3
private def F (s : ℝ) : ℝ := 100 * (Real.exp s⁻¹ * s⁻¹ ^ (4 : ℕ))
private def F₁ (s : ℝ) : ℝ := -100 * (Real.exp s⁻¹ * (s⁻¹ ^ (6 : ℕ) + 4 * s⁻¹ ^ (5 : ℕ)))
private def F₂ (s : ℝ) : ℝ :=
  100 * (Real.exp s⁻¹ * (s⁻¹ ^ (8 : ℕ) + 10 * s⁻¹ ^ (7 : ℕ) + 20 * s⁻¹ ^ (6 : ℕ)))
private def G (s : ℝ) : ℝ := (1 / 25) * (expNegInvGlue s * P s)
private def U (x : E) : ℝ := F (z x)
private def H (x : E) : ℝ := G (z x)
private def A : Coefficients 4 := fun i j _ => if i = j then 1 else 0

private theorem mem_B {x : E} : x ∈ B ↔ ‖x‖ < 1 := by
  simp [B, Metric.mem_ball, dist_zero_right]

private theorem z_pos {x : E} (hx : x ∈ B) : 0 < z x := by
  have h := mem_B.mp hx
  unfold z
  nlinarith [mul_pos (show 0 < 1 - ‖x‖ by linarith) (show 0 < 1 + ‖x‖ by positivity)]

private theorem z_le_one (x : E) : z x ≤ 1 := by unfold z; nlinarith

private theorem P_bounds {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1) : 1 ≤ P s ∧ P s ≤ 22 := by
  have hs2 : s^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ 1+s by positivity)]
  have hp := mul_nonneg (sq_nonneg s) (sub_nonneg.mpr ht)
  have h3 : 0 ≤ s^3 := by positivity
  unfold P
  constructor <;> nlinarith

private theorem hasDeriv_F {s : ℝ} (hs : s ≠ 0) : HasDerivAt F (F₁ s) s := by
  have hi := hasDerivAt_inv hs
  have hd := ((hi.exp).mul (hi.pow 4)).const_mul 100
  convert hd using 1 <;> first | rfl | (simp [F₁, ← inv_pow]; ring)

private theorem hasDeriv_F₁ {s : ℝ} (hs : s ≠ 0) : HasDerivAt F₁ (F₂ s) s := by
  have hi := hasDerivAt_inv hs
  have hd := ((hi.exp).mul ((hi.pow 6).add ((hi.pow 5).const_mul 4))).const_mul (-100)
  convert hd using 1 <;> first | rfl | (simp [F₂, ← inv_pow]; ring)

private theorem G_eq {s : ℝ} (hs : 0 < s) :
    G s = (1 / 25) * (Real.exp (-s⁻¹) * P s) := by
  simp [G, expNegInvGlue, hs.not_ge, one_div]

private theorem G_hasDeriv {s : ℝ} (hs : 0 < s) :
    HasDerivAt G
      ((1 / 25) * (Real.exp (-s⁻¹) * (9 + 24*s - 36*s^2 + P s / s^2))) s := by
  have hd : HasDerivAt P (9 + 24*s - 36*s^2) s := by
    unfold P
    convert ((((hasDerivAt_const s (1 : ℝ)).add ((hasDerivAt_id s).const_mul 9)).add
      (((hasDerivAt_id s).pow 2).const_mul 12)).sub
      (((hasDerivAt_id s).pow 3).const_mul 12)) using 1 <;> first | rfl | (simp; ring)
  have h := (((hasDerivAt_inv hs.ne').neg.exp).mul hd).const_mul (1 / 25)
  have he : G =ᶠ[𝓝 s] (fun t => (1 / 25) * (Real.exp (-t⁻¹) * P t)) := by
    filter_upwards [Ioi_mem_nhds hs] with t ht
    exact G_eq ht
  convert h.congr_of_eventuallyEq he using 1 <;> first | rfl | (simp [div_eq_mul_inv]; ring)

private theorem G_mono : MonotoneOn G (Ioc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 1)
  · have hP : Continuous P := by unfold P; fun_prop
    exact (continuous_const.mul ((expNegInvGlue.contDiff (n := 0)).continuous.mul hP)).continuousOn
  · intro s hs
    rw [interior_Ioc] at hs
    exact (G_hasDeriv hs.1).differentiableAt.differentiableWithinAt
  · intro s hs
    rw [interior_Ioc] at hs
    rw [(G_hasDeriv hs.1).deriv]
    apply mul_nonneg (by norm_num)
    apply mul_nonneg (Real.exp_pos _).le
    have hss := sq_pos_of_pos hs.1
    rw [← mul_div_cancel_right₀ (9 + 24*s - 36*s^2) hss.ne', ← add_div]
    apply div_nonneg _ hss.le
    have h3 : 0 ≤ s^3 := pow_nonneg hs.1.le _
    have h4 : s^4 ≤ s^2 := by
      have h2 := mul_nonneg (sub_nonneg.mpr hs.2.le) (show 0 ≤ 1+s by linarith [hs.1])
      nlinarith [mul_nonneg (sq_nonneg s) (show 0 ≤ 1-s^2 by nlinarith)]
    have hp : 0 ≤ s * (9 - 3*s) := mul_nonneg hs.1.le (by linarith [hs.2])
    unfold P
    nlinarith

private theorem U_smooth : ContDiffOn ℝ 2 U B := by
  have hz : ContDiffOn ℝ 2 z B := (contDiff_const.sub (contDiff_norm_sq ℝ)).contDiffOn
  have hi : ContDiffOn ℝ 2 (fun x : E => (z x)⁻¹) B :=
    hz.inv (fun x hx => (z_pos hx).ne')
  exact contDiffOn_const.mul (hi.exp.mul (hi.pow 4))

private theorem U_pos {x : E} (hx : x ∈ B) : 0 < U x := by
  unfold U F
  have h := z_pos hx
  positivity

private theorem H_pos {x : E} (hx : x ∈ B) : 0 < H x := by
  unfold H
  rw [G_eq (z_pos hx)]
  have h := (P_bounds (z_pos hx).le (z_le_one x)).1
  positivity

private theorem axis_norm (i : Fin 4) : ‖axis i‖ = 1 := by
  simp [axis]

private theorem frontier_B : frontier B = Metric.sphere 0 1 := by
  exact frontier_ball 0 one_ne_zero

private theorem dist_B {x : E} (hx : x ∈ B) :
    distanceToBoundary B x = 1 - ‖x‖ := by
  rw [distanceToBoundary, frontier_B]
  let u : E := axis 0
  have hu : ‖u‖ = 1 := axis_norm 0
  have hum : u ∈ Metric.sphere (0 : E) 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using hu
  apply le_antisymm
  · by_cases h0 : x = 0
    · simpa [h0, dist_zero_left, hu] using Metric.infDist_le_dist_of_mem (x := x) hum
    · let y : E := ‖x‖⁻¹ • x
      have hp := norm_pos_iff.mpr h0
      have hym : y ∈ Metric.sphere (0 : E) 1 := by
        simp [y, norm_smul, inv_mul_cancel₀ hp.ne']
      have hd : dist x y = 1 - ‖x‖ := by
        rw [dist_eq_norm]
        change ‖x - ‖x‖⁻¹ • x‖ = _
        have hdiff : x - ‖x‖⁻¹ • x = (1 - ‖x‖⁻¹) • x := by
          rw [sub_smul, one_smul]
        rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr ((one_le_inv₀ hp).mpr (mem_B.mp hx).le))]
        field_simp
        ring
      exact (Metric.infDist_le_dist_of_mem hym).trans_eq hd
  · rw [Metric.le_infDist ⟨u, hum⟩]
    intro y hy
    have hyn : ‖y‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hy
    simpa [hyn, dist_comm x y, dist_eq_norm] using norm_sub_norm_le y x

private theorem z_dist {x : E} (hx : x ∈ B) :
    z x = distanceToBoundary B x * (2 - distanceToBoundary B x) := by
  rw [dist_B hx]
  unfold z
  ring

private theorem B_dist_range {x : E} (hx : x ∈ B) :
    0 < distanceToBoundary B x ∧ distanceToBoundary B x ≤ 1 := by
  rw [dist_B hx]
  exact ⟨sub_pos.mpr (mem_B.mp hx), sub_le_self _ (norm_nonneg _)⟩

private theorem H_upper {x : E} (hx : x ∈ B) :
    H x ≤ Real.exp (-(1 / 2) / distanceToBoundary B x) := by
  have hd := B_dist_range hx
  have hz := z_pos hx
  have hsz : z x ≤ 2 * distanceToBoundary B x := by
    rw [z_dist hx]
    nlinarith
  have hq : (z x)⁻¹ ≥ (1 / 2) / distanceToBoundary B x := by
    rw [ge_iff_le, div_le_iff₀ hd.1]
    apply (le_inv_mul_iff₀ hz).2
    linarith
  calc
    H x = (1 / 25) * (Real.exp (-(z x)⁻¹) * P (z x)) := G_eq hz
    _ ≤ Real.exp (-(z x)⁻¹) := by
      have h := (P_bounds hz.le (z_le_one x)).2
      nlinarith [mul_le_mul_of_nonneg_left h (Real.exp_pos (-(z x)⁻¹)).le, Real.exp_pos (-(z x)⁻¹)]
    _ ≤ _ := by rw [Real.exp_le_exp, neg_div]; exact neg_le_neg hq

private theorem H_lower {x : E} (hx : x ∈ B) :
    Real.exp (-100 / distanceToBoundary B x) ≤ H x := by
  let d := distanceToBoundary B x
  have hd : 0 < d ∧ d ≤ 1 := B_dist_range hx
  have hz := z_pos hx
  have hdz : d ≤ z x := by
    rw [z_dist hx]
    change d ≤ d * (2-d)
    nlinarith [mul_nonneg hd.1.le (sub_nonneg.mpr hd.2)]
  have ht : 25 ≤ Real.exp (100 / d - (z x)⁻¹) := by
    have hi : (z x)⁻¹ ≤ d⁻¹ := inv_anti₀ hd.1 hdz
    have h99 : 99 ≤ 99 / d := by
      rw [le_div_iff₀ hd.1]
      linarith [hd.2]
    apply le_trans _ (Real.add_one_le_exp _)
    calc
      (25 : ℝ) ≤ 99 / d + 1 := by linarith
      _ ≤ _ := by rw [show (99 : ℝ) / d = 100 / d - d⁻¹ by ring]; linarith
  rw [show H x = G (z x) by rfl, G_eq hz]
  have he := mul_le_mul_of_nonneg_right ht (Real.exp_pos (-100 / d)).le
  rw [← Real.exp_add] at he
  have harg : 100 / d - (z x)⁻¹ + -100 / d = -(z x)⁻¹ := by ring
  rw [harg] at he
  have hp := (P_bounds hz.le (z_le_one x)).1
  nlinarith [mul_le_mul_of_nonneg_left hp (Real.exp_pos (-(z x)⁻¹)).le]

private theorem H_admissible : AdmissibleEnvelope B H (fun _ => 100) 1 := by
  refine ⟨zero_lt_one, continuousOn_const, monotoneOn_const, ?_, ?_⟩
  · refine ⟨1/2, 101, by norm_num, by norm_num, ?_⟩
    intro s hs
    exact ⟨(Real.rpow_le_one hs.1.le hs.2.le (by norm_num)).trans (by norm_num), by norm_num⟩
  · intro x hx _
    exact H_lower hx

private theorem no_Dini {ω : ℝ → ℝ} {r : ℝ} (hf : AdmissibleEnvelope B H ω r) :
    ¬ Dini ω r := by
  rintro ⟨c, hc, hi⟩
  let q := min c 1
  have hq : 0 < q := lt_min hc.1 zero_lt_one
  have hsub : Ioo 0 q ⊆ Ioo 0 c := Ioo_subset_Ioo le_rfl (min_le_left _ _)
  have hlower : ∀ s ∈ Ioo 0 q, 1 / 2 ≤ ω s := by
    intro s hs
    let x : E := (1 - s) • axis 0
    have hs1 : s ≤ 1 := hs.2.le.trans (min_le_right _ _)
    have hn : ‖x‖ = 1-s := by
      simp [x, norm_smul, axis_norm, abs_of_nonneg (sub_nonneg.mpr hs1)]
    have hx : x ∈ B := mem_B.mpr (by rw [hn]; linarith [hs.1])
    have hd : distanceToBoundary B x = s := by rw [dist_B hx, hn]; ring
    have hr : s < r := (hsub hs).2.trans hc.2
    have he := (hf.2.2.2.2 x hx (hd ▸ hr)).trans (H_upper hx)
    rw [hd, Real.exp_le_exp, div_le_div_iff_of_pos_right hs.1] at he
    linarith
  have htwo : IntegrableOn (fun s => 2 * (ω s / s)) (Ioo 0 q) :=
    (hi.mono_set hsub).const_mul 2
  have hinv : IntegrableOn (fun s : ℝ => s⁻¹) (Ioo 0 q) := by
    refine htwo.mono' (measurable_id.inv.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hω := hlower s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hs.1.le)]
    rw [show s⁻¹ = 1 / s by simp, ← mul_div_assoc, div_le_div_iff_of_pos_right hs.1]
    linarith
  have hpow : IntegrableOn (fun s : ℝ => s ^ (-1 : ℝ)) (Ioo 0 q) := by
    simpa [Real.rpow_neg_one] using hinv
  exact (lt_irrefl (-1 : ℝ)) ((intervalIntegral.integrableOn_Ioo_rpow_iff hq).mp hpow)

private theorem coord_line (u : E → ℝ) (x : E) (i : Fin 4) (t : ℝ) :
    deriv (fun s : ℝ => u (x + s • axis i)) t = coordinateDeriv i u (x + t • axis i) := by
  unfold coordinateDeriv
  have he : (fun s : ℝ => u (x + t • axis i + s • axis i)) =
      (fun s : ℝ => u (x + (s + t) • axis i)) := by
    funext s
    rw [add_smul]
    congr 1
    abel
  rw [he]
  simpa using (deriv_comp_add_const (fun s : ℝ => u (x+s • axis i)) t 0).symm

private theorem z_line (x : E) (i : Fin 4) (t : ℝ) :
    z (x + t • axis i) = z x - 2 * x i * t - t^2 := by
  unfold z
  rw [norm_add_sq_real, inner_smul_right, norm_smul, axis_norm, mul_one, Real.norm_eq_abs, sq_abs]
  simp [axis, EuclideanSpace.inner_single_right]
  ring

private theorem dz_line (x : E) (i : Fin 4) (t : ℝ) :
    HasDerivAt (fun s : ℝ => z (x + s • axis i)) (-2 * x i - 2*t) t := by
  simp_rw [z_line]
  convert (((hasDerivAt_const t (z x)).sub
    ((hasDerivAt_id t).const_mul (2 * x i))).sub ((hasDerivAt_id t).pow 2)) using 1 <;>
    first | rfl | simp

private theorem coord_U {x : E} (hx : x ∈ B) (i : Fin 4) :
    coordinateDeriv i U x = F₁ (z x) * (-2 * x i) := by
  unfold coordinateDeriv U
  have ht : 0 < z (x + (0 : ℝ) • axis i) := by simpa using z_pos hx
  simpa [Function.comp_def] using
    ((hasDeriv_F ht.ne').comp 0 (dz_line x i 0)).deriv

private theorem coord2_U {x : E} (hx : x ∈ B) (i : Fin 4) :
    coordinateDeriv i (coordinateDeriv i U) x =
      4 * (x i)^2 * F₂ (z x) - 2 * F₁ (z x) := by
  unfold coordinateDeriv
  change deriv (fun t : ℝ => coordinateDeriv i U (x + t • axis i)) 0 = _
  have hpath : Continuous (fun t : ℝ => x + t • axis i) := by fun_prop
  have hball : ∀ᶠ (t : ℝ) in 𝓝 0, x + t • axis i ∈ B := by
    apply hpath.continuousAt
    exact Metric.isOpen_ball.eventually_mem (by simpa [B] using hx)
  have he : (fun t : ℝ => coordinateDeriv i U (x + t • axis i)) =ᶠ[𝓝 0]
      (fun t : ℝ => F₁ (z (x+t • axis i)) * (-2 * (x i + t))) := by
    filter_upwards [hball] with t ht
    rw [coord_U ht i]
    simp [axis, PiLp.add_apply, PiLp.smul_apply]
  rw [he.deriv_eq]
  have ht : 0 < z (x + (0 : ℝ) • axis i) := by simpa using z_pos hx
  have hf := (hasDeriv_F₁ ht.ne').comp 0 (dz_line x i 0)
  have hh : HasDerivAt (fun t : ℝ => -2 * (x i + t)) (-2) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_add (x i)).const_mul (-2))
  convert (hf.mul hh).deriv using 1 <;> first | rfl | (simp; ring)

private theorem lap_eq (u : E → ℝ) (x : E) :
    divergenceOperator A u x = ∑ i, coordinateDeriv i (coordinateDeriv i u) x := by
  unfold divergenceOperator
  apply Finset.sum_congr rfl
  intro i _
  calc
    ∑ j, coordinateDeriv j (fun y => A i j y * coordinateDeriv i u y) x =
        ∑ j, if j = i then coordinateDeriv i (coordinateDeriv i u) x else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hij : j = i
      · subst j; simp [A]
      · simp [A, hij, Ne.symm, coordinateDeriv]
    _ = _ := by simp

private theorem U_equation {x : E} (hx : x ∈ B) :
    divergenceOperator A U x = H x * (U x)^ (2 : ℝ) := by
  rw [lap_eq, Real.rpow_two]
  simp_rw [coord2_U hx]
  simp_rw [Finset.sum_sub_distrib, mul_assoc, mul_comm (_^2) (F₂ (z x)), ← mul_assoc,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← EuclideanSpace.real_norm_sq_eq]
  have hs := z_pos hx
  have hz : ‖x‖^2 = 1-z x := by unfold z; ring
  rw [hz]
  unfold U H F F₁ F₂
  rw [G_eq hs, Real.exp_neg]
  unfold P
  have he : Real.exp (z x)⁻¹ ≠ 0 := (Real.exp_pos _).ne'
  field_simp
  ring

private theorem second_nonpos {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0)
    (hm : IsLocalMax f 0) : deriv (deriv f) 0 ≤ 0 := by
  by_contra! hp
  have hf' : DifferentiableAt ℝ (deriv f) 0 :=
    (hf.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have ht := (hasDerivAt_iff_tendsto_slope_left_right.mp hf'.hasDerivAt).2
  have he : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < deriv f x := by
    filter_upwards [ht.eventually (Ioi_mem_nhds hp), self_mem_nhdsWithin] with x hx hxp
    change 0 < x at hxp
    simpa [slope_fun_def_field, hm.deriv_eq_zero, div_pos_iff_of_pos_right hxp] using hx
  have hm' : ∀ᶠ x in 𝓝[>] (0 : ℝ), f x ≤ f 0 := hm.filter_mono nhdsWithin_le_nhds
  have hfd : ∀ᶠ x in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ f x :=
    ((hf.eventually (by norm_num)).mono (fun x h => h.differentiableAt (by norm_num))).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (he.and (hm'.and hfd))
  have hmid : δ / 2 ∈ Ioo (0 : ℝ) δ := ⟨by linarith [show 0 < δ from hδ],
    by linarith [show 0 < δ from hδ]⟩
  have hcont : ContinuousOn f (Icc 0 (δ / 2)) := by
    intro y hy
    rcases eq_or_lt_of_le hy.1 with hh | hh
    · subst y; exact hf.continuousAt.continuousWithinAt
    · exact (hsub ⟨hh, hy.2.trans_lt hmid.2⟩).2.2.continuousAt.continuousWithinAt
  obtain ⟨y, hy, hdy⟩ := exists_hasDerivAt_eq_slope f (deriv f) hmid.1 hcont
    (fun x hx => (hsub ⟨hx.1, hx.2.trans hmid.2⟩).2.2.hasDerivAt)
  have hder := (hsub ⟨hy.1, hy.2.trans hmid.2⟩).1
  have hw : (f (δ / 2) - f 0) / (δ / 2 - 0) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hsub hmid).2.1) (by linarith [hmid.1])
  linarith

private theorem lap_sub_nonpos {u v : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x)
    (hv : ContDiffAt ℝ 2 v x) (hm : IsLocalMax (fun y => u y - v y) x) :
    divergenceOperator A u x ≤ divergenceOperator A v x := by
  rw [lap_eq, lap_eq]
  apply Finset.sum_le_sum
  intro i _
  let path : ℝ → E := fun t => x + t • axis i
  have hz : path 0 = x := by simp [path]
  have hp : ContDiff ℝ 2 path := by unfold path; fun_prop
  let f : ℝ → ℝ := u ∘ path
  let g : ℝ → ℝ := v ∘ path
  have huf : ContDiffAt ℝ 2 f 0 := (hz.symm ▸ hu).comp 0 hp.contDiffAt
  have hvg : ContDiffAt ℝ 2 g 0 := (hz.symm ▸ hv).comp 0 hp.contDiffAt
  have hmx : IsLocalMax (fun t => f t - g t) 0 :=
    (hz.symm ▸ hm).comp_continuous hp.continuous.continuousAt
  have he : deriv (fun t => f t - g t) =ᶠ[𝓝 0] (fun t => deriv f t - deriv g t) := by
    filter_upwards [huf.eventually (by norm_num), hvg.eventually (by norm_num)] with t ht hs
    exact deriv_sub (ht.differentiableAt (by norm_num)) (hs.differentiableAt (by norm_num))
  have hsec := second_nonpos (huf.sub hvg) hmx
  rw [he.deriv_eq] at hsec
  change deriv (deriv f - deriv g) 0 ≤ 0 at hsec
  rw [deriv_sub
    ((huf.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num))
    ((hvg.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num))] at hsec
  have hline (w : E → ℝ) :
      deriv (deriv (w ∘ path)) 0 = coordinateDeriv i (coordinateDeriv i w) x := by
    have heq : deriv (w ∘ path) = fun t => coordinateDeriv i w (x + t • axis i) :=
      funext (coord_line w x i)
    rw [heq]
    rfl
  exact sub_nonpos.mp (by rwa [hline u, hline v] at hsec)

private theorem compare_closed {r : ℝ} (hr : 0 < r) {u v c : E → ℝ}
    (hu : ContDiffOn ℝ 2 u (Metric.closedBall 0 r))
    (hv : ContDiffOn ℝ 2 v (Metric.closedBall 0 r))
    (hpos : ∀ x ∈ Metric.ball (0 : E) r, 0 < c x ∧ 0 ≤ v x)
    (huP : ∀ x ∈ Metric.ball (0 : E) r, c x * (u x)^2 ≤ divergenceOperator A u x)
    (hvP : ∀ x ∈ Metric.ball (0 : E) r, divergenceOperator A v x ≤ c x * (v x)^2)
    (hb : ∀ x ∈ Metric.sphere (0 : E) r, u x ≤ v x) :
    ∀ x ∈ Metric.closedBall (0 : E) r, u x ≤ v x := by
  let w := fun x => u x - v x
  have hne : (Metric.closedBall (0 : E) r).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hr.le⟩
  obtain ⟨x, hx, hmax⟩ :=
    (isCompact_closedBall (0 : E) r).exists_isMaxOn hne (hu.continuousOn.sub hv.continuousOn)
  intro y hy
  by_contra! hvu
  have hw : 0 < w x := lt_of_lt_of_le (sub_pos.mpr hvu) (hmax hy)
  have hx' : x ∈ Metric.ball (0 : E) r := by
    rw [Metric.mem_closedBall] at hx
    by_contra! h
    have hes : x ∈ Metric.sphere (0 : E) r := Metric.mem_sphere.mpr (hx.antisymm (not_lt.mp (fun hd => h (Metric.mem_ball.mpr hd))))
    exact (not_lt_of_ge (sub_nonpos.mpr (hb x hes))) hw
  have hN : Metric.closedBall (0 : E) r ∈ 𝓝 x :=
    Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hx') Metric.ball_subset_closedBall
  have hΔ := lap_sub_nonpos (hu.contDiffAt hN) (hv.contDiffAt hN) (hmax.isLocalMax hN)
  have hc := hpos x hx'
  have huv : v x < u x := sub_pos.mp hw
  have hsq : (v x)^2 < (u x)^2 := by
    nlinarith [mul_pos (sub_pos.mpr huv) (show 0 < u x + v x by linarith [hc.2])]
  exact (not_lt_of_ge ((huP x hx').trans (hΔ.trans (hvP x hx'))))
    (mul_lt_mul_of_pos_left hsq hc.1)

private theorem compare_blowup {r : ℝ} {u v c : E → ℝ}
    (hu : ContDiffOn ℝ 2 u (Metric.ball 0 r))
    (hv : ContDiffOn ℝ 2 v (Metric.ball 0 r))
    (hpos : ∀ x ∈ Metric.ball (0 : E) r, 0 < c x ∧ 0 ≤ v x)
    (huP : ∀ x ∈ Metric.ball (0 : E) r, c x * (u x)^2 ≤ divergenceOperator A u x)
    (hvP : ∀ x ∈ Metric.ball (0 : E) r, divergenceOperator A v x ≤ c x * (v x)^2)
    (huBd : ∃ M, ∀ x ∈ Metric.ball (0 : E) r, u x ≤ M)
    (hvBlow : ∀ M : ℝ, ∃ ε > 0, ∀ x ∈ Metric.ball (0 : E) r, r - ‖x‖ < ε → M ≤ v x) :
    ∀ x ∈ Metric.ball (0 : E) r, u x ≤ v x := by
  obtain ⟨M, hM⟩ := huBd
  obtain ⟨ε, hε, hε'⟩ := hvBlow M
  intro x hx
  have hxr : ‖x‖ < r := by simpa using hx
  let ρ := (max ‖x‖ (r - ε) + r) / 2
  have hm : max ‖x‖ (r - ε) < r := max_lt hxr (by linarith)
  have hρr : ρ < r := by dsimp [ρ]; linarith
  have hxρ : ‖x‖ < ρ := by dsimp [ρ]; linarith [le_max_left ‖x‖ (r - ε)]
  have hρ : 0 < ρ := (norm_nonneg x).trans_lt hxρ
  have hρd : r - ρ < ε := by dsimp [ρ]; linarith [le_max_right ‖x‖ (r - ε)]
  have hs : Metric.closedBall (0 : E) ρ ⊆ Metric.ball 0 r := by
    intro y hy
    exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hy).trans_lt hρr)
  have hb : ∀ y ∈ Metric.sphere (0 : E) ρ, u y ≤ v y := by
    intro y hy
    have hyn : ‖y‖ = ρ := by simpa using hy
    have hy' := hs (Metric.sphere_subset_closedBall hy)
    exact (hM y hy').trans (hε' y hy' (by simpa [hyn] using hρd))
  exact compare_closed hρ (hu.mono hs) (hv.mono hs)
    (fun y hy => hpos y (hs (Metric.ball_subset_closedBall hy)))
    (fun y hy => huP y (hs (Metric.ball_subset_closedBall hy)))
    (fun y hy => hvP y (hs (Metric.ball_subset_closedBall hy))) hb x (by simpa using hxρ.le)

private theorem U_blow : ∀ M : ℝ, ∃ ε > 0, ∀ x ∈ B,
    distanceToBoundary B x < ε → M ≤ U x := by
  intro M
  let m := max M 1
  have hm : 0 < m := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨1 / (2*m), by positivity, ?_⟩
  intro x hx hxd
  have hz := z_pos hx
  have hz' : z x < 1/m := by
    rw [z_dist hx]
    calc
      _ ≤ 2 * distanceToBoundary B x := by nlinarith [sq_nonneg (distanceToBoundary B x)]
      _ < 2 * (1 / (2*m)) := mul_lt_mul_of_pos_left hxd two_pos
      _ = 1/m := by ring
  have hq : m < (z x)⁻¹ := by
    rw [← one_div, lt_div_iff₀ hz]
    rw [lt_div_iff₀ hm] at hz'
    simpa [mul_comm] using hz'
  have h1 : 1 ≤ (z x)⁻¹ := (one_le_inv₀ hz).2 (z_le_one x)
  have he : 1 ≤ Real.exp (z x)⁻¹ := Real.one_le_exp (inv_nonneg.mpr hz.le)
  have hp : (z x)⁻¹ ≤ (z x)⁻¹ ^ (4 : ℕ) := le_self_pow₀ h1 (by decide)
  unfold U F
  calc
    M ≤ m := le_max_left _ _
    _ ≤ (z x)⁻¹ := hq.le
    _ ≤ (z x)⁻¹ ^ (4 : ℕ) := hp
    _ ≤ Real.exp (z x)⁻¹ * (z x)⁻¹ ^ (4 : ℕ) := le_mul_of_one_le_left (by positivity) he
    _ ≤ _ := le_mul_of_one_le_left (by positivity) (by norm_num)

private theorem H_norm_anti {x y : E} (hx : x ∈ B) (hy : y ∈ B) (h : ‖x‖ ≤ ‖y‖) :
    H y ≤ H x := by
  apply G_mono ⟨z_pos hy, z_le_one y⟩ ⟨z_pos hx, z_le_one x⟩
  unfold z
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg (norm_nonneg y) (norm_nonneg x))]

private theorem coord_scale (u : E → ℝ) (c l : ℝ) (i : Fin 4) (x : E) :
    coordinateDeriv i (fun y => c * u (l • y)) x =
      (c*l) * coordinateDeriv i u (l • x) := by
  unfold coordinateDeriv
  simp_rw [smul_add, smul_smul, deriv_const_mul_field]
  rw [deriv_comp_mul_left l (fun t : ℝ => u (l • x + t • axis i)) 0]
  simp [smul_eq_mul, mul_assoc]

private def scaled (l : ℝ) (x : E) : ℝ := l^2 * U (l • x)

private theorem scaled_eq {l : ℝ} {x : E} (hx : l • x ∈ B) :
    divergenceOperator A (scaled l) x = H (l • x) * (scaled l x)^2 := by
  have he : divergenceOperator A (scaled l) x = l^4 * divergenceOperator A U (l • x) := by
    rw [lap_eq, lap_eq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold scaled
    rw [show coordinateDeriv i (fun y => l^2 * U (l • y)) =
      (fun y => (l^2*l) * coordinateDeriv i U (l • y)) from funext (coord_scale U (l^2) l i)]
    rw [coord_scale]
    ring
  rw [he, U_equation hx, Real.rpow_two]
  unfold scaled
  ring

private theorem scaled_smooth (l : ℝ) {D : Set E}
    (hmap : MapsTo (fun x : E => l • x) D B) :
    ContDiffOn ℝ 2 (scaled l) D := by
  have hc : ContDiff ℝ 2 (fun x : E => l • x) := by fun_prop
  exact contDiffOn_const.mul (U_smooth.comp hc.contDiffOn hmap)

private theorem scaled_mem {l : ℝ} (hl : 0 < l) {x : E}
    (hx : x ∈ Metric.ball (0 : E) l⁻¹) : l • x ∈ B := by
  apply mem_B.mpr
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hl]
  have hh : ‖x‖ < l⁻¹ := by simpa using hx
  have hi := mul_lt_mul_of_pos_left hh hl
  simpa [mul_inv_cancel₀ hl.ne'] using hi

private theorem lower_scaled {v : E → ℝ} (hv : LargeSolution B A H 2 v)
    {l : ℝ} (hl : 0 < l) (hl1 : l < 1) : ∀ x ∈ B, scaled l x ≤ v x := by
  have hlx : ∀ x ∈ B, l • x ∈ Metric.closedBall (0 : E) l := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hl]
    exact mul_le_of_le_one_right hl.le (mem_B.mp hx).le
  have hsub : Metric.closedBall (0 : E) l ⊆ B := by
    intro x hx
    exact mem_B.mpr ((show ‖x‖ ≤ l by simpa using hx).trans_lt hl1)
  obtain ⟨y, hy, hm⟩ := (isCompact_closedBall (0 : E) l).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self hl.le⟩ (U_smooth.continuousOn.mono hsub)
  have hb : ∃ R, ∀ x ∈ B, scaled l x ≤ R := by
    refine ⟨l^2 * U y, ?_⟩
    intro x hx
    exact mul_le_mul_of_nonneg_left (hm (hlx x hx)) (sq_nonneg l)
  refine compare_blowup (scaled_smooth l (fun x hx => hsub (hlx x hx))) hv.1
    (c := H) (fun x hx => ⟨H_pos hx, (hv.2.1 x hx).1.le⟩) ?_ ?_ hb ?_
  · intro x hx
    have hh := hsub (hlx x hx)
    rw [scaled_eq hh]
    have hn : ‖l • x‖ ≤ ‖x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hl]
      exact mul_le_of_le_one_left (norm_nonneg x) hl1.le
    exact mul_le_mul_of_nonneg_right (H_norm_anti hh hx hn) (sq_nonneg _)
  · intro x hx
    rw [(hv.2.1 x hx).2, Real.rpow_two]
  · intro M
    obtain ⟨ε, hε, h⟩ := hv.2.2 M
    exact ⟨ε, hε, fun x hx hxd => h x hx (by simpa [dist_B hx] using hxd)⟩

private theorem upper_scaled {v : E → ℝ} (hv : LargeSolution B A H 2 v)
    {l : ℝ} (hl : 1 < l) : ∀ x ∈ Metric.ball (0 : E) l⁻¹, v x ≤ scaled l x := by
  have hl0 : 0 < l := zero_lt_one.trans hl
  have hi : l⁻¹ < 1 := (inv_lt_one₀ hl0).mpr hl
  have hsub : Metric.closedBall (0 : E) l⁻¹ ⊆ B := by
    intro x hx
    exact mem_B.mpr ((show ‖x‖ ≤ l⁻¹ by simpa using hx).trans_lt hi)
  have hmap : MapsTo (fun x : E => l • x) (Metric.ball 0 l⁻¹) B :=
    fun _ hx => scaled_mem hl0 hx
  obtain ⟨y, hy, hm⟩ := (isCompact_closedBall (0 : E) l⁻¹).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self (inv_nonneg.mpr hl0.le)⟩ (hv.1.continuousOn.mono hsub)
  have hb : ∃ R, ∀ x ∈ Metric.ball (0 : E) l⁻¹, v x ≤ R :=
    ⟨v y, fun x hx => hm (Metric.ball_subset_closedBall hx)⟩
  refine compare_blowup (hv.1.mono (Metric.ball_subset_closedBall.trans hsub))
    (scaled_smooth l hmap) (c := H) ?_ ?_ ?_ hb ?_
  · intro x hx
    exact ⟨H_pos (hsub (Metric.ball_subset_closedBall hx)),
      mul_nonneg (sq_nonneg l) (U_pos (hmap hx)).le⟩
  · intro x hx
    rw [(hv.2.1 x (hsub (Metric.ball_subset_closedBall hx))).2, Real.rpow_two]
  · intro x hx
    rw [scaled_eq (hmap hx)]
    have hn : ‖x‖ ≤ ‖l • x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hl0]
      exact le_mul_of_one_le_left (norm_nonneg x) hl.le
    exact mul_le_mul_of_nonneg_right
      (H_norm_anti (hsub (Metric.ball_subset_closedBall hx)) (hmap hx) hn) (sq_nonneg _)
  · intro M
    obtain ⟨ε, hε, h⟩ := U_blow (M/l^2)
    refine ⟨ε/l, div_pos hε hl0, ?_⟩
    intro x hx hd
    have he : distanceToBoundary B (l • x) = l * (l⁻¹ - ‖x‖) := by
      rw [dist_B (hmap hx), norm_smul, Real.norm_eq_abs, abs_of_pos hl0, mul_sub,
        mul_inv_cancel₀ hl0.ne']
    have hh := h (l • x) (hmap hx) (by
      rw [he]
      rw [lt_div_iff₀ hl0] at hd
      simpa [mul_comm] using hd)
    unfold scaled
    rw [div_le_iff₀ (sq_pos_of_pos hl0)] at hh
    simpa [mul_comm] using hh

private theorem unique : UniqueLargeSolution B A H 2 := by
  refine ⟨U, ⟨U_smooth, fun x hx => ⟨U_pos hx, U_equation hx⟩, U_blow⟩, ?_⟩
  intro v hv x hx
  have hc : ContinuousAt (fun l : ℝ => l • x) 1 := by fun_prop
  have hUc : ContinuousAt U x := U_smooth.continuousOn.continuousAt
    (Metric.isOpen_ball.mem_nhds hx)
  have hsc : ContinuousAt (fun l : ℝ => scaled l x) 1 := by
    unfold scaled
    have hcomp : ContinuousAt (fun l : ℝ => U (l • x)) 1 :=
      hUc.comp_of_eq hc (one_smul ℝ x)
    exact (continuousAt_id.pow 2).mul hcomp
  have hT : Tendsto (fun l : ℝ => scaled l x) (𝓝 1) (𝓝 (U x)) := by
    simpa [scaled] using hsc.tendsto
  apply le_antisymm
  · have ht : Tendsto (fun l : ℝ => scaled l x) (𝓝[>] (1 : ℝ)) (𝓝 (U x)) :=
      hT.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto ht ?_
    have hm : ∀ᶠ l in 𝓝[>] (1 : ℝ), l • x ∈ B := by
      have h := hc.eventually (Metric.isOpen_ball.eventually_mem
        (show (1 : ℝ) • x ∈ B by simpa using hx))
      exact h.filter_mono nhdsWithin_le_nhds
    filter_upwards [hm, self_mem_nhdsWithin (s := Ioi (1 : ℝ))] with l hB hl
    change 1 < l at hl
    apply upper_scaled hv hl x
    rw [Metric.mem_ball, dist_zero_right, ← one_div, lt_div_iff₀ (zero_lt_one.trans hl)]
    have hh := mem_B.mp hB
    simpa [norm_smul, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hl), mul_comm] using hh
  · have ht : Tendsto (fun l : ℝ => scaled l x) (𝓝[<] (1 : ℝ)) (𝓝 (U x)) :=
      hT.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with l hl
    exact lower_scaled hv hl.1 hl.2 x hx

private theorem B_smooth : SmoothBoundary B := by
  intro x hx
  have hxn : ‖x‖ = 1 := by
    rw [frontier_B] at hx
    simpa using hx
  let g : E → ℝ := fun y => ‖y‖^2 - 1
  refine ⟨1, zero_lt_one, g, ((contDiff_norm_sq ℝ).sub contDiff_const).contDiffOn,
    by simp [g, hxn], ?_, ?_⟩
  · intro hd
    have hh := congrArg (fun f : E →L[ℝ] ℝ => f x) hd
    simp [g, fderiv_sub_const, fderiv_norm_sq_apply, innerSL_apply_apply, hxn] at hh
  · intro y _
    rw [mem_B]
    unfold g
    constructor <;> intro h
    · nlinarith [mul_pos (sub_pos.mpr h) (show 0 < 1 + ‖y‖ by positivity)]
    · by_contra! hh
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ ‖y‖ + 1 by positivity)]

private theorem A_elliptic : Elliptic B A := by
  refine ⟨1, 1, one_pos, ?_⟩
  intro x _ ξ
  have hx : (∑ i, ∑ j, A i j x * ξ i * ξ j) = ‖ξ‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_congr rfl
    intro i _
    simp [A, ite_mul, Finset.sum_ite_eq, sq]
  rw [hx, one_mul]
  exact ⟨le_rfl, le_rfl⟩

private theorem A_regular : CoefficientsRegular B A := by
  refine ⟨(1/2 : ℝ≥0), by norm_num, by norm_num, ?_⟩
  intro i j
  refine ⟨contDiffOn_const, 0, ?_⟩
  rw [show A i j = fun _ : E => if i = j then (1 : ℝ) else 0 from rfl]
  simp [HolderOnWith]

private theorem H_zero {x : E} (hx : x ∈ frontier B) : H x = 0 := by
  rw [frontier_B] at hx
  have hxn : ‖x‖ = 1 := by simpa using hx
  simp [H, z, G, hxn, expNegInvGlue.zero]

private theorem counterexample :
    ¬ (type_of% @OMA.S_arxiv_2108_09089.main) := by
  intro h
  obtain ⟨ω, r, he, hd⟩ := h (n := 4) (by decide) B A H 2 (by norm_num)
    Metric.isOpen_ball ((convex_ball (0 : E) 1).isConnected
      ⟨0, Metric.mem_ball_self zero_lt_one⟩) Metric.isBounded_ball
    B_smooth A_elliptic A_regular (fun _ => H_pos) (fun _ => H_zero)
    ⟨fun _ => 100, 1, H_admissible⟩ unique
  exact no_Dini he hd

end LargeSolutionCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2108_09089.main) := by
  exact LargeSolutionCounterexample.counterexample
