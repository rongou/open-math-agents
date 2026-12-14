import OMAStatements.S_mo_444307
import Mathlib

-- Problem: mo-444307
-- Upstream: https://mathoverflow.net/questions/444307
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_444307

open Set MeasureTheory Filter Metric OMA.S_mo_444307
open scoped ContDiff ENNReal Topology

lemma not_integrable_pole {A B r : ℝ} (hA : A ≠ 0) (hr : 0 < r) :
    ¬ IntegrableOn (fun x : ℝ => A / x ^ 2 + B / x) (Ioo 0 r) := by
  intro h
  let μ := (volume : Measure ℝ).restrict (Ioo 0 r)
  have hmem : ∀ᵐ x ∂μ, x ∈ Ioo (0 : ℝ) r := ae_restrict_mem measurableSet_Ioo
  have hmul : Integrable (fun x : ℝ => x * (A / x ^ 2 + B / x)) μ :=
    h.bdd_mul (continuous_id.aestronglyMeasurable (μ := μ)) (by
      filter_upwards [hmem] with x hx
      exact (Real.norm_of_nonneg hx.1.le).trans_le hx.2.le)
  have hsub := hmul.sub (integrable_const (μ := μ) B)
  have hInv : IntegrableOn (fun x : ℝ => x⁻¹) (Ioo 0 r) := by
    refine (hsub.const_mul A⁻¹).congr ?_
    filter_upwards [hmem] with x hx
    change A⁻¹ * (x * (A / x ^ 2 + B / x) - B) = x⁻¹
    field_simp [hx.1.ne', hA]
    ring
  have hpow : IntegrableOn (fun x : ℝ => x ^ (-1 : ℝ)) (Ioo 0 r) := by
    simpa only [Real.rpow_neg_one] using hInv
  exact (lt_irrefl (-1 : ℝ)) ((intervalIntegral.integrableOn_Ioo_rpow_iff hr).mp hpow)

lemma perturbed_bump {m z : ℝ × ℝ} (b : ContDiffBump m) (hz : z ∈ ball m b.rIn)
    (α β γ c : ℝ) :
    perturbed α β γ c b z = γ * (γ + 1) / z.1 ^ 2 +
      (-(α * c ^ (-1 / β) * γ)) / z.1 := by
  have hball : ball m b.rIn ∈ 𝓝 z := isOpen_ball.mem_nhds hz
  have hx : dx b =ᶠ[𝓝 z] (fun _ => 0) := by
    filter_upwards [hball] with w hw
    simp [dx, (b.eventuallyEq_one_of_mem_ball hw).fderiv_eq (𝕜 := ℝ)]
  have hy : dy b =ᶠ[𝓝 z] (fun _ => 0) := by
    filter_upwards [hball] with w hw
    simp [dy, (b.eventuallyEq_one_of_mem_ball hw).fderiv_eq (𝕜 := ℝ)]
  have hxx : dx (dx b) z = 0 := by simp [dx, hx.fderiv_eq (𝕜 := ℝ)]
  have hxy : dx (dy b) z = 0 := by simp [dx, hy.fderiv_eq (𝕜 := ℝ)]
  have hyy : dy (dy b) z = 0 := by simp [dy, hy.fderiv_eq (𝕜 := ℝ)]
  simp only [perturbed, hxx, hxy, hyy, hx.eq_of_nhds, hy.eq_of_nhds,
    (b.eventuallyEq_one_of_mem_ball hz).eq_of_nhds, Pi.one_apply, mul_zero, zero_mul,
    mul_one, zero_add, sub_zero, zero_sub, add_zero, div_eq_mul_inv]
  ring

end OMA.Aux_mo_444307

open Set MeasureTheory Metric OMA.S_mo_444307 OMA.Aux_mo_444307 in
open scoped ContDiff ENNReal in
theorem OMA.solution : type_of% @OMA.S_mo_444307.main := by
  intro α β γ c a hα _ hγ hγ' _ ha p hp
  let m : ℝ × ℝ := (0, 1 / 2)
  have hleft : (1 / (α - 1)) * a ^ (1 - α) < 0 :=
    mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg zero_lt_one (sub_neg.mpr hα))
      (Real.rpow_pos_of_pos ha _)
  have hm : m ∈ modelDomain α a :=
    ⟨hleft, by norm_num [m], by norm_num [m]⟩
  have hopen : IsOpen (modelDomain α a) := isOpen_Ioi.prod isOpen_Ioo
  obtain ⟨δ, hδ, hδD⟩ := Metric.isOpen_iff.mp hopen m hm
  let r := δ / 4
  have hr : 0 < r := by dsimp [r]; positivity
  let b : ContDiffBump m := ⟨r, 2 * r, hr, by linarith⟩
  have hsupp : tsupport b ⊆ modelDomain α a := by
    rw [b.tsupport_eq]
    intro z hz
    apply hδD
    exact (mem_closedBall.mp hz).trans_lt (by change 2 * r < δ; dsimp [r]; linarith)
  refine ⟨b, b.contDiff, b.hasCompactSupport, hsupp, ?_⟩
  intro hpD
  let s := Ioo (0 : ℝ) r
  let t := Ioo (m.2 - r) (m.2 + r)
  have hrect : s ×ˢ t ⊆ ball m r := by
    change s ×ˢ t ⊆ ball (m.1, m.2) r
    rw [← ball_prod_same]
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    change x ∈ Ioo 0 r at hx
    change y ∈ Ioo (m.2 - r) (m.2 + r) at hy
    refine ⟨?_, ?_⟩
    · rw [mem_ball, Real.dist_eq, show m.1 = 0 from rfl, sub_zero, abs_of_pos hx.1]
      exact hx.2
    · rw [mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hrectD : s ×ˢ t ⊆ modelDomain α a := by
    intro z hz
    apply hδD
    exact (mem_ball.mp (hrect hz)).trans (by dsimp [r]; linarith)
  have hprod : MemLp (perturbed α β γ c b) p
      (((volume : Measure ℝ).restrict s).prod ((volume : Measure ℝ).restrict t)) := by
    rw [Measure.prod_restrict]
    exact hpD.mono_measure (Measure.restrict_mono hrectD le_rfl)
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict s) := by dsimp [s]; infer_instance
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict t) := by dsimp [t]; infer_instance
  have hInt := memLp_one_iff_integrable.mp (hprod.mono_exponent hp)
  have : (ae ((volume : Measure ℝ).restrict t)).NeBot := by
    rw [ae_neBot, ne_eq, Measure.restrict_eq_zero, Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have ht : ∀ᵐ y ∂((volume : Measure ℝ).restrict t), y ∈ t :=
    ae_restrict_mem measurableSet_Ioo
  obtain ⟨y, hyInt, hyt⟩ := (hInt.prod_left_ae.and ht).exists
  have hγ1 : γ + 1 ≠ 0 := by
    intro h
    exact hγ' (by linarith)
  refine not_integrable_pole (B := -(α * c ^ (-1 / β) * γ)) (mul_ne_zero hγ hγ1) hr ?_
  refine hyInt.congr ?_
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := s) measurableSet_Ioo] with x hx
  exact perturbed_bump b (hrect ⟨hx, hyt⟩) α β γ c
