import OMAStatements.S_mo_335325
import Mathlib

/-!
# Proof of MO335325: Total mass of the charge induced on a surface by balayage

Proves existence of the equilibrium probability measure `(ω, c)` and positive balayage `ν`
on `∂Ω` for a smooth bounded domain `Ω ⊆ ℝ³`, proves positivity and uniqueness of any
signed balayage `ν`, and establishes `(ν.totalVariation Set.univ).toReal = q * c⁻¹ * ∫ y, ‖z - y‖⁻¹ ∂ω`.
-/

namespace MO335325

section SphereAndGeom
open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Metric Set Filter
open OMA.S_mo_335325

section HouseholderAndCylindrical

/-- First standard basis vector `e₀ = (1, 0, 0)` in `Space = EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def e0 : Space := WithLp.toLp 2 ![1, 0, 0]

lemma norm_e0 : ‖e0‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [e0, Fin.sum_univ_three]

lemma e0_apply_zero : e0 0 = 1 := rfl
lemma e0_apply_one : e0 1 = 0 := rfl
lemma e0_apply_two : e0 2 = 0 := rfl

/-- Householder reflection sending any vector `v : Space` to `‖v‖ • e0`. -/
lemma exists_orth_map_eq_smul_e0 (v : Space) :
    ∃ U : Space ≃ₗᵢ[ℝ] Space, U v = ‖v‖ • e0 := by
  by_cases hv : v = ‖v‖ • e0
  · exact ⟨LinearIsometryEquiv.refl ℝ Space, hv⟩
  · let w : Space := v - ‖v‖ • e0
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr hv
    have hwnorm_ne : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw_ne
    let u : Space := ‖w‖⁻¹ • w
    have hu_norm : ‖u‖ = 1 := by
      simp [u, norm_smul, hwnorm_ne]
    have hu_inner : inner ℝ u u = 1 := by
      rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
    let f : Space →ₗ[ℝ] Space :=
      { toFun := fun x => x - (2 * inner ℝ u x) • u
        map_add' := fun x y => by
          rw [inner_add_right, mul_add, add_smul]
          abel
        map_smul' := fun r x => by
          change r • x - (2 * inner ℝ u (r • x)) • u = r • (x - (2 * inner ℝ u x) • u)
          have h1 : ∀ (a b : ℝ) (v : Space), (2 * (a * b)) • v = a • (2 * b) • v := fun a b v => by
            rw [smul_smul]; congr 1; ring
          rw [real_inner_smul_right, smul_sub, h1] }
    have hf_inv : ∀ x, f (f x) = x := fun x => by
      change (x - (2 * inner ℝ u x) • u) - (2 * inner ℝ u (x - (2 * inner ℝ u x) • u)) • u = x
      rw [inner_sub_right, real_inner_smul_right, hu_inner, mul_one]
      have : (2 * (inner ℝ u x - 2 * inner ℝ u x)) • u = -(2 * inner ℝ u x) • u := by
        congr 1; ring
      rw [this, neg_smul, sub_neg_eq_add, sub_add_cancel]
    have hf_norm : ∀ x, ‖f x‖ = ‖x‖ := fun x => by
      have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
        change ‖x - (2 * inner ℝ u x) • u‖ ^ 2 = ‖x‖ ^ 2
        rw [norm_sub_sq_real, norm_smul, hu_norm, mul_one, Real.norm_eq_abs, sq_abs,
          real_inner_smul_right, real_inner_comm]
        ring
      nlinarith [norm_nonneg (f x), norm_nonneg x]
    let e : Space ≃ₗ[ℝ] Space := LinearEquiv.ofInvolutive f hf_inv
    let U : Space ≃ₗᵢ[ℝ] Space := { e with norm_map' := hf_norm }
    refine ⟨U, ?_⟩
    change v - (2 * inner ℝ u v) • u = ‖v‖ • e0
    have hnorm_eq : ‖‖v‖ • e0‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [norm_smul, norm_e0, mul_one, Real.norm_eq_abs, sq_abs]
    have h2wv : 2 * inner ℝ w v = ‖w‖ ^ 2 := by
      have h1 : ‖‖v‖ • e0‖ ^ 2 = ‖v - w‖ ^ 2 := by
        congr 1; simp [w]
      rw [hnorm_eq, norm_sub_sq_real] at h1
      rw [real_inner_comm]
      linarith
    have hcoeff : (2 * inner ℝ u v) • u = w := by
      have h1 : inner ℝ u v = ‖w‖⁻¹ * inner ℝ w v := by
        simp [u, real_inner_smul_left]
      rw [h1, show 2 * (‖w‖⁻¹ * inner ℝ w v) = ‖w‖⁻¹ * (2 * inner ℝ w v) by ring, h2wv]
      simp only [u, smul_smul]
      have : ‖w‖⁻¹ * ‖w‖ ^ 2 * ‖w‖⁻¹ = 1 := by field_simp [hwnorm_ne]
      rw [this, one_smul]
    rw [hcoeff]
    simp [w]

/-- Cylindrical measurable equivalence `Space ≃ᵐ ℝ × EuclideanSpace ℝ (Fin 2)` splitting off
    coordinate `0` and preserving Lebesgue `volume`. -/
noncomputable def cylEquiv : Space ≃ᵐ ℝ × EuclideanSpace ℝ (Fin 2) :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)))

lemma measurePreserving_cylEquiv : MeasurePreserving cylEquiv volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have h2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0) volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h3 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin 2)
  exact ((MeasurePreserving.id volume).prod h3).comp (h2.comp h1)

lemma cylEquiv_fst (x : Space) : (cylEquiv x).1 = x.ofLp 0 := rfl

lemma cylEquiv_snd (x : Space) (i : Fin 2) : ((cylEquiv x).2).ofLp i = x.ofLp i.succ := rfl

lemma cylEquiv_norm_sq (x : Space) :
    ‖x‖ ^ 2 = (cylEquiv x).1 ^ 2 + ‖(cylEquiv x).2‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
    cylEquiv_fst, cylEquiv_snd]
  have h1 : Fin.succ (0 : Fin 2) = (1 : Fin 3) := rfl
  have h2 : Fin.succ (1 : Fin 2) = (2 : Fin 3) := rfl
  rw [h1, h2]; ring

lemma cylEquiv_dist_smul_e0_sq (x : Space) (s : ℝ) :
    ‖x - s • e0‖ ^ 2 = ((cylEquiv x).1 - s) ^ 2 + ‖(cylEquiv x).2‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, Fin.sum_univ_two, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    Real.norm_eq_abs, sq_abs, e0_apply_zero, e0_apply_one, e0_apply_two, mul_one, mul_zero,
    sub_zero, cylEquiv_fst, cylEquiv_snd]
  have h1 : Fin.succ (0 : Fin 2) = (1 : Fin 3) := rfl
  have h2 : Fin.succ (1 : Fin 2) = (2 : Fin 3) := rfl
  rw [h1, h2]; ring

/-- Constant `C_{S¹}` = surface measure of the unit circle in `ℝ²` from `volume.toSphere`. -/
noncomputable def circleMeasureConst : ℝ≥0∞ :=
  (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere Set.univ

/-- 2D polar integral of a radial nonnegative function over `Metric.ball 0 L` in `ℝ²`. -/
lemma lintegral_ball_fin2_radial {L : ℝ} (hL : 0 ≤ L) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ p in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) L, f ‖p‖ =
      circleMeasureConst * ∫⁻ r in Set.Ioo 0 L, ENNReal.ofReal r * f r := by
  by_cases hL0 : L = 0
  · subst hL0; simp
  have hLpos : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
  have hmp := Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure (EuclideanSpace ℝ (Fin 2)))
  set σ := (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere
  set ν := Measure.volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1)
  let e : ↥({(0 : EuclideanSpace ℝ (Fin 2))}ᶜ : Set _) ≃ᵐ
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × Set.Ioi (0 : ℝ)) :=
    (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 2))).toMeasurableEquiv
  -- Restrict to `{0}ᶜ` and pull back via `Subtype.val`
  let B0 : Set (EuclideanSpace ℝ (Fin 2)) :=
    Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) L ∩ ({(0 : EuclideanSpace ℝ (Fin 2))}ᶜ : Set _)
  have hdiff : (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) L : Set (EuclideanSpace ℝ (Fin 2))) =ᵐ[volume] B0 := by
    rw [ae_eq_set]
    refine ⟨?_, ?_⟩
    · refine measure_mono_null (fun x hx => ?_) (measure_singleton (0 : EuclideanSpace ℝ (Fin 2)))
      by_contra hne
      exact hx.2 ⟨hx.1, hne⟩
    · exact measure_mono_null (fun x hx => absurd hx.1.1 hx.2) measure_empty
  rw [Measure.restrict_congr_set hdiff, ← lintegral_indicator (measurableSet_ball.inter (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin 2))).compl)]
  have hcompl_ind :
      ∫⁻ p : EuclideanSpace ℝ (Fin 2), B0.indicator (fun p => f ‖p‖) p =
      ∫⁻ p in ({(0 : EuclideanSpace ℝ (Fin 2))}ᶜ : Set (EuclideanSpace ℝ (Fin 2))),
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) L).indicator (fun p => f ‖p‖) p := by
    rw [← lintegral_indicator (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin 2))).compl]
    congr 1; funext p
    by_cases h0 : p = 0 <;> by_cases hb : p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) L <;> simp [B0, h0, hb]
  rw [hcompl_ind, ← lintegral_subtype_comap (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin 2))).compl]
  -- Change variables via `e : ({0}ᶜ) ≃ᵐ sphere × Ioi 0`
  have hcomp_eq :
      ∫⁻ z : ↥({(0 : EuclideanSpace ℝ (Fin 2))}ᶜ : Set (EuclideanSpace ℝ (Fin 2))),
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) L).indicator (fun p => f ‖p‖) z.val
          ∂(Measure.comap Subtype.val volume) =
      ∫⁻ q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × Set.Ioi (0 : ℝ),
        (Set.Ioo (0 : ℝ) L).indicator (fun r => f r) q.2.val ∂(σ.prod ν) := by
    have h1 := hmp.lintegral_comp_emb e.measurableEmbedding
      (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × Set.Ioi (0 : ℝ) =>
        (Set.Ioo (0 : ℝ) L).indicator (fun r => f r) q.2.val)
    rw [← h1]
    congr 1; funext z
    have hnorm : ((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 2)) z).2 : ℝ) = ‖z.val‖ := by
      simp [homeomorphUnitSphereProd]
    have hzpos : 0 < ‖z.val‖ := norm_pos_iff.mpr z.property
    by_cases hlt : ‖z.val‖ < L
    · have hmem1 : z.val ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) L := by
        simpa [Metric.mem_ball, dist_zero_right] using hlt
      have hmem2 : ((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 2)) z).2 : ℝ) ∈ Set.Ioo (0 : ℝ) L :=
        ⟨hnorm.symm ▸ hzpos, hnorm.symm ▸ hlt⟩
      rw [Set.indicator_of_mem hmem1, Set.indicator_of_mem hmem2, hnorm]
    · have hmem1 : z.val ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) L := by
        simpa [Metric.mem_ball, dist_zero_right] using hlt
      have hmem2 : ((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 2)) z).2 : ℝ) ∉ Set.Ioo (0 : ℝ) L :=
        fun h => hlt (hnorm ▸ h.2)
      rw [Set.indicator_of_notMem hmem1, Set.indicator_of_notMem hmem2]
  rw [hcomp_eq]
  -- Evaluate product integral over `σ × ν`
  have hmeas_g : Measurable (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × Set.Ioi (0 : ℝ) =>
      (Set.Ioo (0 : ℝ) L).indicator (fun r => f r) q.2.val) :=
    (hf.indicator measurableSet_Ioo).comp (measurable_subtype_coe.comp measurable_snd)
  rw [lintegral_prod _ hmeas_g.aemeasurable]
  simp only [lintegral_const, circleMeasureConst]
  rw [mul_comm]
  congr 1
  -- Evaluate `∫⁻ r : Ioi 0, (Ioo 0 L).indicator f r.val ∂ν`
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1 = 1 := by
    rw [finrank_euclideanSpace_fin]
  have hν_eq : ν = (Measure.comap Subtype.val volume).withDensity
      (fun r : Set.Ioi (0 : ℝ) => ENNReal.ofReal r.val) := by
    simp only [ν, Measure.volumeIoiPow, hfin, pow_one]
  have hmeas_ind : Measurable (fun y : Set.Ioi (0 : ℝ) => (Set.Ioo (0 : ℝ) L).indicator (fun r => f r) y.val) :=
    (hf.indicator measurableSet_Ioo).comp measurable_subtype_coe
  rw [hν_eq, lintegral_withDensity_eq_lintegral_mul _ measurable_subtype_coe.ennreal_ofReal hmeas_ind]
  have hsub_ind : ∀ r : Set.Ioi (0 : ℝ),
      ENNReal.ofReal r.val * (Set.Ioo (0 : ℝ) L).indicator (fun t => f t) r.val =
      (Set.Ioo (0 : ℝ) L).indicator (fun t => ENNReal.ofReal t * f t) r.val := fun r => by
    by_cases hr : r.val ∈ Set.Ioo (0 : ℝ) L
    · rw [Set.indicator_of_mem hr, Set.indicator_of_mem hr]
    · rw [Set.indicator_of_notMem hr, Set.indicator_of_notMem hr, mul_zero]
  simp only [Pi.mul_apply]
  rw [lintegral_congr hsub_ind]
  rw [lintegral_subtype_comap measurableSet_Ioi (fun t => (Set.Ioo (0 : ℝ) L).indicator (fun t => ENNReal.ofReal t * f t) t)]
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
  congr 1; funext t
  by_cases h1 : t ∈ Set.Ioi (0 : ℝ) <;> by_cases h2 : t ∈ Set.Ioo (0 : ℝ) L
  · simp [h1, h2]
  · simp [h1, h2]
  · exfalso; exact h1 h2.1
  · simp [h1, h2]

lemma circleMeasureConst_pos : 0 < circleMeasureConst := by
  have h := lintegral_ball_fin2_radial (L := 1) zero_le_one (fun _ => 1) measurable_const
  simp only [lintegral_const, Measure.restrict_apply_univ, one_mul, mul_one] at h
  have hvol_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin 2))) (Metric.ball 0 1) :=
    Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one
  rw [h] at hvol_pos
  exact pos_of_mul_pos_left hvol_pos (by simp)

lemma circleMeasureConst_ne_top : circleMeasureConst ≠ ⊤ :=
  measure_ne_top _ _

/-- Elementary 1D `lintegral` evaluation via `intervalIntegral`. -/
lemma lintegral_Ioo_ofReal_eq_intervalIntegral {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg_nn : ∀ x ∈ Set.Ioo a b, 0 ≤ g x) (hg_int : IntervalIntegrable g volume a b) :
    ∫⁻ x in Set.Ioo a b, ENNReal.ofReal (g x) = ENNReal.ofReal (∫ x in a..b, g x) := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal (hg_int.1)
      (by
        have hne : ∀ᵐ x : ℝ ∂volume, x ≠ b := by rw [ae_iff]; simp
        filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with x hx hneb
        exact hg_nn x ⟨hx.1, lt_of_le_of_ne hx.2 hneb⟩),
    intervalIntegral.integral_of_le hab]

/-- 2D ball integral of `1` gives `circleMeasureConst * ofReal (L^2 / 2)`. -/
lemma volume_ball_fin2_eq {L : ℝ} (hL : 0 ≤ L) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))) (Metric.ball 0 L) =
      circleMeasureConst * ENNReal.ofReal (L ^ 2 / 2) := by
  have h := lintegral_ball_fin2_radial hL (fun _ => 1) measurable_const
  simp only [lintegral_const, Measure.restrict_apply_univ, one_mul, mul_one] at h
  rw [h]; congr 1
  rw [lintegral_Ioo_ofReal_eq_intervalIntegral hL (fun r hr => hr.1.le)
    (continuous_id.intervalIntegrable 0 L)]
  have hint : ∫ r in (0 : ℝ)..L, r = L ^ 2 / 2 := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r : ℝ => r ^ 2 / 2)
      (f' := fun r : ℝ => r) (a := 0) (b := L)
      (fun x _ => by
        have h1 := (hasDerivAt_pow 2 x).div_const 2
        simpa using h1)
      (continuous_id.intervalIntegrable 0 L)
    rw [this]; ring
  rw [hint]

/-- 2D ball integral of `(a^2 + ‖p‖^2)^{-1/2}` over `B_2(0, L)`. -/
lemma lintegral_ball_fin2_inv_sqrt {a L : ℝ} (ha : 0 ≤ a) (hL : 0 ≤ L) :
    ∫⁻ p in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) L,
      ENNReal.ofReal (Real.sqrt (a ^ 2 + ‖p‖ ^ 2))⁻¹ =
    circleMeasureConst * ENNReal.ofReal (Real.sqrt (a ^ 2 + L ^ 2) - a) := by
  have hf' : Measurable (fun r : ℝ => ENNReal.ofReal (Real.sqrt (a ^ 2 + r ^ 2))⁻¹) :=
    ((continuous_const.add (continuous_pow 2)).sqrt.measurable.inv).ennreal_ofReal
  rw [lintegral_ball_fin2_radial hL (fun r => ENNReal.ofReal (Real.sqrt (a ^ 2 + r ^ 2))⁻¹) hf']
  congr 1
  have hmul : ∀ r ∈ Set.Ioo (0 : ℝ) L,
      ENNReal.ofReal r * ENNReal.ofReal (Real.sqrt (a ^ 2 + r ^ 2))⁻¹ =
      ENNReal.ofReal (r / Real.sqrt (a ^ 2 + r ^ 2)) := fun r hr => by
    rw [← ENNReal.ofReal_mul hr.1.le, div_eq_mul_inv]
  rw [setLIntegral_congr_fun measurableSet_Ioo hmul]
  by_cases hL0 : L = 0
  · subst hL0; simp [Real.sqrt_sq ha]
  have hLpos : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
  have hderiv : ∀ r ∈ Set.Ioo (0 : ℝ) L,
      HasDerivAt (fun t : ℝ => Real.sqrt (a ^ 2 + t ^ 2)) (r / Real.sqrt (a ^ 2 + r ^ 2)) r := by
    intro r hr
    have hpos : 0 < a ^ 2 + r ^ 2 := by nlinarith [hr.1]
    have h1 := ((hasDerivAt_pow 2 r).const_add (a ^ 2)).sqrt hpos.ne'
    convert h1 using 1
    field_simp [hpos.ne', (Real.sqrt_pos.mpr hpos).ne']
    ring
  have hcont_F : ContinuousOn (fun t : ℝ => Real.sqrt (a ^ 2 + t ^ 2)) (Set.Icc 0 L) :=
    ((continuous_const.add (continuous_pow 2)).sqrt).continuousOn
  have hbound : ∀ r ∈ Set.Ioo (0 : ℝ) L, 0 ≤ r / Real.sqrt (a ^ 2 + r ^ 2) ∧
      r / Real.sqrt (a ^ 2 + r ^ 2) ≤ 1 := by
    intro r hr
    have hr0 : 0 ≤ r := hr.1.le
    have hsq : r ≤ Real.sqrt (a ^ 2 + r ^ 2) :=
      calc r = Real.sqrt (r ^ 2) := (Real.sqrt_sq hr0).symm
        _ ≤ Real.sqrt (a ^ 2 + r ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    have hpos : 0 < Real.sqrt (a ^ 2 + r ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hr.1])
    exact ⟨div_nonneg hr0 hpos.le, (div_le_one hpos).mpr hsq⟩
  have hint_g : IntervalIntegrable (fun r : ℝ => r / Real.sqrt (a ^ 2 + r ^ 2)) volume 0 L := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hL]
    refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioo_lt_top.ne)) ?_ ?_
    · exact (measurable_id.div (continuous_const.add (continuous_pow 2)).sqrt.measurable).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      rw [Real.norm_of_nonneg (hbound r hr).1]
      exact (hbound r hr).2
  rw [lintegral_Ioo_ofReal_eq_intervalIntegral hL (fun r hr => (hbound r hr).1) hint_g]
  have hftc : ∫ r in (0 : ℝ)..L, r / Real.sqrt (a ^ 2 + r ^ 2) = Real.sqrt (a ^ 2 + L ^ 2) - a := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL hcont_F
      (fun r hr => hderiv r hr) hint_g
    simpa [Real.sqrt_sq ha] using h
  rw [hftc]

/-- Exact 3D ball volume in terms of `circleMeasureConst`: `vol(B(a, R)) = C_{S¹} * (2/3) R^3`. -/
lemma volume_ball_space_eq (a : Space) {R : ℝ} (hR : 0 ≤ R) :
    volume (Metric.ball a R) = circleMeasureConst * ENNReal.ofReal (2 / 3 * R ^ 3) := by
  have htrans : volume (Metric.ball a R) = volume (Metric.ball (0 : Space) R) := by
    have hmp := measurePreserving_add_left (volume : Measure Space) a
    have hpre : (fun x : Space => a + x) ⁻¹' Metric.ball a R = Metric.ball 0 R := by
      ext x; simp [Metric.mem_ball, dist_eq_norm]
    rw [← hpre, hmp.measure_preimage measurableSet_ball.nullMeasurableSet]
  rw [htrans]
  have hcyl : volume (Metric.ball (0 : Space) R) =
      ∫⁻ x : Space, (Metric.ball (0 : Space) R).indicator (fun _ => (1 : ℝ≥0∞)) x := by
    rw [lintegral_indicator measurableSet_ball, lintegral_const, Measure.restrict_apply_univ, one_mul]
  rw [hcyl]
  let S0 : Set (ℝ × EuclideanSpace ℝ (Fin 2)) :=
    {q | q.1 ∈ Set.Ioo (-R) R ∧ q.2 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (R ^ 2 - q.1 ^ 2))}
  have hcomp := measurePreserving_cylEquiv.lintegral_comp_emb cylEquiv.measurableEmbedding
    (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => S0.indicator (fun _ => (1 : ℝ≥0∞)) p)
  have hmatch : ∀ x : Space,
      (Metric.ball (0 : Space) R).indicator (fun _ => (1 : ℝ≥0∞)) x =
      S0.indicator (fun _ => (1 : ℝ≥0∞)) (cylEquiv x) := fun x => by
    have hiff : x ∈ Metric.ball (0 : Space) R ↔ cylEquiv x ∈ S0 := by
      simp only [S0, Metric.mem_ball, dist_zero_right, Set.mem_ofPred_eq, mem_Ioo]
      have hsq := cylEquiv_norm_sq x
      constructor
      · intro hx
        have hlt : (cylEquiv x).1 ^ 2 + ‖(cylEquiv x).2‖ ^ 2 < R ^ 2 := by
          rw [← hsq]; exact sq_lt_sq' (by linarith [norm_nonneg x]) hx
        have hz1 : -R < (cylEquiv x).1 ∧ (cylEquiv x).1 < R := by
          have : (cylEquiv x).1 ^ 2 < R ^ 2 := by nlinarith [sq_nonneg ‖(cylEquiv x).2‖]
          exact abs_lt.mp (by rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hR]; exact Real.sqrt_lt_sqrt (sq_nonneg _) this)
        refine ⟨hz1, ?_⟩
        rw [← Real.sqrt_sq (norm_nonneg _)]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
      · rintro ⟨⟨hz1, hz2⟩, hp⟩
        have hpos : 0 ≤ R ^ 2 - (cylEquiv x).1 ^ 2 := by nlinarith
        have hpsq : ‖(cylEquiv x).2‖ ^ 2 < R ^ 2 - (cylEquiv x).1 ^ 2 := by
          have := sq_lt_sq' (by linarith [norm_nonneg (cylEquiv x).2, Real.sqrt_nonneg (R ^ 2 - (cylEquiv x).1 ^ 2)]) hp
          rwa [Real.sq_sqrt hpos] at this
        have hlt : ‖x‖ ^ 2 < R ^ 2 := by linarith
        nlinarith [norm_nonneg x]
    by_cases h : x ∈ Metric.ball (0 : Space) R
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.mp h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hiff.mpr h)]
  simp_rw [hmatch]
  rw [hcomp]
  have hmeas_S : MeasurableSet S0 := by
    have h1 : MeasurableSet {q : ℝ × EuclideanSpace ℝ (Fin 2) | q.1 ∈ Set.Ioo (-R) R} :=
      measurableSet_Ioo.preimage measurable_fst
    have h2 : MeasurableSet {q : ℝ × EuclideanSpace ℝ (Fin 2) |
        ‖q.2‖ < Real.sqrt (R ^ 2 - q.1 ^ 2)} :=
      measurableSet_lt (continuous_norm.comp continuous_snd).measurable
        ((continuous_const.sub (continuous_pow 2)).sqrt.comp continuous_fst).measurable
    convert h1.inter h2 using 1
    ext q; simp [S0, Metric.mem_ball, dist_zero_right]
  rw [Measure.volume_eq_prod, lintegral_prod _ (measurable_const.indicator hmeas_S).aemeasurable]
  have hinner : ∀ z : ℝ,
      ∫⁻ p : EuclideanSpace ℝ (Fin 2), S0.indicator (fun _ => (1 : ℝ≥0∞)) (z, p) =
      (Set.Ioo (-R) R).indicator (fun t => circleMeasureConst * ENNReal.ofReal ((R ^ 2 - t ^ 2) / 2)) z := by
    intro z
    by_cases hz : z ∈ Set.Ioo (-R) R
    · simp only [hz, indicator_of_mem]
      have hsub : ∀ p : EuclideanSpace ℝ (Fin 2),
          S0.indicator (fun _ => (1 : ℝ≥0∞)) (z, p) =
          (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (R ^ 2 - z ^ 2))).indicator
            (fun _ => (1 : ℝ≥0∞)) p := fun p => by
        by_cases hp : p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (R ^ 2 - z ^ 2))
        · rw [Set.indicator_of_mem (show (z, p) ∈ S0 from ⟨hz, hp⟩), Set.indicator_of_mem hp]
        · rw [Set.indicator_of_notMem (show (z, p) ∉ S0 from fun h => hp h.2), Set.indicator_of_notMem hp]
      simp_rw [hsub]
      rw [lintegral_indicator measurableSet_ball, lintegral_const, Measure.restrict_apply_univ, one_mul,
        volume_ball_fin2_eq (Real.sqrt_nonneg _), Real.sq_sqrt (by nlinarith [hz.1, hz.2])]
    · rw [Set.indicator_of_notMem hz]
      have hzero : ∀ p : EuclideanSpace ℝ (Fin 2), S0.indicator (fun _ => (1 : ℝ≥0∞)) (z, p) = 0 :=
        fun p => Set.indicator_of_notMem (show (z, p) ∉ S0 from fun h => hz h.1) _
      simp_rw [hzero, lintegral_zero]
  simp_rw [hinner]
  have hmeas_poly : Measurable (fun t : ℝ => ENNReal.ofReal ((R ^ 2 - t ^ 2) / 2)) :=
    ((continuous_const.sub (continuous_pow 2)).div_const 2).measurable.ennreal_ofReal
  rw [lintegral_indicator measurableSet_Ioo, lintegral_const_mul _ hmeas_poly]
  congr 1
  have hint_poly : IntervalIntegrable (fun t : ℝ => (R ^ 2 - t ^ 2) / 2) volume (-R) R :=
    ((continuous_const.sub (continuous_pow 2)).div_const 2).intervalIntegrable (-R) R
  rw [lintegral_Ioo_ofReal_eq_intervalIntegral (g := fun t : ℝ => (R ^ 2 - t ^ 2) / 2)
    (by linarith) (fun z hz => by nlinarith [hz.1, hz.2]) hint_poly]
  have hint : ∫ z in (-R)..R, (R ^ 2 - z ^ 2) / 2 = 2 / 3 * R ^ 3 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun z : ℝ => (R ^ 2 * z - z ^ 3 / 3) / 2)
      (f' := fun z : ℝ => (R ^ 2 - z ^ 2) / 2) (a := -R) (b := R)
      (fun z _ => by
        have h1 : HasDerivAt (fun t : ℝ => (R ^ 2 * t - t ^ 3 / 3) / 2)
            ((R ^ 2 * 1 - ((3 : ℕ) : ℝ) * z ^ (3 - 1) / 3) / 2) z :=
          (((hasDerivAt_id z).const_mul (R ^ 2)).sub ((hasDerivAt_pow 3 z).div_const 3)).div_const 2
        rw [show (R ^ 2 * 1 - ((3 : ℕ) : ℝ) * z ^ (3 - 1) / 3) / 2 = (R ^ 2 - z ^ 2) / 2 by norm_num] at h1
        exact h1)
      (((continuous_const.sub (continuous_pow 2)).div_const 2).intervalIntegrable (-R) R)
    rw [h]; ring
  rw [hint]

/-- Exact 1D radial-slice integral `∫_{-R}^R (√(R^2 + s^2 - 2sz) - |z - s|) dz`. -/
lemma integral_newton_slice {R s : ℝ} (hR : 0 < R) (hs : 0 ≤ s) :
    ∫ z in (-R)..R, (Real.sqrt ((z - s) ^ 2 + (R ^ 2 - z ^ 2)) - |z - s|) =
      if R ≤ s then 2 / 3 * R ^ 3 / s else R ^ 2 - s ^ 2 / 3 := by
  have hsimp : ∀ z : ℝ, (z - s) ^ 2 + (R ^ 2 - z ^ 2) = R ^ 2 + s ^ 2 - 2 * s * z := fun z => by ring
  simp_rw [hsimp]
  have hcont1 : Continuous (fun z : ℝ => Real.sqrt (R ^ 2 + s ^ 2 - 2 * s * z)) :=
    (continuous_const.sub (continuous_const.mul continuous_id)).sqrt
  have hcont2 : Continuous (fun z : ℝ => |z - s|) := (continuous_id.sub continuous_const).abs
  rw [intervalIntegral.integral_sub (hcont1.intervalIntegrable (-R) R) (hcont2.intervalIntegrable (-R) R)]
  -- Part B: `∫_{-R}^R |z - s| dz`
  have hint_abs : ∫ z in (-R)..R, |z - s| = if R ≤ s then 2 * R * s else R ^ 2 + s ^ 2 := by
    split_ifs with hRs
    · have heq : Set.EqOn (fun z : ℝ => |z - s|) (fun z : ℝ => s - z) (Set.uIcc (-R) R) := by
        intro z hz
        rw [Set.uIcc_of_le (by linarith)] at hz
        dsimp only; rw [abs_of_nonpos (by linarith [hz.2])]; ring
      rw [intervalIntegral.integral_congr heq]
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun z : ℝ => s * z - z ^ 2 / 2) (f' := fun z : ℝ => s - z) (a := -R) (b := R)
        (fun z _ => by
          have h1 : HasDerivAt (fun t : ℝ => s * t - t ^ 2 / 2)
              (s * 1 - ((2 : ℕ) : ℝ) * z ^ (2 - 1) / 2) z :=
            ((hasDerivAt_id z).const_mul s).sub ((hasDerivAt_pow 2 z).div_const 2)
          rw [show s * 1 - ((2 : ℕ) : ℝ) * z ^ (2 - 1) / 2 = s - z by norm_num] at h1
          exact h1)
        ((continuous_const.sub continuous_id).intervalIntegrable (-R) R)
      rw [h]; ring
    · push Not at hRs
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont2.intervalIntegrable (-R) s) (hcont2.intervalIntegrable s R)]
      have heq1 : Set.EqOn (fun z : ℝ => |z - s|) (fun z : ℝ => s - z) (Set.uIcc (-R) s) := by
        intro z hz; rw [Set.uIcc_of_le (by linarith)] at hz
        dsimp only; rw [abs_of_nonpos (by linarith [hz.2])]; ring
      have heq2 : Set.EqOn (fun z : ℝ => |z - s|) (fun z : ℝ => z - s) (Set.uIcc s R) := by
        intro z hz; rw [Set.uIcc_of_le (by linarith)] at hz
        dsimp only; exact abs_of_nonneg (by linarith [hz.1])
      rw [intervalIntegral.integral_congr heq1, intervalIntegral.integral_congr heq2]
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun z : ℝ => s * z - z ^ 2 / 2) (f' := fun z : ℝ => s - z) (a := -R) (b := s)
        (fun z _ => by
          have h' : HasDerivAt (fun t : ℝ => s * t - t ^ 2 / 2)
              (s * 1 - ((2 : ℕ) : ℝ) * z ^ (2 - 1) / 2) z :=
            ((hasDerivAt_id z).const_mul s).sub ((hasDerivAt_pow 2 z).div_const 2)
          rw [show s * 1 - ((2 : ℕ) : ℝ) * z ^ (2 - 1) / 2 = s - z by norm_num] at h'
          exact h')
        ((continuous_const.sub continuous_id).intervalIntegrable (-R) s)
      have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun z : ℝ => z ^ 2 / 2 - s * z) (f' := fun z : ℝ => z - s) (a := s) (b := R)
        (fun z _ => by
          have h' : HasDerivAt (fun t : ℝ => t ^ 2 / 2 - s * t)
              (((2 : ℕ) : ℝ) * z ^ (2 - 1) / 2 - s * 1) z :=
            ((hasDerivAt_pow 2 z).div_const 2).sub ((hasDerivAt_id z).const_mul s)
          rw [show ((2 : ℕ) : ℝ) * z ^ (2 - 1) / 2 - s * 1 = z - s by norm_num] at h'
          exact h')
        ((continuous_id.sub continuous_const).intervalIntegrable s R)
      rw [h1, h2]; ring
  -- Part A: `∫_{-R}^R √(R^2 + s^2 - 2 s z) dz`
  by_cases hs0 : s = 0
  · subst hs0
    have hnot : ¬ R ≤ 0 := not_le.mpr hR
    simp only [hnot, ↓reduceIte] at hint_abs ⊢
    rw [hint_abs]
    simp only [zero_pow two_ne_zero, add_zero, zero_mul, mul_zero, sub_zero, Real.sqrt_sq hR.le,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
  have hint_sqrt : ∫ z in (-R)..R, Real.sqrt (R ^ 2 + s ^ 2 - 2 * s * z) =
      ((R + s) ^ 3 - |R - s| ^ 3) / (3 * s) := by
    let F : ℝ → ℝ := fun z =>
      -((R ^ 2 + s ^ 2 - 2 * s * z) * Real.sqrt (R ^ 2 + s ^ 2 - 2 * s * z)) / (3 * s)
    have hF_cont : ContinuousOn F (Set.Icc (-R) R) :=
      ((((continuous_const.sub (continuous_const.mul continuous_id)).mul hcont1).neg).div_const _).continuousOn
    have hF_deriv : ∀ z ∈ Set.Ioo (-R) R,
        HasDerivAt F (Real.sqrt (R ^ 2 + s ^ 2 - 2 * s * z)) z := by
      intro z hz
      have hu_pos : 0 < R ^ 2 + s ^ 2 - 2 * s * z := by
        have : R ^ 2 + s ^ 2 - 2 * s * z = (R - s) ^ 2 + 2 * s * (R - z) := by ring
        rw [this]; nlinarith [sq_nonneg (R - s), hz.2]
      have hu : HasDerivAt (fun t : ℝ => R ^ 2 + s ^ 2 - 2 * s * t) (-(2 * s)) z := by
        have h' : HasDerivAt (fun t : ℝ => R ^ 2 + s ^ 2 - 2 * s * t) (-(2 * s * 1)) z :=
          ((hasDerivAt_id z).const_mul (2 * s)).const_sub (R ^ 2 + s ^ 2)
        convert h' using 1; ring
      have hsq : HasDerivAt (fun t : ℝ => Real.sqrt (R ^ 2 + s ^ 2 - 2 * s * t))
          (-(2 * s) / (2 * Real.sqrt (R ^ 2 + s ^ 2 - 2 * s * z))) z :=
        hu.sqrt hu_pos.ne'
      have hprod : HasDerivAt F
          (-(-(2 * s) * Real.sqrt (R ^ 2 + s ^ 2 - 2 * s * z) +
            (R ^ 2 + s ^ 2 - 2 * s * z) * (-(2 * s) / (2 * Real.sqrt (R ^ 2 + s ^ 2 - 2 * s * z)))) /
            (3 * s)) z :=
        (hu.mul hsq).neg.div_const (3 * s)
      convert hprod using 1
      set A : ℝ := Real.sqrt (R ^ 2 + s ^ 2 - 2 * s * z)
      have hsr : A ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'
      have hA2 : R ^ 2 + s ^ 2 - 2 * s * z = A ^ 2 := (Real.sq_sqrt hu_pos.le).symm
      rw [hA2]
      field_simp [hspos.ne', hsr]
      ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith) hF_cont hF_deriv
      (hcont1.intervalIntegrable (-R) R)
    rw [hftc]
    have hpos_L : R ^ 2 + s ^ 2 - 2 * s * (-R) = (R + s) ^ 2 := by ring
    have hpos_R : R ^ 2 + s ^ 2 - 2 * s * R = (R - s) ^ 2 := by ring
    simp only [F, hpos_L, hpos_R, Real.sqrt_sq (by linarith : 0 ≤ R + s), Real.sqrt_sq_eq_abs]
    have habs2 : (R - s) ^ 2 = |R - s| ^ 2 := (sq_abs (R - s)).symm
    rw [habs2]
    field_simp [hspos.ne']
    ring
  rw [hint_sqrt, hint_abs]
  split_ifs with hRs
  · rw [abs_of_nonpos (by linarith : R - s ≤ 0)]
    field_simp [hspos.ne']; ring
  · push Not at hRs
    rw [abs_of_nonneg (by linarith : 0 ≤ R - s)]
    field_simp [hspos.ne']; ring

/-- Exact 3D ball integral of `‖x - y‖⁻¹` over `Metric.ball a R` (Newton's shell theorem). -/
theorem lintegral_ball_inv_norm_eq (a y : Space) {R : ℝ} (hR : 0 < R) :
    ∫⁻ x in Metric.ball a R, ENNReal.ofReal ‖x - y‖⁻¹ =
      volume (Metric.ball a R) *
        ENNReal.ofReal (if R ≤ ‖a - y‖ then ‖a - y‖⁻¹ else 3 / (2 * R) - ‖a - y‖ ^ 2 / (2 * R ^ 3)) := by
  -- Step 1: Translate `a` to `0` (`v := y - a`, `‖v‖ = ‖a - y‖`)
  set v : Space := y - a
  have hnorm_v : ‖v‖ = ‖a - y‖ := norm_sub_rev y a
  have htrans : ∫⁻ x in Metric.ball a R, ENNReal.ofReal ‖x - y‖⁻¹ =
      ∫⁻ x in Metric.ball (0 : Space) R, ENNReal.ofReal ‖x - v‖⁻¹ := by
    have hmp := measurePreserving_add_left (volume : Measure Space) a
    rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball]
    have h1 := hmp.lintegral_comp_emb (measurableEmbedding_addLeft a)
      ((Metric.ball a R).indicator (fun x => ENNReal.ofReal ‖x - y‖⁻¹))
    rw [← h1]; congr 1; funext x
    have hmem : a + x ∈ Metric.ball a R ↔ x ∈ Metric.ball (0 : Space) R := by
      simp [Metric.mem_ball, dist_eq_norm]
    have hsub : (a + x) - y = x - v := by simp [v]; abel
    by_cases h : x ∈ Metric.ball (0 : Space) R
    · simp [h, hmem.mpr h, hsub]
    · simp [h, mt hmem.mp h]
  rw [htrans]
  -- Step 2: Rotate `v` to `s • e0` via Householder reflection `U`
  set s : ℝ := ‖v‖
  obtain ⟨U, hU⟩ := exists_orth_map_eq_smul_e0 v
  have hrot : ∫⁻ x in Metric.ball (0 : Space) R, ENNReal.ofReal ‖x - v‖⁻¹ =
      ∫⁻ x in Metric.ball (0 : Space) R, ENNReal.ofReal ‖x - s • e0‖⁻¹ := by
    have hmp := U.measurePreserving
    rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball]
    have h1 := hmp.lintegral_comp_emb U.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      ((Metric.ball (0 : Space) R).indicator (fun x => ENNReal.ofReal ‖x - s • e0‖⁻¹))
    rw [← h1]; congr 1; funext x
    have hmem : U x ∈ Metric.ball (0 : Space) R ↔ x ∈ Metric.ball (0 : Space) R := by
      simp [Metric.mem_ball, dist_zero_right, U.norm_map]
    have hsub : ‖U x - s • e0‖ = ‖x - v‖ := by
      rw [← hU, ← map_sub, U.norm_map]
    by_cases h : x ∈ Metric.ball (0 : Space) R
    · simp [h, hmem.mpr h, hsub]
    · simp [h, mt hmem.mp h]
  rw [hrot]
  -- Step 3: Cylindrical Fubini (`cylEquiv : Space ≃ᵐ ℝ × EuclideanSpace ℝ (Fin 2)`)
  rw [← lintegral_indicator measurableSet_ball]
  let S : Set (ℝ × EuclideanSpace ℝ (Fin 2)) :=
    {q | q.1 ∈ Set.Ioo (-R) R ∧ q.2 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (R ^ 2 - q.1 ^ 2))}
  have hmeas_S : MeasurableSet S := by
    have h1 : MeasurableSet {q : ℝ × EuclideanSpace ℝ (Fin 2) | q.1 ∈ Set.Ioo (-R) R} :=
      measurableSet_Ioo.preimage measurable_fst
    have h2 : MeasurableSet {q : ℝ × EuclideanSpace ℝ (Fin 2) |
        ‖q.2‖ < Real.sqrt (R ^ 2 - q.1 ^ 2)} :=
      measurableSet_lt (continuous_norm.comp continuous_snd).measurable
        ((continuous_const.sub (continuous_pow 2)).sqrt.comp continuous_fst).measurable
    convert h1.inter h2 using 1
    ext q; simp [S, Metric.mem_ball, dist_zero_right]
  have hmatch : ∀ x : Space,
      (Metric.ball (0 : Space) R).indicator (fun x => ENNReal.ofReal ‖x - s • e0‖⁻¹) x =
      S.indicator (fun q => ENNReal.ofReal (Real.sqrt ((q.1 - s) ^ 2 + ‖q.2‖ ^ 2))⁻¹) (cylEquiv x) := by
    intro x
    have hiff : x ∈ Metric.ball (0 : Space) R ↔ cylEquiv x ∈ S := by
      simp only [S, Metric.mem_ball, dist_zero_right, Set.mem_ofPred_eq, mem_Ioo]
      have hsq := cylEquiv_norm_sq x
      constructor
      · intro hx
        have hlt : (cylEquiv x).1 ^ 2 + ‖(cylEquiv x).2‖ ^ 2 < R ^ 2 := by
          rw [← hsq]; exact sq_lt_sq' (by linarith [norm_nonneg x]) hx
        have hz1 : -R < (cylEquiv x).1 ∧ (cylEquiv x).1 < R := by
          have : (cylEquiv x).1 ^ 2 < R ^ 2 := by nlinarith [sq_nonneg ‖(cylEquiv x).2‖]
          exact abs_lt.mp (by rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hR.le]; exact Real.sqrt_lt_sqrt (sq_nonneg _) this)
        refine ⟨hz1, ?_⟩
        rw [← Real.sqrt_sq (norm_nonneg _)]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
      · rintro ⟨⟨hz1, hz2⟩, hp⟩
        have hpos : 0 ≤ R ^ 2 - (cylEquiv x).1 ^ 2 := by nlinarith
        have hpsq : ‖(cylEquiv x).2‖ ^ 2 < R ^ 2 - (cylEquiv x).1 ^ 2 := by
          have := sq_lt_sq' (by linarith [norm_nonneg (cylEquiv x).2, Real.sqrt_nonneg (R ^ 2 - (cylEquiv x).1 ^ 2)]) hp
          rwa [Real.sq_sqrt hpos] at this
        have hlt : ‖x‖ ^ 2 < R ^ 2 := by linarith
        nlinarith [norm_nonneg x]
    have hdist : ‖x - s • e0‖ = Real.sqrt (((cylEquiv x).1 - s) ^ 2 + ‖(cylEquiv x).2‖ ^ 2) := by
      rw [← cylEquiv_dist_smul_e0_sq x s, Real.sqrt_sq (norm_nonneg _)]
    by_cases h : x ∈ Metric.ball (0 : Space) R
    · simp [h, hiff.mp h, hdist]
    · simp [h, mt hiff.mpr h]
  simp_rw [hmatch]
  rw [measurePreserving_cylEquiv.lintegral_comp_emb cylEquiv.measurableEmbedding]
  have hmeas_int : Measurable (S.indicator (fun q : ℝ × EuclideanSpace ℝ (Fin 2) =>
      ENNReal.ofReal (Real.sqrt ((q.1 - s) ^ 2 + ‖q.2‖ ^ 2))⁻¹)) := by
    refine Measurable.indicator ?_ hmeas_S
    have hc : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin 2) =>
        Real.sqrt ((q.1 - s) ^ 2 + ‖q.2‖ ^ 2)) :=
      (((continuous_fst.sub continuous_const).pow 2).add
        ((continuous_norm.comp continuous_snd).pow 2)).sqrt
    exact hc.measurable.inv.ennreal_ofReal
  rw [Measure.volume_eq_prod, lintegral_prod _ hmeas_int.aemeasurable]
  -- Step 4: Evaluate inner 2D polar integral for each `z ∈ (-R, R)`
  have hinner : ∀ z : ℝ,
      ∫⁻ p : EuclideanSpace ℝ (Fin 2),
        S.indicator (fun q => ENNReal.ofReal (Real.sqrt ((q.1 - s) ^ 2 + ‖q.2‖ ^ 2))⁻¹) (z, p) =
      (Set.Ioo (-R) R).indicator (fun t =>
        circleMeasureConst * ENNReal.ofReal (Real.sqrt ((t - s) ^ 2 + (R ^ 2 - t ^ 2)) - |t - s|)) z := by
    intro z
    by_cases hz : z ∈ Set.Ioo (-R) R
    · simp only [hz, indicator_of_mem]
      have hsub : ∀ p : EuclideanSpace ℝ (Fin 2),
          S.indicator (fun q => ENNReal.ofReal (Real.sqrt ((q.1 - s) ^ 2 + ‖q.2‖ ^ 2))⁻¹) (z, p) =
          (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (R ^ 2 - z ^ 2))).indicator
            (fun p => ENNReal.ofReal (Real.sqrt (|z - s| ^ 2 + ‖p‖ ^ 2))⁻¹) p := fun p => by
        rw [sq_abs]
        by_cases hp : p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (R ^ 2 - z ^ 2))
        · rw [Set.indicator_of_mem (show (z, p) ∈ S from ⟨hz, hp⟩), Set.indicator_of_mem hp]
        · rw [Set.indicator_of_notMem (fun h => hp h.2), Set.indicator_of_notMem hp]
      simp_rw [hsub]
      rw [lintegral_indicator measurableSet_ball,
        lintegral_ball_fin2_inv_sqrt (abs_nonneg _) (Real.sqrt_nonneg _),
        sq_abs, Real.sq_sqrt (by nlinarith [hz.1, hz.2])]
    · rw [Set.indicator_of_notMem hz]
      have hzero : ∀ p : EuclideanSpace ℝ (Fin 2),
          S.indicator (fun q => ENNReal.ofReal (Real.sqrt ((q.1 - s) ^ 2 + ‖q.2‖ ^ 2))⁻¹) (z, p) = 0 :=
        fun p => Set.indicator_of_notMem (show (z, p) ∉ S from fun h => hz h.1) _
      simp_rw [hzero, lintegral_zero]
  simp_rw [hinner]
  have hmeas_outer : Measurable (fun t : ℝ =>
      ENNReal.ofReal (Real.sqrt ((t - s) ^ 2 + (R ^ 2 - t ^ 2)) - |t - s|)) := by
    have hc : Continuous (fun t : ℝ => Real.sqrt ((t - s) ^ 2 + (R ^ 2 - t ^ 2)) - |t - s|) :=
      (((continuous_id.sub continuous_const).pow 2).add
        (continuous_const.sub (continuous_pow 2))).sqrt.sub (continuous_id.sub continuous_const).abs
    exact hc.measurable.ennreal_ofReal
  rw [lintegral_indicator measurableSet_Ioo, lintegral_const_mul _ hmeas_outer]
  -- Step 5: Evaluate outer 1D integral and match `volume (Metric.ball a R)`
  have hnn : ∀ z ∈ Set.Ioo (-R) R, 0 ≤ Real.sqrt ((z - s) ^ 2 + (R ^ 2 - z ^ 2)) - |z - s| := by
    intro z hz
    rw [sub_nonneg, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [hz.1, hz.2])
  have hint_c : IntervalIntegrable
      (fun z : ℝ => Real.sqrt ((z - s) ^ 2 + (R ^ 2 - z ^ 2)) - |z - s|) volume (-R) R :=
    ((((continuous_id.sub continuous_const).pow 2).add
      (continuous_const.sub (continuous_pow 2))).sqrt.sub
      (continuous_id.sub continuous_const).abs).intervalIntegrable (-R) R
  rw [lintegral_Ioo_ofReal_eq_intervalIntegral (by linarith) hnn hint_c,
    integral_newton_slice hR (norm_nonneg v), volume_ball_space_eq a hR.le, mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [← hnorm_v]
  split_ifs with hRs
  · have hspos : 0 < s := lt_of_lt_of_le hR hRs
    change 2 / 3 * R ^ 3 / s = 2 / 3 * R ^ 3 * s⁻¹
    rw [div_eq_mul_inv]
  · field_simp [hR.ne']; ring

/-- Newtonian kernel `(ENNReal.ofReal ‖x - y‖)⁻¹`, taking value `⊤` on the diagonal `x = y`. -/
noncomputable def newtonKernel (x y : Space) : ℝ≥0∞ :=
  (ENNReal.ofReal ‖x - y‖)⁻¹

/-- Continuous bounded truncation `((max ‖x - y‖ (M + 1)⁻¹))⁻¹` increasing everywhere to `newtonKernel`. -/
noncomputable def truncKernel (M : ℕ) (x y : Space) : ℝ :=
  (max ‖x - y‖ ((M + 1 : ℝ)⁻¹))⁻¹

lemma newtonKernel_symm (x y : Space) : newtonKernel x y = newtonKernel y x := by
  simp [newtonKernel, norm_sub_rev]

lemma newtonKernel_eq_ofReal_inv {x y : Space} (hxy : x ≠ y) :
    newtonKernel x y = ENNReal.ofReal ‖x - y‖⁻¹ := by
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  simp [newtonKernel, ENNReal.ofReal_inv_of_pos hpos]

lemma newtonKernel_self (x : Space) : newtonKernel x x = ⊤ := by
  simp [newtonKernel]

lemma truncKernel_nonneg (M : ℕ) (x y : Space) : 0 ≤ truncKernel M x y := by
  unfold truncKernel
  exact inv_nonneg.mpr (le_trans (by positivity) (le_max_right _ _))

lemma truncKernel_le (M : ℕ) (x y : Space) : truncKernel M x y ≤ (M + 1 : ℝ) := by
  unfold truncKernel
  have hpos : 0 < ((M + 1 : ℝ)⁻¹) := by positivity
  calc (max ‖x - y‖ ((M + 1 : ℝ)⁻¹))⁻¹
      ≤ ((M + 1 : ℝ)⁻¹)⁻¹ := inv_anti₀ hpos (le_max_right _ _)
    _ = (M + 1 : ℝ) := inv_inv _

lemma continuous_truncKernel (M : ℕ) : Continuous (fun p : Space × Space => truncKernel M p.1 p.2) := by
  unfold truncKernel
  refine Continuous.inv₀ ?_ ?_
  · exact ((continuous_fst.sub continuous_snd).norm).max continuous_const
  · intro p
    have hpos : 0 < max ‖p.1 - p.2‖ ((M + 1 : ℝ)⁻¹) := lt_of_lt_of_le (by positivity) (le_max_right _ _)
    exact hpos.ne'

lemma truncKernel_mono {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) (x y : Space) :
    truncKernel M₁ x y ≤ truncKernel M₂ x y := by
  unfold truncKernel
  have h1 : ((M₂ + 1 : ℝ)⁻¹) ≤ ((M₁ + 1 : ℝ)⁻¹) := by
    apply inv_anti₀ (by positivity)
    exact_mod_cast Nat.add_le_add_right h 1
  have hpos : 0 < max ‖x - y‖ ((M₂ + 1 : ℝ)⁻¹) := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  exact inv_anti₀ hpos (max_le_max_left _ h1)

lemma iSup_truncKernel_eq_newtonKernel (x y : Space) :
    ⨆ M : ℕ, ENNReal.ofReal (truncKernel M x y) = newtonKernel x y := by
  by_cases hxy : x = y
  · subst hxy
    rw [newtonKernel_self, eq_top_iff]
    refine le_of_forall_lt fun c hc => ?_
    obtain ⟨M, hM⟩ := exists_nat_gt c.toReal
    have hlt : c < ENNReal.ofReal (truncKernel M x x) := by
      have ht : truncKernel M x x = (M + 1 : ℝ) := by
        simp [truncKernel, max_eq_right (by positivity : (0 : ℝ) ≤ (M + 1 : ℝ)⁻¹)]
      rw [ht]
      calc c = ENNReal.ofReal c.toReal := (ENNReal.ofReal_toReal hc.ne).symm
        _ < ENNReal.ofReal (M + 1 : ℝ) := ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by linarith)
    exact lt_of_lt_of_le hlt (le_iSup (fun M => ENNReal.ofReal (truncKernel M x x)) M)
  · rw [newtonKernel_eq_ofReal_inv hxy]
    have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    apply le_antisymm
    · refine iSup_le fun M => ENNReal.ofReal_le_ofReal ?_
      exact inv_anti₀ hpos (le_max_left _ _)
    · obtain ⟨M, hM⟩ := exists_nat_gt ‖x - y‖⁻¹
      have hge : ((M + 1 : ℝ)⁻¹) ≤ ‖x - y‖ := by
        rw [inv_le_comm₀ (by positivity) hpos]
        linarith
      have heq : truncKernel M x y = ‖x - y‖⁻¹ := by
        simp [truncKernel, max_eq_left hge]
      rw [← heq]
      exact le_iSup (fun k => ENNReal.ofReal (truncKernel k x y)) M

lemma measurable_newtonKernel : Measurable (fun p : Space × Space => newtonKernel p.1 p.2) := by
  have heq : (fun p : Space × Space => newtonKernel p.1 p.2) =
      fun p => ⨆ M : ℕ, ENNReal.ofReal (truncKernel M p.1 p.2) :=
    funext fun p => (iSup_truncKernel_eq_newtonKernel p.1 p.2).symm
  rw [heq]
  exact Measurable.iSup fun M => (continuous_truncKernel M).measurable.ennreal_ofReal

lemma lintegral_ball_newtonKernel_eq (a y : Space) {R : ℝ} (hR : 0 < R) :
    ∫⁻ x in Metric.ball a R, newtonKernel x y =
      volume (Metric.ball a R) *
        ENNReal.ofReal (if R ≤ ‖a - y‖ then ‖a - y‖⁻¹ else 3 / (2 * R) - ‖a - y‖ ^ 2 / (2 * R ^ 3)) := by
  rw [← lintegral_ball_inv_norm_eq a y hR]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  have hne : ∀ᵐ x : Space ∂volume, x ≠ y := by
    rw [ae_iff]; simp
  filter_upwards [hne] with x hx
  exact newtonKernel_eq_ofReal_inv hx

/-- Mean value equality for `newtonKernel · y` on any ball not containing `y`. -/
lemma ballAvg_newtonKernel_eq (a y : Space) {R : ℝ} (hR : 0 < R) (hy : R ≤ ‖a - y‖) :
    (volume (Metric.ball a R))⁻¹ * ∫⁻ x in Metric.ball a R, newtonKernel x y =
      newtonKernel a y := by
  have hay : a ≠ y := fun h => by subst h; simp at hy; linarith
  rw [lintegral_ball_newtonKernel_eq a y hR, if_pos hy, ← mul_assoc,
    ENNReal.inv_mul_cancel (Metric.measure_ball_pos volume a hR).ne'
      (measure_ball_lt_top (x := a) (r := R)).ne, one_mul, newtonKernel_eq_ofReal_inv hay]

/-- Superharmonic ball-mean inequality for `newtonKernel · y` at EVERY `a, y : Space`, `0 < R`. -/
lemma ballAvg_newtonKernel_le (a y : Space) {R : ℝ} (hR : 0 < R) :
    (volume (Metric.ball a R))⁻¹ * ∫⁻ x in Metric.ball a R, newtonKernel x y ≤
      newtonKernel a y := by
  by_cases hay : a = y
  · subst hay; rw [newtonKernel_self]; exact le_top
  rw [lintegral_ball_newtonKernel_eq a y hR, ← mul_assoc,
    ENNReal.inv_mul_cancel (Metric.measure_ball_pos volume a hR).ne'
      (measure_ball_lt_top (x := a) (r := R)).ne, one_mul, newtonKernel_eq_ofReal_inv hay]
  split_ifs with hy
  · exact le_rfl
  · push Not at hy
    apply ENNReal.ofReal_le_ofReal
    have hspos : 0 < ‖a - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hay)
    have hdiff : ‖a - y‖⁻¹ - (3 / (2 * R) - ‖a - y‖ ^ 2 / (2 * R ^ 3)) =
        (R - ‖a - y‖) ^ 2 * (2 * R + ‖a - y‖) / (2 * R ^ 3 * ‖a - y‖) := by
      field_simp [hR.ne', hspos.ne']; ring
    have hnn : 0 ≤ (R - ‖a - y‖) ^ 2 * (2 * R + ‖a - y‖) / (2 * R ^ 3 * ‖a - y‖) := by positivity
    linarith

/-- Uniform upper bound `3 / (2 R)` on the ball average of `newtonKernel · y`. -/
lemma ballAvg_newtonKernel_le_const (a y : Space) {R : ℝ} (hR : 0 < R) :
    (volume (Metric.ball a R))⁻¹ * ∫⁻ x in Metric.ball a R, newtonKernel x y ≤
      ENNReal.ofReal (3 / (2 * R)) := by
  rw [lintegral_ball_newtonKernel_eq a y hR, ← mul_assoc,
    ENNReal.inv_mul_cancel (Metric.measure_ball_pos volume a hR).ne'
      (measure_ball_lt_top (x := a) (r := R)).ne, one_mul]
  apply ENNReal.ofReal_le_ofReal
  split_ifs with hy
  · have h1 : ‖a - y‖⁻¹ ≤ R⁻¹ := inv_anti₀ hR hy
    have h2 : R⁻¹ ≤ 3 / (2 * R) := by
      rw [inv_eq_one_div]; field_simp [hR.ne']; linarith
    exact le_trans h1 h2
  · have : 0 ≤ ‖a - y‖ ^ 2 / (2 * R ^ 3) := by positivity
    linarith

/-- Local `L¹` integrability of `x ↦ ‖x - y‖⁻¹` on any ball in `ℝ³`. -/
lemma integrableOn_inv_norm_ball (a y : Space) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun x : Space => ‖x - y‖⁻¹) (Metric.ball a R) volume := by
  refine ⟨((continuous_id.sub continuous_const).norm.measurable.inv).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => inv_nonneg.mpr (norm_nonneg _))]
  rw [lintegral_ball_inv_norm_eq a y hR]
  exact ENNReal.mul_lt_top (measure_ball_lt_top (x := a) (r := R)) ENNReal.ofReal_lt_top

end HouseholderAndCylindrical

section SmoothDomainGeometry

/-- At every boundary point `p ∈ frontier Ω` of a `SmoothBoundedDomain Ω`, the defining function
    vanishes: `f p = 0`. -/
lemma smoothDomain_local_zero {Ω U : Set Space} {f : Space → ℝ} {p : Space}
    (_hΩ_open : IsOpen Ω) (hU : IsOpen U) (hp : p ∈ frontier Ω) (hpU : p ∈ U)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hEq : Ω ∩ U = {x | x ∈ U ∧ f x < 0}) :
    f p = 0 := by
  have hf_cont : Continuous f := hf.continuous
  have hle : f p ≤ 0 := by
    by_contra hgt; push Not at hgt
    have hnhds : {x | 0 < f x} ∩ U ∈ 𝓝 p :=
      (isOpen_lt continuous_const hf_cont |>.inter hU).mem_nhds ⟨hgt, hpU⟩
    rcases mem_closure_iff_nhds.mp hp.1 _ hnhds with ⟨x, ⟨hxpos, hxU⟩, hxΩ⟩
    have hxlt : f x < 0 := by
      have : x ∈ {y | y ∈ U ∧ f y < 0} := hEq ▸ ⟨hxΩ, hxU⟩
      exact this.2
    change 0 < f x at hxpos
    linarith
  have hge : 0 ≤ f p := by
    by_contra hlt; push Not at hlt
    have hnhds : {x | f x < 0} ∩ U ∈ 𝓝 p :=
      (isOpen_lt hf_cont continuous_const |>.inter hU).mem_nhds ⟨hlt, hpU⟩
    have hsub : {x | f x < 0} ∩ U ⊆ Ω := fun x hx =>
      (hEq.symm.subset ⟨hx.2, hx.1⟩).1
    have hp_int : p ∈ interior Ω := mem_interior.mpr ⟨_, hsub, (isOpen_lt hf_cont continuous_const).inter hU, ⟨hlt, hpU⟩⟩
    exact hp.2 hp_int
  linarith

/-- Interior sphere condition: every boundary point `p ∈ frontier Ω` of a `SmoothBoundedDomain Ω`
    admits an interior open ball `Metric.ball a r ⊆ Ω` tangent to `frontier Ω` at `p`. -/
theorem smoothBoundedDomain_interior_ball {Ω : Set Space} (hΩ : SmoothBoundedDomain Ω)
    {p : Space} (hp : p ∈ frontier Ω) :
    ∃ (a : Space) (r : ℝ), 0 < r ∧ Metric.ball a r ⊆ Ω ∧ ‖p - a‖ = r := by
  obtain ⟨hΩ_open, _, _, hbdry⟩ := hΩ
  obtain ⟨U, f, hU, hpU, hf, hfp_ne, hEq⟩ := hbdry p hp
  have hfp0 : f p = 0 := smoothDomain_local_zero hΩ_open hU hp hpU hf hEq
  -- Represent `fderiv ℝ f p : Space →L[ℝ] ℝ` via Riesz vector `g ≠ 0`
  let L : Space →L[ℝ] ℝ := fderiv ℝ f p
  let g : Space := (InnerProductSpace.toDual ℝ Space).symm L
  have hg_inner : ∀ v : Space, inner ℝ g v = L v := fun v => by
    have := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := Space) (y := L) (x := v)
    simp [g, this]
  have hg_ne : g ≠ 0 := by
    intro hg0; apply hfp_ne; ext v
    rw [← hg_inner v, hg0, inner_zero_left]; rfl
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg_ne
  -- Pick `δ > 0` with `closedBall p δ ⊆ U`, and bound `‖fderiv ℝ f x - L‖ ≤ M ‖x - p‖` via `C²`
  obtain ⟨δ, hδ_pos, hδU⟩ := Metric.isOpen_iff.mp hU p hpU
  have hf_c2 : ContDiff ℝ 2 f := hf.of_le (WithTop.coe_le_coe.mpr le_top)
  have hfd_c1 : ContDiff ℝ 1 (fderiv ℝ f) := hf_c2.fderiv_right (m := 1) (by norm_num)
  let b : Fin 3 → Space := fun i => EuclideanSpace.single i (1 : ℝ)
  have hb_expand : ∀ v : Space, v = ∑ i : Fin 3, v.ofLp i • b i := fun v => by
    ext j; fin_cases j <;> simp [b, Fin.sum_univ_three]
  have hpart_c1 : ∀ i : Fin 3, ContDiff ℝ 1 (fun x : Space => fderiv ℝ f x (b i)) := fun i =>
    hfd_c1.clm_apply contDiff_const
  have hpart_cont : ∀ i j : Fin 3,
      Continuous (fun y : Space => |fderiv ℝ (fun x : Space => fderiv ℝ f x (b i)) y (b j)|) :=
    fun i j => (((hpart_c1 i).continuous_fderiv one_ne_zero).clm_apply continuous_const).abs
  have hbound_ij : ∀ i j : Fin 3, ∃ Mij : ℝ, 0 ≤ Mij ∧
      ∀ y ∈ Metric.closedBall p (δ / 2),
        |fderiv ℝ (fun x : Space => fderiv ℝ f x (b i)) y (b j)| ≤ Mij := by
    intro i j
    obtain ⟨xm, _, hmax⟩ := (isCompact_closedBall p (δ / 2)).exists_isMaxOn
      ⟨p, Metric.mem_closedBall_self (by linarith)⟩ (hpart_cont i j).continuousOn
    exact ⟨|fderiv ℝ (fun x => fderiv ℝ f x (b i)) xm (b j)|, abs_nonneg _, fun y hy => hmax hy⟩
  choose Mij hMij_nn hMij_le using hbound_ij
  set M : ℝ := 1 + ∑ i : Fin 3, ∑ j : Fin 3, Mij i j
  have hM_pos : 0 < M := by
    have hsum_nn : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, Mij i j :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hMij_nn i j
    linarith
  -- Coordinate Lipschitz bound on `closedBall p (δ/2)`
  have hcoord_lip : ∀ (i : Fin 3) (q : Space), q ∈ Metric.closedBall p (δ / 2) →
      |fderiv ℝ f q (b i) - fderiv ℝ f p (b i)| ≤ (∑ j : Fin 3, Mij i j) * ‖q - p‖ := by
    intro i q hq
    let ψ : ℝ → ℝ := fun t => fderiv ℝ f (p + t • (q - p)) (b i)
    have hψ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt ψ (fderiv ℝ (fun x : Space => fderiv ℝ f x (b i)) (p + t • (q - p)) (q - p)) t := by
      intro t _
      have hline : HasDerivAt (fun s : ℝ => p + s • (q - p)) (q - p) t := by
        simpa using ((hasDerivAt_id t).smul_const (q - p)).const_add p
      exact ((hpart_c1 i).differentiable one_ne_zero).differentiableAt.hasFDerivAt.comp_hasDerivAt t hline
    have hψ_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖fderiv ℝ (fun x : Space => fderiv ℝ f x (b i)) (p + t • (q - p)) (q - p)‖ ≤
          (∑ j : Fin 3, Mij i j) * ‖q - p‖ := by
      intro t ht
      have hmem : p + t • (q - p) ∈ Metric.closedBall p (δ / 2) := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg ht.1]
        have hq' : ‖q - p‖ ≤ δ / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hq
        nlinarith [ht.2, norm_nonneg (q - p)]
      set pt : Space := p + t • (q - p)
      have hexp : fderiv ℝ (fun x : Space => fderiv ℝ f x (b i)) pt (q - p) =
          ∑ j : Fin 3, (q - p).ofLp j *
            fderiv ℝ (fun x : Space => fderiv ℝ f x (b i)) pt (b j) := by
        conv_lhs => rw [hb_expand (q - p)]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, smul_eq_mul]
      rw [hexp, Real.norm_eq_abs]
      calc |∑ j : Fin 3, (q - p).ofLp j *
              fderiv ℝ (fun x => fderiv ℝ f x (b i)) pt (b j)|
          ≤ ∑ j : Fin 3, |(q - p).ofLp j *
              fderiv ℝ (fun x => fderiv ℝ f x (b i)) pt (b j)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin 3, ‖q - p‖ * Mij i j := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul]
            exact mul_le_mul (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (q - p) j)
              (hMij_le i j pt hmem) (abs_nonneg _) (norm_nonneg _)
        _ = (∑ j : Fin 3, Mij i j) * ‖q - p‖ := by rw [← Finset.mul_sum, mul_comm]
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := ψ)
      (f' := fun t => fderiv ℝ (fun x : Space => fderiv ℝ f x (b i)) (p + t • (q - p)) (q - p))
      (s := Set.Icc 0 1) (x := 0) (y := 1) (C := (∑ j : Fin 3, Mij i j) * ‖q - p‖)
      (fun t ht => (hψ_deriv t ht).hasDerivWithinAt) hψ_bd (convex_Icc 0 1)
      (by simp) (by simp)
    simpa [ψ, Real.norm_eq_abs] using hmv
  -- Mean value bound: for `x ∈ closedBall p (δ/2)` and `v`, `|(fderiv ℝ f x - L) v| ≤ M * ‖x - p‖ * ‖v‖`
  have hfd_lip : ∀ x ∈ Metric.closedBall p (δ / 2), ∀ v : Space,
      |(fderiv ℝ f x - L) v| ≤ M * ‖x - p‖ * ‖v‖ := by
    intro x hx v
    have hexp : (fderiv ℝ f x - L) v =
        ∑ i : Fin 3, v.ofLp i * (fderiv ℝ f x (b i) - fderiv ℝ f p (b i)) := by
      conv_lhs => rw [hb_expand v]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [L, smul_eq_mul]
    rw [hexp]
    calc |∑ i : Fin 3, v.ofLp i * (fderiv ℝ f x (b i) - fderiv ℝ f p (b i))|
        ≤ ∑ i : Fin 3, |v.ofLp i * (fderiv ℝ f x (b i) - fderiv ℝ f p (b i))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin 3, ‖v‖ * ((∑ j : Fin 3, Mij i j) * ‖x - p‖) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          exact mul_le_mul (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i)
            (hcoord_lip i x hx) (abs_nonneg _) (norm_nonneg _)
      _ = (∑ i : Fin 3, ∑ j : Fin 3, Mij i j) * ‖x - p‖ * ‖v‖ := by
          rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
      _ ≤ M * ‖x - p‖ * ‖v‖ := by
          have h1 : ∑ i : Fin 3, ∑ j : Fin 3, Mij i j ≤ M := by
            change ∑ i : Fin 3, ∑ j : Fin 3, Mij i j ≤ 1 + ∑ i : Fin 3, ∑ j : Fin 3, Mij i j
            linarith
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) (norm_nonneg _)
  -- Second-order Taylor bound: for `x ∈ closedBall p (δ/2)`, `f x ≤ inner ℝ g (x - p) + M * ‖x - p‖ ^ 2`
  have htaylor : ∀ x ∈ Metric.closedBall p (δ / 2),
      f x ≤ inner ℝ g (x - p) + M * ‖x - p‖ ^ 2 := by
    intro x hx
    let φ : ℝ → ℝ := fun t => f (p + t • (x - p)) - t * inner ℝ g (x - p)
    have hφ0 : φ 0 = 0 := by simp [φ, hfp0]
    have hφ1 : φ 1 = f x - inner ℝ g (x - p) := by simp [φ]
    have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt φ ((fderiv ℝ f (p + t • (x - p)) - L) (x - p)) t := by
      intro t _
      have hline : HasDerivAt (fun s : ℝ => p + s • (x - p)) (x - p) t := by
        have := (hasDerivAt_id t).smul_const (x - p)
        simpa using this.const_add p
      have hf_at : HasFDerivAt f (fderiv ℝ f (p + t • (x - p))) (p + t • (x - p)) :=
        (hf.differentiable (by norm_num)).differentiableAt.hasFDerivAt
      have hcomp := hf_at.comp_hasDerivAt t hline
      have hlin : HasDerivAt (fun s : ℝ => s * inner ℝ g (x - p)) (inner ℝ g (x - p)) t := by
        simpa using (hasDerivAt_id t).mul_const (inner ℝ g (x - p))
      have hsub : HasDerivAt φ
          (fderiv ℝ f (p + t • (x - p)) (x - p) - inner ℝ g (x - p)) t := hcomp.sub hlin
      rw [hg_inner (x - p)] at hsub
      exact hsub
    have hφ_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖(fderiv ℝ f (p + t • (x - p)) - L) (x - p)‖ ≤ M * ‖x - p‖ ^ 2 := by
      intro t ht
      have hmem : p + t • (x - p) ∈ Metric.closedBall p (δ / 2) := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg ht.1]
        have hx' : ‖x - p‖ ≤ δ / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
        nlinarith [ht.2, norm_nonneg (x - p)]
      have h2 := hfd_lip _ hmem (x - p)
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1] at h2
      rw [Real.norm_eq_abs]
      calc |(fderiv ℝ f (p + t • (x - p)) - L) (x - p)|
          ≤ M * (t * ‖x - p‖) * ‖x - p‖ := h2
        _ ≤ M * (1 * ‖x - p‖) * ‖x - p‖ := by
            have : t * ‖x - p‖ ≤ 1 * ‖x - p‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hM_pos.le) (norm_nonneg _)
        _ = M * ‖x - p‖ ^ 2 := by ring
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := φ) (f' := fun t => (fderiv ℝ f (p + t • (x - p)) - L) (x - p))
      (s := Set.Icc 0 1) (x := 0) (y := 1) (C := M * ‖x - p‖ ^ 2)
      (fun t ht => (hφ_deriv t ht).hasDerivWithinAt) hφ_bd (convex_Icc 0 1)
      (by simp) (by simp)
    rw [hφ1, hφ0, sub_zero, sub_zero, norm_one, mul_one, Real.norm_eq_abs] at hmv
    linarith [le_abs_self (f x - inner ℝ g (x - p))]
  -- Construct interior tangent ball `Metric.ball a r` with `a = p - r • (‖g‖⁻¹ • g)`
  let u : Space := ‖g‖⁻¹ • g
  have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, hg_pos.ne']
  set r : ℝ := min (δ / 4) (‖g‖ / (4 * M))
  have hr_pos : 0 < r := lt_min (by linarith) (by positivity)
  let a : Space := p - r • u
  refine ⟨a, r, hr_pos, ?_, ?_⟩
  · intro x hx
    have hxa : ‖x - a‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    have hxp_le : ‖x - p‖ ≤ δ / 2 := by
      have htri : ‖x - p‖ ≤ ‖x - a‖ + ‖a - p‖ := by
        simpa [sub_eq_add_neg, add_assoc] using norm_add_le (x - a) (a - p)
      have hap : ‖a - p‖ = r := by
        simp [a, norm_smul, hu_norm, Real.norm_of_nonneg hr_pos.le]
      have hr_le : r ≤ δ / 4 := min_le_left _ _
      linarith
    have hxU : x ∈ U := hδU (by
      rw [Metric.mem_ball, dist_eq_norm]; linarith)
    have hmem_cb : x ∈ Metric.closedBall p (δ / 2) := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hxp_le
    -- From `‖x - a‖^2 < r^2` obtain `2 r ⟨u, x - p⟩ < -‖x - p‖^2`
    have hsq : ‖(x - p) + r • u‖ ^ 2 < r ^ 2 := by
      have heq : (x - p) + r • u = x - a := by simp [a]; abel
      rw [heq]; exact sq_lt_sq' (by linarith [norm_nonneg (x - a)]) hxa
    rw [norm_add_sq_real, norm_smul, hu_norm, mul_one, Real.norm_of_nonneg hr_pos.le,
      real_inner_smul_right] at hsq
    have hinner_u : inner ℝ u (x - p) < -(‖x - p‖ ^ 2) / (2 * r) := by
      rw [real_inner_comm]
      have : 2 * r * inner ℝ (x - p) u < -(‖x - p‖ ^ 2) := by linarith
      rw [lt_div_iff₀ (by linarith : 0 < 2 * r)]
      linarith
    have hinner_g : inner ℝ g (x - p) = ‖g‖ * inner ℝ u (x - p) := by
      have h1 : inner ℝ u (x - p) = ‖g‖⁻¹ * inner ℝ g (x - p) := by
        simp [u, real_inner_smul_left]
      rw [h1, ← mul_assoc, mul_inv_cancel₀ hg_pos.ne', one_mul]
    have hfx_lt : f x < 0 := by
      have h1 := htaylor x hmem_cb
      have hr_le2 : r ≤ ‖g‖ / (4 * M) := min_le_right _ _
      have hM_lt : M ≤ ‖g‖ / (4 * r) := by
        rw [le_div_iff₀ (by linarith : 0 < 4 * r)]
        rw [le_div_iff₀ (by positivity : 0 < 4 * M)] at hr_le2
        linarith
      have hcoeff : ‖g‖ * (-(‖x - p‖ ^ 2) / (2 * r)) + M * ‖x - p‖ ^ 2 ≤ 0 := by
        have hstep : M * ‖x - p‖ ^ 2 ≤ (‖g‖ / (2 * r)) * ‖x - p‖ ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          have : ‖g‖ / (4 * r) ≤ ‖g‖ / (2 * r) := by
            apply div_le_div_of_nonneg_left hg_pos.le (by linarith) (by linarith)
          linarith
        have heq : ‖g‖ * (-(‖x - p‖ ^ 2) / (2 * r)) = -(‖g‖ / (2 * r)) * ‖x - p‖ ^ 2 := by ring
        linarith
      have hstrict : ‖g‖ * inner ℝ u (x - p) < ‖g‖ * (-(‖x - p‖ ^ 2) / (2 * r)) :=
        mul_lt_mul_of_pos_left hinner_u hg_pos
      linarith
    have hxmem : x ∈ {y | y ∈ U ∧ f y < 0} := ⟨hxU, hfx_lt⟩
    rw [← hEq] at hxmem
    exact hxmem.1
  · have : p - a = r • u := by simp [a]
    rw [this, norm_smul, hu_norm, mul_one, Real.norm_of_nonneg hr_pos.le]

/-- The boundary `frontier Ω` of a `SmoothBoundedDomain Ω` has 3D Lebesgue measure zero. -/
theorem smoothBoundedDomain_volume_frontier_zero {Ω : Set Space} (hΩ : SmoothBoundedDomain Ω) :
    volume (frontier Ω) = 0 := by
  obtain ⟨hΩ_open, _, hΩ_bdd, hbdry⟩ := hΩ
  have hK : IsCompact (frontier Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier (hΩ_bdd.closure.subset frontier_subset_closure)
  -- Around each `p ∈ frontier Ω`, build an open neighborhood `W_p` with `volume (frontier Ω ∩ W_p) = 0`
  have hloc : ∀ p ∈ frontier Ω, ∃ W : Set Space, IsOpen W ∧ p ∈ W ∧ volume (frontier Ω ∩ W) = 0 := by
    intro p hp
    obtain ⟨U, f, hU, hpU, hf, hfp_ne, hEq⟩ := hbdry p hp
    let L : Space →L[ℝ] ℝ := fderiv ℝ f p
    let g : Space := (InnerProductSpace.toDual ℝ Space).symm L
    have hg_inner : ∀ v : Space, inner ℝ g v = L v := fun v => by
      simp [g, InnerProductSpace.toDual_symm_apply]
    have hg_ne : g ≠ 0 := by
      intro hg0; apply hfp_ne; ext v
      rw [← hg_inner v, hg0, inner_zero_left]; rfl
    have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg_ne
    let u : Space := ‖g‖⁻¹ • g
    have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, hg_pos.ne']
    have hL_u : L u = ‖g‖ := by
      rw [← hg_inner, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hg_pos.ne']
    -- By continuity of `x ↦ fderiv ℝ f x u`, pick `δ > 0` with `ball p δ ⊆ U` and `fderiv ℝ f x u > 0` on `ball p δ`
    have hcont_du : Continuous (fun x : Space => fderiv ℝ f x u) :=
      ((hf.of_le (m := (1 : WithTop ℕ∞)) (WithTop.coe_le_coe.mpr le_top)).continuous_fderiv
        one_ne_zero).clm_apply continuous_const
    have hnhds_pos : {x | 0 < fderiv ℝ f x u} ∩ U ∈ 𝓝 p :=
      ((isOpen_lt continuous_const hcont_du).inter hU).mem_nhds ⟨by simpa [L, hL_u] using hg_pos, hpU⟩
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hnhds_pos
    -- Rotate `u` to `e0` via Householder `V : Space ≃ₗᵢ[ℝ] Space`
    obtain ⟨V, hV⟩ := exists_orth_map_eq_smul_e0 u
    rw [hu_norm, one_smul] at hV
    refine ⟨Metric.ball p δ, isOpen_ball, Metric.mem_ball_self hδ_pos, ?_⟩
    -- Every `x ∈ frontier Ω ∩ ball p δ` satisfies `f x = 0`
    have hsub_zero : frontier Ω ∩ Metric.ball p δ ⊆ {x ∈ Metric.ball p δ | f x = 0} := by
      intro x ⟨hx_fr, hx_ball⟩
      exact ⟨hx_ball, smoothDomain_local_zero hΩ_open hU hx_fr (hδ_sub hx_ball).2 hf hEq⟩
    refine measure_mono_null hsub_zero ?_
    -- Push forward along `x ↦ cylEquiv (V (x - p))` (volume preserving!)
    let T : Space ≃ᵐ ℝ × EuclideanSpace ℝ (Fin 2) :=
      ((MeasurableEquiv.addLeft (-p)).trans V.toHomeomorph.toMeasurableEquiv).trans cylEquiv
    have hT_mp : MeasurePreserving T volume volume := by
      have h1 : MeasurePreserving (MeasurableEquiv.addLeft (-p)) volume volume :=
        measurePreserving_add_left volume (-p)
      have h2 : MeasurePreserving V.toHomeomorph.toMeasurableEquiv volume volume :=
        V.measurePreserving
      exact measurePreserving_cylEquiv.comp (h2.comp h1)
    let A : Set (ℝ × EuclideanSpace ℝ (Fin 2)) := T '' {x ∈ Metric.ball p δ | f x = 0}
    have hA_meas : MeasurableSet A := by
      have hmeas_src : MeasurableSet {x ∈ Metric.ball p δ | f x = 0} :=
        measurableSet_ball.inter (measurableSet_eq_fun hf.continuous.measurable measurable_const)
      exact T.measurableEmbedding.measurableSet_image.mpr hmeas_src
    have hpre : T ⁻¹' A = {x ∈ Metric.ball p δ | f x = 0} := T.preimage_image _
    rw [← hpre, hT_mp.measure_preimage hA_meas.nullMeasurableSet]
    -- Compute `volume A = ∫⁻ y, volume {t | (t, y) ∈ A}` via Fubini (`Measure.prod_apply_symm`)
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hA_meas]
    have hslice_zero : ∀ y : EuclideanSpace ℝ (Fin 2), volume {t : ℝ | (t, y) ∈ A} = 0 := by
      intro y
      -- Show `{t : ℝ | (t, y) ∈ A}` is a subsingleton (at most 1 point) by strict monotonicity!
      have hss : Set.Subsingleton {t : ℝ | (t, y) ∈ A} := by
        intro t₁ ht₁ t₂ ht₂
        rcases ht₁ with ⟨x₁, ⟨hx₁_ball, hfx₁⟩, hTx₁⟩
        rcases ht₂ with ⟨x₂, ⟨hx₂_ball, hfx₂⟩, hTx₂⟩
        by_contra hne
        -- Show `x₂ = x₁ + (t₂ - t₁) • u`
        have hdiff_eq : x₂ - x₁ = (t₂ - t₁) • u := by
          apply V.injective
          rw [map_sub, map_smul, hV]
          apply cylEquiv.injective
          have hV1 : cylEquiv (V (x₁ - p)) = (t₁, y) := by
            simpa [T, sub_eq_add_neg, add_comm] using hTx₁
          have hV2 : cylEquiv (V (x₂ - p)) = (t₂, y) := by
            simpa [T, sub_eq_add_neg, add_comm] using hTx₂
          have hlin : V x₂ - V x₁ = V (x₂ - p) - V (x₁ - p) := by
            rw [map_sub, map_sub]; abel
          rw [hlin]
          have hcyl_lin : ∀ a b : Space, cylEquiv (a - b) =
              ((cylEquiv a).1 - (cylEquiv b).1, (cylEquiv a).2 - (cylEquiv b).2) := fun a b => by
            apply Prod.ext
            · simp [cylEquiv_fst]
            · ext i; simp [cylEquiv_snd]
          have hcyl_e0 : cylEquiv ((t₂ - t₁) • e0) = (t₂ - t₁, 0) := by
            apply Prod.ext
            · simp [cylEquiv_fst, e0_apply_zero]
            · ext i; fin_cases i <;> simp [cylEquiv_snd, e0_apply_one, e0_apply_two]
          rw [hcyl_lin, hV1, hV2, hcyl_e0, sub_self]
        -- Apply MVT to `s ↦ f (x₁ + s • u)` between `0` and `t₂ - t₁`
        have hlt_absurd : ∀ (a₁ a₂ : ℝ) (z₁ z₂ : Space),
            z₁ ∈ Metric.ball p δ → f z₁ = 0 → z₂ ∈ Metric.ball p δ → f z₂ = 0 →
            z₂ - z₁ = (a₂ - a₁) • u → a₁ < a₂ → False := by
          intro a₁ a₂ z₁ z₂ hz₁_ball hfz₁ hz₂_ball hfz₂ hdz hlt
          let ψ : ℝ → ℝ := fun s => f (z₁ + s • u)
          have hψ0 : ψ 0 = 0 := by simp [ψ, hfz₁]
          have hψ1 : ψ (a₂ - a₁) = 0 := by
            have : z₁ + (a₂ - a₁) • u = z₂ := by rw [← hdz]; abel
            simp [ψ, this, hfz₂]
          have hseg : ∀ s ∈ Set.Icc (0 : ℝ) (a₂ - a₁), z₁ + s • u ∈ Metric.ball p δ := by
            intro s hs
            have hconv := convex_ball p δ
            have ht_mem : s / (a₂ - a₁) ∈ Set.Icc (0 : ℝ) 1 :=
              ⟨div_nonneg hs.1 (by linarith), (div_le_one (by linarith)).mpr hs.2⟩
            have hcomb : (1 - s / (a₂ - a₁)) • z₁ + (s / (a₂ - a₁)) • z₂ = z₁ + s • u := by
              have : z₂ = z₁ + (a₂ - a₁) • u := by rw [← hdz]; abel
              rw [this, smul_add, smul_smul, div_mul_cancel₀ _ (by linarith : a₂ - a₁ ≠ 0),
                sub_smul, one_smul]
              abel
            rw [← hcomb]
            exact hconv hz₁_ball hz₂_ball (by linarith [ht_mem.2]) ht_mem.1 (by ring)
          have hψ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) (a₂ - a₁),
              HasDerivAt ψ (fderiv ℝ f (z₁ + s • u) u) s := by
            intro s _
            have hline : HasDerivAt (fun r : ℝ => z₁ + r • u) u s := by
              simpa using ((hasDerivAt_id s).smul_const u).const_add z₁
            exact ((hf.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp_hasDerivAt s hline
          obtain ⟨c, hc, hc0⟩ := exists_hasDerivAt_eq_zero (f := ψ) (f' := fun s => fderiv ℝ f (z₁ + s • u) u)
            (sub_pos.mpr hlt) (fun s hs => (hψ_deriv s hs).continuousAt.continuousWithinAt)
            (by rw [hψ0, hψ1]) (fun s hs => hψ_deriv s ⟨hs.1.le, hs.2.le⟩)
          have hpos_c : 0 < fderiv ℝ f (z₁ + c • u) u :=
            (hδ_sub (hseg c ⟨hc.1.le, hc.2.le⟩)).1
          linarith
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hlt_absurd t₁ t₂ x₁ x₂ hx₁_ball hfx₁ hx₂_ball hfx₂ hdiff_eq hlt
        · exact hlt_absurd t₂ t₁ x₂ x₁ hx₂_ball hfx₂ hx₁_ball hfx₁
            (by rw [← neg_sub, hdiff_eq, ← neg_smul, neg_sub]) hgt
      exact hss.measure_zero volume
    rw [show (∫⁻ y : EuclideanSpace ℝ (Fin 2), volume ((fun x => (x, y)) ⁻¹' A)) =
        ∫⁻ _ : EuclideanSpace ℝ (Fin 2), (0 : ℝ≥0∞) from lintegral_congr fun y => hslice_zero y,
      lintegral_zero]
  choose W hW_open hWp hW_zero using hloc
  -- Compactness of `frontier Ω` gives a finite subcover
  have hcover : frontier Ω ⊆ ⋃ p : frontier Ω, W p.1 p.2 := fun p hp =>
    Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hWp p hp⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun p : frontier Ω => W p.1 p.2)
    (fun p => hW_open p.1 p.2) hcover
  have hsub : frontier Ω ⊆ ⋃ p ∈ s, (frontier Ω ∩ W p.1 p.2) := fun x hx => by
    obtain ⟨p, hp, hxW⟩ := Set.mem_iUnion₂.mp (hs hx)
    exact Set.mem_iUnion₂.mpr ⟨p, hp, hx, hxW⟩
  exact measure_mono_null hsub (measure_biUnion_null_iff s.countable_toSet |>.mpr fun p _ => hW_zero p.1 p.2)

end SmoothDomainGeometry

end SphereAndGeom

section PotentialCore

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open OMA.S_mo_335325 (Space)

section PotentialBasics

/-- `ℝ≥0∞`-valued Newtonian potential of a measure `μ`, using `newtonKernel x x = ⊤`. -/
noncomputable def pot (μ : Measure Space) (x : Space) : ℝ≥0∞ :=
  ∫⁻ y, newtonKernel x y ∂μ

/-- `ℝ`-valued Newtonian potential `∫ y, ‖x - y‖⁻¹ ∂μ`. -/
noncomputable def rpot (μ : Measure Space) (x : Space) : ℝ :=
  ∫ y, ‖x - y‖⁻¹ ∂μ

/-- Truncated continuous potential `∫ y, truncKernel M x y ∂μ`. -/
noncomputable def potTrunc (M : ℕ) (μ : Measure Space) (x : Space) : ℝ :=
  ∫ y, truncKernel M x y ∂μ

/-- `ℝ≥0∞`-valued Newtonian mutual energy `∫⁻ x, pot μ x ∂ν`. -/
noncomputable def mutualEnergy (μ ν : Measure Space) : ℝ≥0∞ :=
  ∫⁻ x, pot μ x ∂ν

/-- `ℝ≥0∞`-valued Newtonian self-energy `∫⁻ x, pot μ x ∂μ`. -/
noncomputable def energy (μ : Measure Space) : ℝ≥0∞ :=
  mutualEnergy μ μ

/-- Truncated self-energy `∫ x, potTrunc M μ x ∂μ`. -/
noncomputable def energyTrunc (M : ℕ) (μ : Measure Space) : ℝ :=
  ∫ x, potTrunc M μ x ∂μ

lemma continuous_truncKernel_left (M : ℕ) (y : Space) :
    Continuous (fun x : Space => truncKernel M x y) := by
  unfold truncKernel
  exact ((continuous_id.sub continuous_const).norm.max continuous_const).inv₀ fun x =>
    (lt_of_lt_of_le (by positivity : (0 : ℝ) < (M + 1 : ℝ)⁻¹) (le_max_right _ _)).ne'

lemma continuous_truncKernel_right (M : ℕ) (x : Space) :
    Continuous (fun y : Space => truncKernel M x y) := by
  unfold truncKernel
  exact ((continuous_const.sub continuous_id).norm.max continuous_const).inv₀ fun y =>
    (lt_of_lt_of_le (by positivity : (0 : ℝ) < (M + 1 : ℝ)⁻¹) (le_max_right _ _)).ne'

lemma measurable_newtonKernel_right (x : Space) :
    Measurable (fun y : Space => newtonKernel x y) :=
  ((continuous_const.sub continuous_id).norm.measurable.ennreal_ofReal).inv

lemma integrable_truncKernel (M : ℕ) (μ : Measure Space) [IsFiniteMeasure μ] (x : Space) :
    Integrable (fun y : Space => truncKernel M x y) μ := by
  refine Integrable.mono' (integrable_const (M + 1 : ℝ)) ?_ ?_
  · exact (continuous_truncKernel_right M x).aestronglyMeasurable
  · exact Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (truncKernel_nonneg M x y)]
      exact truncKernel_le M x y

lemma potTrunc_nonneg (M : ℕ) (μ : Measure Space) (x : Space) : 0 ≤ potTrunc M μ x :=
  integral_nonneg fun y => truncKernel_nonneg M x y

lemma potTrunc_le (M : ℕ) (μ : Measure Space) [IsFiniteMeasure μ] (x : Space) :
    potTrunc M μ x ≤ (M + 1 : ℝ) * (μ Set.univ).toReal := by
  calc potTrunc M μ x
      ≤ ∫ _ : Space, (M + 1 : ℝ) ∂μ :=
        integral_mono (integrable_truncKernel M μ x) (integrable_const _) (fun y => truncKernel_le M x y)
    _ = (μ Set.univ).toReal * (M + 1 : ℝ) := by simp [Measure.real]
    _ = (M + 1 : ℝ) * (μ Set.univ).toReal := mul_comm _ _

lemma potTrunc_mono {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) (μ : Measure Space) [IsFiniteMeasure μ] (x : Space) :
    potTrunc M₁ μ x ≤ potTrunc M₂ μ x :=
  integral_mono (integrable_truncKernel M₁ μ x) (integrable_truncKernel M₂ μ x)
    (fun y => truncKernel_mono h x y)

lemma continuous_potTrunc (M : ℕ) (μ : Measure Space) [IsFiniteMeasure μ] :
    Continuous (potTrunc M μ) := by
  change Continuous (fun x : Space => ∫ y, truncKernel M x y ∂μ)
  refine continuous_of_dominated (bound := fun _ : Space => (M + 1 : ℝ)) ?_ ?_ ?_ ?_
  · intro x
    exact (continuous_truncKernel_right M x).aestronglyMeasurable
  · intro x
    exact Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (truncKernel_nonneg M x y)]
      exact truncKernel_le M x y
  · exact integrable_const _
  · exact Eventually.of_forall fun y => continuous_truncKernel_left M y

lemma pot_eq_iSup_potTrunc (μ : Measure Space) [IsFiniteMeasure μ] (x : Space) :
    pot μ x = ⨆ M : ℕ, ENNReal.ofReal (potTrunc M μ x) := by
  have h1 : pot μ x = ∫⁻ y, ⨆ M : ℕ, ENNReal.ofReal (truncKernel M x y) ∂μ := by
    simp only [pot]
    refine lintegral_congr fun y => (iSup_truncKernel_eq_newtonKernel x y).symm
  rw [h1, lintegral_iSup]
  · refine iSup_congr fun M => ?_
    exact (ofReal_integral_eq_lintegral_ofReal (integrable_truncKernel M μ x)
      (Eventually.of_forall fun y => truncKernel_nonneg M x y)).symm
  · intro M
    exact ((continuous_truncKernel M).comp (continuous_const.prodMk continuous_id)).measurable.ennreal_ofReal
  · intro M₁ M₂ hM y
    exact ENNReal.ofReal_le_ofReal (truncKernel_mono hM x y)

lemma lowerSemicontinuous_pot (μ : Measure Space) [IsFiniteMeasure μ] :
    LowerSemicontinuous (pot μ) := by
  have heq : pot μ = fun x => ⨆ M : ℕ, ENNReal.ofReal (potTrunc M μ x) :=
    funext fun x => pot_eq_iSup_potTrunc μ x
  rw [heq]
  exact lowerSemicontinuous_iSup fun M =>
    (ENNReal.continuous_ofReal.comp (continuous_potTrunc M μ)).lowerSemicontinuous

lemma measurable_pot (μ : Measure Space) [SFinite μ] : Measurable (pot μ) :=
  measurable_newtonKernel.lintegral_prod_right'

lemma pot_add (μ ν : Measure Space) (x : Space) : pot (μ + ν) x = pot μ x + pot ν x := by
  simp [pot, lintegral_add_measure]

lemma pot_smul (c : ℝ≥0∞) (μ : Measure Space) (x : Space) : pot (c • μ) x = c * pot μ x := by
  simp [pot, lintegral_smul_measure]

lemma pot_mono_measure {μ ν : Measure Space} (h : μ ≤ ν) (x : Space) : pot μ x ≤ pot ν x :=
  lintegral_mono' h le_rfl

lemma pot_restrict_le (μ : Measure Space) (s : Set Space) (x : Space) :
    pot (μ.restrict s) x ≤ pot μ x :=
  pot_mono_measure Measure.restrict_le_self x

lemma pot_eq_restrict_add_compl (μ : Measure Space) {s : Set Space} (hs : MeasurableSet s) (x : Space) :
    pot μ x = pot (μ.restrict s) x + pot (μ.restrict sᶜ) x := by
  simp only [pot]
  rw [← lintegral_add_compl _ hs]

/-- If `pot μ x < ⊤`, then `μ` assigns measure zero to `{x}` (since `newtonKernel x x = ⊤`). -/
lemma measure_singleton_zero_of_pot_lt_top {μ : Measure Space} {x : Space} (hx : pot μ x < ⊤) :
    μ {x} = 0 := by
  by_contra hne
  have h1 : ∫⁻ y in ({x} : Set Space), newtonKernel x y ∂μ ≤ pot μ x :=
    setLIntegral_le_lintegral _ _
  have h2 : ∫⁻ y in ({x} : Set Space), newtonKernel x y ∂μ = ⊤ := by
    rw [Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac,
      newtonKernel_self, smul_eq_mul, ENNReal.mul_top hne]
  rw [h2] at h1
  exact not_lt_of_ge h1 hx

lemma rpot_nonneg (μ : Measure Space) (x : Space) : 0 ≤ rpot μ x :=
  integral_nonneg fun _ => inv_nonneg.mpr (norm_nonneg _)

lemma integrable_inv_norm_of_pot_lt_top {μ : Measure Space} {x : Space} (hx : pot μ x < ⊤) :
    Integrable (fun y : Space => ‖x - y‖⁻¹) μ := by
  refine ⟨((continuous_const.sub continuous_id).norm.measurable.inv).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y => inv_nonneg.mpr (norm_nonneg _))]
  refine lt_of_le_of_lt (lintegral_mono fun y => ?_) hx
  by_cases hy : x = y
  · subst hy; simp [newtonKernel_self]
  · rw [newtonKernel_eq_ofReal_inv hy]

lemma pot_eq_ofReal_rpot_of_lt_top {μ : Measure Space} {x : Space} (hx : pot μ x < ⊤) :
    pot μ x = ENNReal.ofReal (rpot μ x) := by
  have hint := integrable_inv_norm_of_pot_lt_top hx
  have hsing := measure_singleton_zero_of_pot_lt_top hx
  rw [rpot, ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun y => inv_nonneg.mpr (norm_nonneg _))]
  refine lintegral_congr_ae ?_
  have hne : ∀ᵐ y : Space ∂μ, x ≠ y := by
    rw [ae_iff]
    have hset : {y : Space | ¬ x ≠ y} = {x} := by ext y; simp [eq_comm]
    rw [hset]; exact hsing
  filter_upwards [hne] with y hy
  exact newtonKernel_eq_ofReal_inv hy

lemma toReal_pot_eq_rpot_of_lt_top {μ : Measure Space} {x : Space} (hx : pot μ x < ⊤) :
    (pot μ x).toReal = rpot μ x := by
  rw [pot_eq_ofReal_rpot_of_lt_top hx, ENNReal.toReal_ofReal (rpot_nonneg μ x)]

lemma pot_eq_ofReal_rpot_of_integrable {μ : Measure Space} {x : Space}
    (hint : Integrable (fun y : Space => ‖x - y‖⁻¹) μ) (hsing : μ {x} = 0) :
    pot μ x = ENNReal.ofReal (rpot μ x) := by
  rw [rpot, ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun y => inv_nonneg.mpr (norm_nonneg _))]
  refine lintegral_congr_ae ?_
  have hne : ∀ᵐ y : Space ∂μ, x ≠ y := by
    rw [ae_iff]
    have hset : {y : Space | ¬ x ≠ y} = {x} := by ext y; simp [eq_comm]
    rw [hset]; exact hsing
  filter_upwards [hne] with y hy
  exact newtonKernel_eq_ofReal_inv hy

/-- Upper bound on `pot μ a` when `μ (Metric.ball a R) = 0`. -/
lemma pot_le_of_ball_zero {μ : Measure Space} {a : Space} {R : ℝ} (hR : 0 < R)
    (hball : μ (Metric.ball a R) = 0) :
    pot μ a ≤ ENNReal.ofReal R⁻¹ * μ Set.univ := by
  have hae : ∀ᵐ y : Space ∂μ, y ∉ Metric.ball a R := by
    rw [ae_iff]
    have hset : {y : Space | ¬ y ∉ Metric.ball a R} = Metric.ball a R := by ext y; simp
    rw [hset]; exact hball
  calc pot μ a
      = ∫⁻ y, newtonKernel a y ∂μ := rfl
    _ ≤ ∫⁻ _ : Space, ENNReal.ofReal R⁻¹ ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae] with y hy
        have hdist : R ≤ ‖a - y‖ := by
          rw [Metric.mem_ball, dist_comm, dist_eq_norm, not_lt] at hy
          exact hy
        have hay : a ≠ y := fun h => by subst h; simp at hdist; linarith
        rw [newtonKernel_eq_ofReal_inv hay]
        exact ENNReal.ofReal_le_ofReal (inv_anti₀ hR hdist)
    _ = ENNReal.ofReal R⁻¹ * μ Set.univ := lintegral_const _

lemma pot_lt_top_of_ball_zero {μ : Measure Space} [IsFiniteMeasure μ] {a : Space} {R : ℝ}
    (hR : 0 < R) (hball : μ (Metric.ball a R) = 0) : pot μ a < ⊤ :=
  lt_of_le_of_lt (pot_le_of_ball_zero hR hball) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ _))

/-- Continuity of `rpot μ` at any point outside the support of `μ`. -/
lemma continuousAt_rpot_of_ball_zero {μ : Measure Space} [IsFiniteMeasure μ] {a : Space} {R : ℝ}
    (hR : 0 < R) (hball : μ (Metric.ball a R) = 0) : ContinuousAt (rpot μ) a := by
  have hae : ∀ᵐ y : Space ∂μ, R ≤ ‖a - y‖ := by
    rw [ae_iff]
    refine measure_mono_null (fun y hy => ?_) hball
    rw [Metric.mem_ball, dist_comm, dist_eq_norm]
    exact lt_of_not_ge hy
  have hcont_ball : ContinuousOn (rpot μ) (Metric.ball a (R / 2)) := by
    refine continuousOn_of_dominated (bound := fun _ : Space => (R / 2)⁻¹) ?_ ?_ ?_ ?_
    · intro x _
      exact ((continuous_const.sub continuous_id).norm.measurable.inv).aestronglyMeasurable
    · intro x hx
      have hxa : ‖x - a‖ < R / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
      filter_upwards [hae] with y hy
      have hxy : R / 2 ≤ ‖x - y‖ := by
        have htri : ‖a - y‖ ≤ ‖a - x‖ + ‖x - y‖ := by
          simpa [sub_eq_add_neg, add_assoc] using norm_add_le (a - x) (x - y)
        rw [norm_sub_rev a x] at htri
        linarith
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      exact inv_anti₀ (by linarith) hxy
    · exact integrable_const _
    · filter_upwards [hae] with y hy
      intro x hx
      have hxa : ‖x - a‖ < R / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
      have hxy : 0 < ‖x - y‖ := by
        have htri : ‖a - y‖ ≤ ‖a - x‖ + ‖x - y‖ := by
          simpa [sub_eq_add_neg, add_assoc] using norm_add_le (a - x) (x - y)
        rw [norm_sub_rev a x] at htri
        linarith
      exact ((continuous_id.sub continuous_const).norm.continuousAt.inv₀ hxy.ne').continuousWithinAt
  exact hcont_ball.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by linarith)))

/-- Explicit decay at infinity for a finite measure supported in `Metric.closedBall 0 R₀`. -/
lemma pot_le_of_support_closedBall {μ : Measure Space} {R₀ : ℝ}
    (hsupp : μ (Metric.closedBall (0 : Space) R₀)ᶜ = 0) {x : Space} (hx : R₀ < ‖x‖) :
    pot μ x ≤ ENNReal.ofReal (‖x‖ - R₀)⁻¹ * μ Set.univ := by
  refine pot_le_of_ball_zero (R := ‖x‖ - R₀) (by linarith) ?_
  refine measure_mono_null (fun y hy => ?_) hsupp
  rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hy
  simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
  have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
    simpa [sub_add_cancel] using norm_add_le (x - y) y
  linarith

lemma rpot_le_of_support_closedBall {μ : Measure Space} [IsFiniteMeasure μ] {R₀ : ℝ}
    (hsupp : μ (Metric.closedBall (0 : Space) R₀)ᶜ = 0) {x : Space} (hx : R₀ < ‖x‖) :
    rpot μ x ≤ (‖x‖ - R₀)⁻¹ * (μ Set.univ).toReal := by
  have hle := pot_le_of_support_closedBall hsupp hx
  have hlt : pot μ x < ⊤ := lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ _))
  rw [← toReal_pot_eq_rpot_of_lt_top hlt]
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _)) hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this

/-- Superharmonic ball-mean inequality for `pot μ` at every `a : Space`, `R > 0`. -/
lemma ballAvg_pot_le (μ : Measure Space) [IsFiniteMeasure μ] (a : Space) {R : ℝ} (hR : 0 < R) :
    (volume (Metric.ball a R))⁻¹ * ∫⁻ x in Metric.ball a R, pot μ x ≤ pot μ a := by
  simp only [pot]
  rw [lintegral_lintegral_swap measurable_newtonKernel.aemeasurable, ← lintegral_const_mul' _ _
    (ENNReal.inv_ne_top.mpr (Metric.measure_ball_pos volume a hR).ne')]
  exact lintegral_mono fun y => ballAvg_newtonKernel_le a y hR

/-- Harmonic ball-mean equality for `pot μ` when `μ (Metric.ball a R) = 0`. -/
lemma ballAvg_pot_eq (μ : Measure Space) [IsFiniteMeasure μ] (a : Space) {R : ℝ} (hR : 0 < R)
    (hball : μ (Metric.ball a R) = 0) :
    (volume (Metric.ball a R))⁻¹ * ∫⁻ x in Metric.ball a R, pot μ x = pot μ a := by
  simp only [pot]
  rw [lintegral_lintegral_swap measurable_newtonKernel.aemeasurable, ← lintegral_const_mul' _ _
    (ENNReal.inv_ne_top.mpr (Metric.measure_ball_pos volume a hR).ne')]
  have hae : ∀ᵐ y : Space ∂μ, R ≤ ‖a - y‖ := by
    rw [ae_iff]
    refine measure_mono_null (fun y hy => ?_) hball
    rw [Metric.mem_ball, dist_comm, dist_eq_norm]
    exact lt_of_not_ge hy
  refine lintegral_congr_ae ?_
  filter_upwards [hae] with y hy
  exact ballAvg_newtonKernel_eq a y hR hy

/-- Local `L¹` finiteness of `pot μ` on every ball. -/
lemma lintegral_ball_pot_lt_top (μ : Measure Space) [IsFiniteMeasure μ] (a : Space) {R : ℝ} (hR : 0 < R) :
    ∫⁻ x in Metric.ball a R, pot μ x < ⊤ := by
  have hle : (volume (Metric.ball a R))⁻¹ * ∫⁻ x in Metric.ball a R, pot μ x ≤
      ENNReal.ofReal (3 / (2 * R)) * μ Set.univ := by
    simp only [pot]
    rw [lintegral_lintegral_swap measurable_newtonKernel.aemeasurable, ← lintegral_const_mul' _ _
      (ENNReal.inv_ne_top.mpr (Metric.measure_ball_pos volume a hR).ne')]
    calc ∫⁻ y, ((volume (Metric.ball a R))⁻¹ * ∫⁻ x in Metric.ball a R, newtonKernel x y) ∂μ
        ≤ ∫⁻ _ : Space, ENNReal.ofReal (3 / (2 * R)) ∂μ :=
          lintegral_mono fun y => ballAvg_newtonKernel_le_const a y hR
      _ = ENNReal.ofReal (3 / (2 * R)) * μ Set.univ := lintegral_const _
  have hlt : (volume (Metric.ball a R))⁻¹ * ∫⁻ x in Metric.ball a R, pot μ x < ⊤ :=
    lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ _))
  have hvol_pos : (volume (Metric.ball a R))⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr (measure_ball_lt_top (x := a) (r := R)).ne
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.mul_top hvol_pos] at hlt
  exact lt_irrefl ⊤ hlt

lemma ae_pot_lt_top (μ : Measure Space) [IsFiniteMeasure μ] :
    ∀ᵐ x : Space ∂volume, pot μ x < ⊤ := by
  have hball : ∀ n : ℕ, ∀ᵐ x : Space ∂(volume.restrict (Metric.ball (0 : Space) (n + 1 : ℝ))),
      pot μ x < ⊤ := fun n =>
    ae_lt_top (measurable_pot μ) (lintegral_ball_pot_lt_top μ 0 (by positivity)).ne
  have hunion : (⋃ n : ℕ, Metric.ball (0 : Space) (n + 1 : ℝ)) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Metric.mem_ball, dist_zero_right]
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    exact ⟨n, by linarith⟩
  rw [ae_iff]
  have hsub : {x : Space | ¬ pot μ x < ⊤} ⊆ ⋃ n : ℕ, ({x : Space | ¬ pot μ x < ⊤} ∩ Metric.ball (0 : Space) (n + 1 : ℝ)) := by
    intro x hx
    have : x ∈ ⋃ n : ℕ, Metric.ball (0 : Space) (n + 1 : ℝ) := hunion.symm ▸ Set.mem_univ x
    rcases Set.mem_iUnion.mp this with ⟨n, hn⟩
    exact Set.mem_iUnion.mpr ⟨n, hx, hn⟩
  refine measure_mono_null hsub (measure_iUnion_null fun n => ?_)
  have hn := hball n
  rw [ae_iff, Measure.restrict_apply' measurableSet_ball] at hn
  exact hn

lemma integrableOn_rpot_ball (μ : Measure Space) [IsFiniteMeasure μ] (a : Space) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (rpot μ) (Metric.ball a R) volume := by
  have hae : ∀ᵐ x : Space ∂(volume.restrict (Metric.ball a R)), pot μ x < ⊤ :=
    ae_restrict_of_ae (ae_pot_lt_top μ)
  have hcongr : rpot μ =ᵐ[volume.restrict (Metric.ball a R)] fun x => (pot μ x).toReal := by
    filter_upwards [hae] with x hx
    exact (toReal_pot_eq_rpot_of_lt_top hx).symm
  refine (Integrable.congr ?_ hcongr.symm)
  refine ⟨(measurable_pot μ).ennreal_toReal.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)]
  refine lt_of_le_of_lt (lintegral_mono fun x => ENNReal.ofReal_toReal_le) (lintegral_ball_pot_lt_top μ a hR)

/-- Real-valued superharmonic ball-mean inequality for `rpot μ` at any point where `pot μ a < ⊤`. -/
lemma ballAvg_rpot_le (μ : Measure Space) [IsFiniteMeasure μ] {a : Space} {R : ℝ} (hR : 0 < R)
    (ha : pot μ a < ⊤) :
    (volume (Metric.ball a R)).toReal⁻¹ * ∫ x in Metric.ball a R, rpot μ x ≤ rpot μ a := by
  have hint := integrableOn_rpot_ball μ a hR
  have h1 := ballAvg_pot_le μ a hR
  have hae : ∀ᵐ x : Space ∂(volume.restrict (Metric.ball a R)), pot μ x = ENNReal.ofReal (rpot μ x) := by
    filter_upwards [ae_restrict_of_ae (ae_pot_lt_top μ)] with x hx
    exact pot_eq_ofReal_rpot_of_lt_top hx
  rw [lintegral_congr_ae hae, ← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun x => rpot_nonneg μ x), pot_eq_ofReal_rpot_of_lt_top ha] at h1
  have hvol_pos : 0 < (volume (Metric.ball a R)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume a hR).ne' (measure_ball_lt_top (x := a) (r := R)).ne
  have hvol_eq : (volume (Metric.ball a R))⁻¹ = ENNReal.ofReal (volume (Metric.ball a R)).toReal⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hvol_pos, ENNReal.ofReal_toReal (measure_ball_lt_top (x := a) (r := R)).ne]
  rw [hvol_eq, ← ENNReal.ofReal_mul (inv_nonneg.mpr hvol_pos.le)] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (rpot_nonneg μ a)).mp h1

/-- Real-valued harmonic ball-mean equality for `rpot μ` when `μ (Metric.ball a R) = 0`. -/
lemma ballAvg_rpot_eq (μ : Measure Space) [IsFiniteMeasure μ] {a : Space} {R : ℝ} (hR : 0 < R)
    (hball : μ (Metric.ball a R) = 0) :
    (volume (Metric.ball a R)).toReal⁻¹ * ∫ x in Metric.ball a R, rpot μ x = rpot μ a := by
  have ha : pot μ a < ⊤ := pot_lt_top_of_ball_zero hR hball
  have hint := integrableOn_rpot_ball μ a hR
  have h1 := ballAvg_pot_eq μ a hR hball
  have hae : ∀ᵐ x : Space ∂(volume.restrict (Metric.ball a R)), pot μ x = ENNReal.ofReal (rpot μ x) := by
    filter_upwards [ae_restrict_of_ae (ae_pot_lt_top μ)] with x hx
    exact pot_eq_ofReal_rpot_of_lt_top hx
  rw [lintegral_congr_ae hae, ← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun x => rpot_nonneg μ x), pot_eq_ofReal_rpot_of_lt_top ha] at h1
  have hvol_pos : 0 < (volume (Metric.ball a R)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume a hR).ne' (measure_ball_lt_top (x := a) (r := R)).ne
  have hvol_eq : (volume (Metric.ball a R))⁻¹ = ENNReal.ofReal (volume (Metric.ball a R)).toReal⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hvol_pos, ENNReal.ofReal_toReal (measure_ball_lt_top (x := a) (r := R)).ne]
  rw [hvol_eq, ← ENNReal.ofReal_mul (inv_nonneg.mpr hvol_pos.le)] at h1
  exact (ENNReal.ofReal_eq_ofReal_iff
    (mul_nonneg (inv_nonneg.mpr hvol_pos.le) (integral_nonneg fun _ => rpot_nonneg μ _))
    (rpot_nonneg μ a)).mp h1

/-- Real-valued ball-mean equality for the single-point kernel `x ↦ ‖x - z‖⁻¹` off `{z}`. -/
lemma ballAvg_inv_norm_eq (a z : Space) {R : ℝ} (hR : 0 < R) (hz : R ≤ ‖a - z‖) :
    (volume (Metric.ball a R)).toReal⁻¹ * ∫ x in Metric.ball a R, ‖x - z‖⁻¹ = ‖a - z‖⁻¹ := by
  have h := lintegral_ball_inv_norm_eq a z hR
  rw [if_pos hz] at h
  have hint := integrableOn_inv_norm_ball a z hR
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ => inv_nonneg.mpr (norm_nonneg _))] at h
  have hvol_pos : 0 < (volume (Metric.ball a R)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume a hR).ne' (measure_ball_lt_top (x := a) (r := R)).ne
  have hvol_ne : volume (Metric.ball a R) ≠ ⊤ := (measure_ball_lt_top (x := a) (r := R)).ne
  have hto := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _ => inv_nonneg.mpr (norm_nonneg _)),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr (norm_nonneg _))] at hto
  rw [hto, ← mul_assoc, inv_mul_cancel₀ hvol_pos.ne', one_mul]

/-- Symmetry of mutual Newtonian energy: `∫⁻ x, pot μ x ∂ν = ∫⁻ y, pot ν y ∂μ`. -/
lemma mutualEnergy_comm (μ ν : Measure Space) [SFinite μ] [SFinite ν] :
    mutualEnergy μ ν = mutualEnergy ν μ := by
  simp only [mutualEnergy, pot]
  rw [lintegral_lintegral_swap measurable_newtonKernel.aemeasurable]
  refine lintegral_congr fun y => lintegral_congr fun x => ?_
  rw [newtonKernel_symm]

lemma energy_eq_iSup_energyTrunc (μ : Measure Space) [IsFiniteMeasure μ] :
    energy μ = ⨆ M : ℕ, ENNReal.ofReal (energyTrunc M μ) := by
  simp only [energy, mutualEnergy]
  have h1 : (∫⁻ x, pot μ x ∂μ) = ∫⁻ x, ⨆ M : ℕ, ENNReal.ofReal (potTrunc M μ x) ∂μ :=
    lintegral_congr fun x => pot_eq_iSup_potTrunc μ x
  rw [h1, lintegral_iSup]
  · refine iSup_congr fun M => ?_
    have hint : Integrable (potTrunc M μ) μ := by
      refine Integrable.mono' (integrable_const ((M + 1 : ℝ) * (μ Set.univ).toReal))
        (continuous_potTrunc M μ).aestronglyMeasurable ?_
      exact Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (potTrunc_nonneg M μ x)]
        exact potTrunc_le M μ x
    exact (ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun x => potTrunc_nonneg M μ x)).symm
  · intro M
    exact (continuous_potTrunc M μ).measurable.ennreal_ofReal
  · intro M₁ M₂ hM x
    exact ENNReal.ofReal_le_ofReal (potTrunc_mono hM μ x)

end PotentialBasics

section MinimumPrinciple

/-- Helper criterion showing sublevel sets `{x ∈ U | u x ≤ ε}` are compact when `u` is lsc on open `U`,
    stays strictly above `ε` near `frontier U`, and stays strictly above `ε` near `∞`. -/
lemma isCompact_sublevel_of_bdry_and_infty {U : Set Space} {u : Space → ℝ} {ε : ℝ}
    (hU : IsOpen U) (hlsc : LowerSemicontinuousOn u U)
    (hinf : ∃ R₀ : ℝ, ∀ x ∈ U, R₀ < ‖x‖ → ε < u x)
    (hbdry : ∀ p ∈ frontier U, ∀ᶠ x in 𝓝[U] p, ε < u x) :
    IsCompact {x ∈ U | u x ≤ ε} := by
  obtain ⟨R₀, hR₀⟩ := hinf
  have hbdd : Bornology.IsBounded {x ∈ U | u x ≤ ε} := by
    refine (Metric.isBounded_closedBall (x := (0 : Space)) (r := max R₀ 0)).subset ?_
    intro x ⟨hxU, hxu⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt; push Not at hgt
    have hlt : R₀ < ‖x‖ := lt_of_le_of_lt (le_max_left _ _) hgt
    linarith [hR₀ x hxU hlt]
  have hclosed : IsClosed {x ∈ U | u x ≤ ε} := by
    rw [← closure_subset_iff_isClosed]
    intro x hx
    have hx_clU : x ∈ closure U := closure_mono (fun y hy => hy.1) hx
    have hxU : x ∈ U := by
      by_contra hxnotU
      have hxfr : x ∈ frontier U := ⟨hx_clU, by rwa [hU.interior_eq]⟩
      have hev := hbdry x hxfr
      rw [eventually_nhdsWithin_iff] at hev
      obtain ⟨V, hVsub, hVopen, hxV⟩ := mem_nhds_iff.mp hev
      rcases mem_closure_iff.mp hx V hVopen hxV with ⟨y, hyV, hyU, hyu⟩
      linarith [hVsub hyV hyU]
    refine ⟨hxU, ?_⟩
    by_contra hgt; push Not at hgt
    have hev : ∀ᶠ y in 𝓝[U] x, ε < u y := hlsc x hxU ε hgt
    rw [nhdsWithin_eq_nhds.mpr (hU.mem_nhds hxU)] at hev
    obtain ⟨V, hVsub, hVopen, hxV⟩ := mem_nhds_iff.mp hev
    rcases mem_closure_iff.mp hx V hVopen hxV with ⟨y, hyV, _, hyu⟩
    have hygt : ε < u y := hVsub hyV
    linarith
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

/-- **Extreme-Point Minimum Principle** for superharmonic lsc functions on an arbitrary open set
    `U ⊆ Space`: if `u` is lsc on `U`, satisfies the ball-mean inequality on every closed ball
    inside `U`, and every negative sublevel `{x ∈ U | u x ≤ ε}` (`ε < 0`) is compact, then `0 ≤ u`
    everywhere on `U`. -/
theorem superharmonic_min_principle {U : Set Space} {u : Space → ℝ}
    (hU : IsOpen U) (hlsc : LowerSemicontinuousOn u U)
    (hmean : ∀ a ∈ U, ∀ R > 0, Metric.closedBall a R ⊆ U →
      IntegrableOn u (Metric.ball a R) volume ∧
      (volume (Metric.ball a R)).toReal⁻¹ * ∫ x in Metric.ball a R, u x ≤ u a)
    (hsub : ∀ ε < 0, IsCompact {x ∈ U | u x ≤ ε}) :
    ∀ x ∈ U, 0 ≤ u x := by
  intro x₀ hx₀
  by_contra hneg; push Not at hneg
  let ε : ℝ := u x₀ / 2
  have hε : ε < 0 := by change u x₀ / 2 < 0; linarith
  have hS_comp : IsCompact {x ∈ U | u x ≤ ε} := hsub ε hε
  have hS_ne : ({x ∈ U | u x ≤ ε}).Nonempty := ⟨x₀, hx₀, by change u x₀ ≤ u x₀ / 2; linarith⟩
  have hlsc_S : LowerSemicontinuousOn u {x ∈ U | u x ≤ ε} := hlsc.mono fun _ h => h.1
  obtain ⟨xmin, hxmin_S, hxmin⟩ := hlsc_S.exists_isMinOn hS_ne hS_comp
  let m : ℝ := u xmin
  have hm_le_x0 : m ≤ u x₀ := hxmin ⟨hx₀, by change u x₀ ≤ u x₀ / 2; linarith⟩
  have hm_neg : m < 0 := by linarith
  have hm_le : ∀ x ∈ U, m ≤ u x := by
    intro x hxU
    by_cases hle : u x ≤ ε
    · exact hxmin ⟨hxU, hle⟩
    · have : ε < u x := lt_of_not_ge hle
      have hx0_le : u x₀ ≤ ε := by change u x₀ ≤ u x₀ / 2; linarith
      linarith
  -- Consider the compact nonempty argmin set `T = {x ∈ U | u x ≤ m}`
  have hT_comp : IsCompact {x ∈ U | u x ≤ m} := hsub m hm_neg
  have hT_ne : ({x ∈ U | u x ≤ m}).Nonempty := ⟨xmin, hxmin_S.1, le_rfl⟩
  -- Pick `a ∈ T` maximizing `‖·‖`
  obtain ⟨a, haT, ha_max⟩ := hT_comp.exists_isMaxOn hT_ne continuous_norm.continuousOn
  have haU : a ∈ U := haT.1
  have hua : u a = m := le_antisymm haT.2 (hm_le a haU)
  -- Pick `R > 0` with `closedBall a R ⊆ U`
  obtain ⟨r₀, hr₀, hr₀U⟩ := Metric.isOpen_iff.mp hU a haU
  let R : ℝ := r₀ / 2
  have hR : 0 < R := by change 0 < r₀ / 2; linarith
  have hcb : Metric.closedBall a R ⊆ U := fun x hx => hr₀U (by
    rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hx
    have hRlt : R < r₀ := by change r₀ / 2 < r₀; linarith
    linarith)
  have hball_sub : Metric.ball a R ⊆ U := Metric.ball_subset_closedBall.trans hcb
  obtain ⟨hint_u, havg_u⟩ := hmean a haU R hR hcb
  -- Open nonempty region `W = ball a R ∩ {x | ‖a‖ < ‖x‖}` has strictly positive measure and `m < u x`
  let W : Set Space := Metric.ball a R ∩ {x : Space | ‖a‖ < ‖x‖}
  have hW_open : IsOpen W := Metric.isOpen_ball.inter (isOpen_lt continuous_const continuous_norm)
  have hW_ne : W.Nonempty := by
    by_cases ha0 : a = 0
    · refine ⟨(R / 2) • e0, ?_, ?_⟩
      · rw [ha0, Metric.mem_ball, dist_zero_right, norm_smul, norm_e0, mul_one,
          Real.norm_of_nonneg (by linarith : 0 ≤ R / 2)]
        linarith
      · show ‖a‖ < ‖(R / 2) • e0‖
        rw [ha0, norm_zero, norm_smul, norm_e0, mul_one,
          Real.norm_of_nonneg (by linarith : 0 ≤ R / 2)]
        linarith
    · have hapos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
      let v : Space := (1 + R / (2 * ‖a‖)) • a
      have hc_nn : 0 ≤ 1 + R / (2 * ‖a‖) := by positivity
      refine ⟨v, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm]
        have hsub_v : v - a = (R / (2 * ‖a‖)) • a := by
          simp only [v, add_smul, one_smul, add_sub_cancel_left]
        rw [hsub_v, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ R / (2 * ‖a‖))]
        have : R / (2 * ‖a‖) * ‖a‖ = R / 2 := by field_simp [hapos.ne']
        linarith
      · show ‖a‖ < ‖v‖
        rw [show ‖v‖ = (1 + R / (2 * ‖a‖)) * ‖a‖ by
          simp only [v, norm_smul, Real.norm_of_nonneg hc_nn]]
        have : (1 + R / (2 * ‖a‖)) * ‖a‖ = ‖a‖ + R / 2 := by field_simp [hapos.ne']
        linarith
  have hW_pos : 0 < volume W := hW_open.measure_pos volume hW_ne
  -- On `ball a R`, `u - m ≥ 0`; on `W ⊆ ball a R`, `u - m > 0`
  have hdiff_nn : ∀ x ∈ Metric.ball a R, 0 ≤ u x - m := fun x hx => sub_nonneg.mpr (hm_le x (hball_sub hx))
  have hdiff_pos : ∀ x ∈ W, 0 < u x - m := by
    intro x ⟨hxB, hxnorm⟩
    have hxU : x ∈ U := hball_sub hxB
    by_contra hle; push Not at hle
    have hxT : x ∈ {y ∈ U | u y ≤ m} := ⟨hxU, by linarith⟩
    have hnorm_le : ‖x‖ ≤ ‖a‖ := ha_max hxT
    change ‖a‖ < ‖x‖ at hxnorm
    linarith
  have hint_diff : IntegrableOn (fun x => u x - m) (Metric.ball a R) volume :=
    hint_u.sub (integrableOn_const (C := m) (hs := (measure_ball_lt_top (x := a) (r := R)).ne))
  have hsupp_sub : W ⊆ Function.support (fun x => u x - m) ∩ Metric.ball a R :=
    fun x hx => ⟨(hdiff_pos x hx).ne', hx.1⟩
  have hpos_int : 0 < ∫ x in Metric.ball a R, (u x - m) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (by filter_upwards [ae_restrict_mem measurableSet_ball] with x hx; exact hdiff_nn x hx)
      hint_diff]
    exact lt_of_lt_of_le hW_pos (measure_mono hsupp_sub)
  rw [integral_sub hint_u (integrableOn_const (C := m) (hs := (measure_ball_lt_top (x := a) (r := R)).ne)),
    setIntegral_const, smul_eq_mul] at hpos_int
  have hvol_pos : 0 < (volume (Metric.ball a R)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume a hR).ne' (measure_ball_lt_top (x := a) (r := R)).ne
  have havg_gt : m < (volume (Metric.ball a R)).toReal⁻¹ * ∫ x in Metric.ball a R, u x := by
    have hmul : (volume (Metric.ball a R)).toReal * m < ∫ x in Metric.ball a R, u x := by
      simpa [Measure.real] using sub_pos.mp hpos_int
    rwa [lt_inv_mul_iff₀ hvol_pos]
  linarith

end MinimumPrinciple

section EvansVasilescoAndDomination

/-- Real-valued `rpot μ` is lower semicontinuous on any set where `pot μ < ⊤`. -/
lemma lowerSemicontinuousOn_rpot_of_finite {μ : Measure Space} [IsFiniteMeasure μ] {s : Set Space}
    (hfin : ∀ x ∈ s, pot μ x < ⊤) : LowerSemicontinuousOn (rpot μ) s := by
  intro x hx y hy
  by_cases hy0 : y < 0
  · exact Eventually.of_forall fun z => lt_of_lt_of_le hy0 (rpot_nonneg μ z)
  · push Not at hy0
    have hpot : ENNReal.ofReal y < pot μ x := by
      rw [pot_eq_ofReal_rpot_of_lt_top (hfin x hx)]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hy0 hy)).mpr hy
    have hev := (lowerSemicontinuous_pot μ x (ENNReal.ofReal y) hpot).filter_mono (nhdsWithin_le_nhds (s := s))
    filter_upwards [hev, self_mem_nhdsWithin] with z hz hzs
    rw [pot_eq_ofReal_rpot_of_lt_top (hfin z hzs)] at hz
    by_contra hle; push Not at hle
    exact not_lt_of_ge (ENNReal.ofReal_le_ofReal hle) hz

/-- Real-valued `rpot μ` is lower semicontinuous wherever `pot μ` is everywhere finite. -/
lemma lowerSemicontinuous_rpot_of_finite {μ : Measure Space} [IsFiniteMeasure μ]
    (hfin : ∀ x : Space, pot μ x < ⊤) : LowerSemicontinuous (rpot μ) := by
  rw [← lowerSemicontinuousOn_univ_iff]
  exact lowerSemicontinuousOn_rpot_of_finite fun x _ => hfin x

/-- Pointwise Evans–Vasilesco domination from a nearest point `p ∈ E` to `x`. -/
lemma rpot_le_two_mul_of_nearest {μ₁ : Measure Space} {E : Set Space}
    (hμ₁E : μ₁ Eᶜ = 0) {x p : Space} (hp_min : ∀ y ∈ E, ‖x - p‖ ≤ ‖x - y‖)
    (hfin_x : pot μ₁ x < ⊤) (hfin_p : pot μ₁ p < ⊤) :
    rpot μ₁ x ≤ 2 * rpot μ₁ p := by
  have haeE : ∀ᵐ y : Space ∂μ₁, y ∈ E := by
    rw [ae_iff]
    have hset : {y : Space | ¬ y ∈ E} = Eᶜ := rfl
    rw [hset]; exact hμ₁E
  have hEV_dom : pot μ₁ x ≤ 2 * pot μ₁ p := by
    calc pot μ₁ x
        = ∫⁻ y, newtonKernel x y ∂μ₁ := rfl
      _ ≤ ∫⁻ y, 2 * newtonKernel p y ∂μ₁ := by
          refine lintegral_mono_ae ?_
          filter_upwards [haeE] with y hyE
          by_cases hyp : p = y
          · subst hyp; rw [newtonKernel_self, ENNReal.mul_top (by norm_num)]; exact le_top
          · by_cases hyx : x = y
            · subst hyx
              have hxp0 : ‖x - p‖ ≤ 0 := by simpa using hp_min x hyE
              have hxp : x = p := sub_eq_zero.mp (norm_le_zero_iff.mp hxp0)
              exact absurd hxp.symm hyp
            · rw [newtonKernel_eq_ofReal_inv hyx, newtonKernel_eq_ofReal_inv hyp]
              have htwo : (2 : ℝ≥0∞) * ENNReal.ofReal ‖p - y‖⁻¹ = ENNReal.ofReal (2 * ‖p - y‖⁻¹) := by
                rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
              rw [htwo]
              apply ENNReal.ofReal_le_ofReal
              have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
              have hpy_pos : 0 < ‖p - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyp)
              have hpy_le : ‖p - y‖ ≤ 2 * ‖x - y‖ := by
                have htri : ‖p - y‖ ≤ ‖p - x‖ + ‖x - y‖ := by
                  simpa [sub_eq_add_neg, add_assoc] using norm_add_le (p - x) (x - y)
                have hmin : ‖x - p‖ ≤ ‖x - y‖ := hp_min y hyE
                rw [norm_sub_rev p x] at htri
                linarith
              rw [inv_le_iff_one_le_mul₀ hxy_pos, mul_assoc, mul_comm ‖p - y‖⁻¹, ← mul_assoc]
              rw [← div_eq_mul_inv, one_le_div hpy_pos]
              linarith
      _ = 2 * pot μ₁ p := lintegral_const_mul _ (measurable_newtonKernel_right p)
  rw [pot_eq_ofReal_rpot_of_lt_top hfin_x, pot_eq_ofReal_rpot_of_lt_top hfin_p] at hEV_dom
  have htwo : (2 : ℝ≥0∞) * ENNReal.ofReal (rpot μ₁ p) = ENNReal.ofReal (2 * rpot μ₁ p) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  rw [htwo] at hEV_dom
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) (rpot_nonneg μ₁ p))).mp hEV_dom

/-- If `f + g` is continuous on `s` and both `f` and `g` are lower semicontinuous on `s`, then `f` is
    continuous on `s`. -/
lemma continuousOn_of_lsc_add_lsc {s : Set Space} {f g : Space → ℝ}
    (hsum : ContinuousOn (fun x => f x + g x) s)
    (hf : LowerSemicontinuousOn f s) (hg : LowerSemicontinuousOn g s) :
    ContinuousOn f s := by
  intro x hx
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have h1 := Metric.continuousWithinAt_iff.mp (hsum x hx) (ε / 2) (by linarith)
  have h2 := hf x hx (f x - ε) (by linarith)
  have h3 := hg x hx (g x - ε / 2) (by linarith)
  rw [eventually_nhdsWithin_iff] at h2 h3
  obtain ⟨δ₁, hδ₁, hB₁⟩ := h1
  obtain ⟨δ₂, hδ₂, hB₂⟩ := Metric.eventually_nhds_iff.mp h2
  obtain ⟨δ₃, hδ₃, hB₃⟩ := Metric.eventually_nhds_iff.mp h3
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), ?_⟩
  intro y hy hdist
  have hd1 : dist y x < δ₁ := lt_of_lt_of_le hdist (min_le_left _ _)
  have hd2 : dist y x < δ₂ := lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_left _ _))
  have hd3 : dist y x < δ₃ := lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_right _ _))
  have hsum_bd : |(f y + g y) - (f x + g x)| < ε / 2 := by
    simpa [Real.dist_eq] using hB₁ hy hd1
  have hf_lo : f x - ε < f y := hB₂ hd2 hy
  have hg_lo : g x - ε / 2 < g y := hB₃ hd3 hy
  rw [Real.dist_eq, abs_lt]
  constructor
  · linarith
  · linarith [(abs_lt.mp hsum_bd).2]

/-- **Evans–Vasilesco Continuity Theorem:** If `μ` is a finite measure supported on a compact set `E`,
    `pot μ < ⊤` on `E`, and `rpot μ` is continuous on `E`, then `pot μ < ⊤` everywhere and `rpot μ`
    is continuous on ALL of `Space`. -/
theorem evans_vasilesco_continuous {μ : Measure Space} [IsFiniteMeasure μ] {E : Set Space}
    (hE : IsCompact E) (hμE : μ Eᶜ = 0)
    (hfinE : ∀ x ∈ E, pot μ x < ⊤) (hcontE : ContinuousOn (rpot μ) E) :
    (∀ x : Space, pot μ x < ⊤) ∧ Continuous (rpot μ) := by
  have hfin : ∀ x : Space, pot μ x < ⊤ := by
    intro x
    by_cases hxE : x ∈ E
    · exact hfinE x hxE
    · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hE.isClosed.isOpen_compl x hxE
      exact pot_lt_top_of_ball_zero hr (measure_mono_null hball hμE)
  refine ⟨hfin, ?_⟩
  rw [continuous_iff_continuousAt]
  intro x₀
  by_cases hx₀E : x₀ ∈ E
  · -- Evans–Vasilesco continuity at `x₀ ∈ E`
    have hlsc : LowerSemicontinuous (rpot μ) := lowerSemicontinuous_rpot_of_finite hfin
    rw [Metric.continuousAt_iff]
    intro ε hε
    -- Lower semicontinuity gives the lower half `rpot μ x₀ - ε < rpot μ x`
    have hlow := Metric.eventually_nhds_iff.mp (hlsc x₀ (rpot μ x₀ - ε) (by linarith))
    obtain ⟨δ_low, hδ_low, hB_low⟩ := hlow
    -- Shrinking ball integral around `x₀` tends to `0` by DCT (since `μ {x₀} = 0` and `‖x₀ - ·‖⁻¹ ∈ L¹(μ)`)
    have hsing : μ {x₀} = 0 := measure_singleton_zero_of_pot_lt_top (hfin x₀)
    have hint0 : Integrable (fun y : Space => ‖x₀ - y‖⁻¹) μ := integrable_inv_norm_of_pot_lt_top (hfin x₀)
    have hshrink : Tendsto (fun n : ℕ => ∫ y, (Metric.ball x₀ (1 / (n + 1 : ℝ))).indicator
        (fun y => ‖x₀ - y‖⁻¹) y ∂μ) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∫ _ : Space, (0 : ℝ) ∂μ := by simp
      rw [h0]
      refine tendsto_integral_of_dominated_convergence (fun y => ‖x₀ - y‖⁻¹) ?_ hint0 ?_ ?_
      · intro n
        exact (((continuous_const.sub continuous_id).norm.measurable.inv).indicator
          measurableSet_ball).aestronglyMeasurable
      · intro n
        exact Eventually.of_forall fun y => by
          by_cases hy : y ∈ Metric.ball x₀ (1 / (n + 1 : ℝ))
          · rw [Set.indicator_of_mem hy, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
          · rw [Set.indicator_of_notMem hy, norm_zero]; exact inv_nonneg.mpr (norm_nonneg _)
      · have hne : ∀ᵐ y : Space ∂μ, y ≠ x₀ := by rw [ae_iff]; simpa using hsing
        filter_upwards [hne] with y hy
        have hpos : 0 < dist y x₀ := dist_pos.mpr hy
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hpos
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
        have hnot : y ∉ Metric.ball x₀ (1 / (n + 1 : ℝ)) := by
          rw [Metric.mem_ball, not_lt]
          have hmono : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
          linarith
        exact Set.indicator_of_notMem hnot _
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hshrink (ε / 6) (by linarith))
    set δ : ℝ := 1 / (N + 1 : ℝ)
    have hδ_pos : 0 < δ := by positivity
    have hsmall : ∫ y in Metric.ball x₀ δ, ‖x₀ - y‖⁻¹ ∂μ < ε / 6 := by
      have hN0 := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (integral_nonneg fun y => Set.indicator_nonneg (fun _ _ => inv_nonneg.mpr (norm_nonneg _)) y)] at hN0
      rwa [← integral_indicator measurableSet_ball]
    -- Split `μ = μ₁ + μ₂` with `μ₁ = μ.restrict (ball x₀ δ)`, `μ₂ = μ.restrict (ball x₀ δ)ᶜ`
    let μ₁ : Measure Space := μ.restrict (Metric.ball x₀ δ)
    let μ₂ : Measure Space := μ.restrict (Metric.ball x₀ δ)ᶜ
    have hfin₁ : ∀ x, pot μ₁ x < ⊤ := fun x => lt_of_le_of_lt (pot_restrict_le μ _ x) (hfin x)
    have hfin₂ : ∀ x, pot μ₂ x < ⊤ := fun x => lt_of_le_of_lt (pot_restrict_le μ _ x) (hfin x)
    have hrpot_split : ∀ x : Space, rpot μ x = rpot μ₁ x + rpot μ₂ x := fun x => by
      have hsplit := pot_eq_restrict_add_compl μ (measurableSet_ball (x := x₀) (ε := δ)) x
      rw [pot_eq_ofReal_rpot_of_lt_top (hfin x), pot_eq_ofReal_rpot_of_lt_top (hfin₁ x),
        pot_eq_ofReal_rpot_of_lt_top (hfin₂ x),
        ← ENNReal.ofReal_add (rpot_nonneg μ₁ x) (rpot_nonneg μ₂ x)] at hsplit
      exact (ENNReal.ofReal_eq_ofReal_iff (rpot_nonneg μ x)
        (add_nonneg (rpot_nonneg μ₁ x) (rpot_nonneg μ₂ x))).mp hsplit
    -- `rpot μ₂` is continuous at `x₀` since `μ₂ (ball x₀ δ) = 0`
    have hμ₂_ball : μ₂ (Metric.ball x₀ δ) = 0 := by
      simp [μ₂, Measure.restrict_apply measurableSet_ball]
    have hcont₂ : ContinuousAt (rpot μ₂) x₀ := continuousAt_rpot_of_ball_zero hδ_pos hμ₂_ball
    obtain ⟨η₁, hη₁, hBη₁⟩ := Metric.continuousAt_iff.mp hcont₂ (ε / 3) (by linarith)
    -- `rpot μ₁ = rpot μ - rpot μ₂` is continuous on `E` at `x₀`
    have hcont₁E : ContinuousWithinAt (rpot μ₁) E x₀ := by
      have heq : rpot μ₁ = fun x => rpot μ x - rpot μ₂ x := funext fun x => by linarith [hrpot_split x]
      rw [heq]
      exact (hcontE x₀ hx₀E).sub hcont₂.continuousWithinAt
    obtain ⟨η₂, hη₂, hBη₂⟩ := Metric.continuousWithinAt_iff.mp hcont₁E (ε / 6) (by linarith)
    -- Choose `η = min δ_low (min η₁ (η₂ / 2))`
    refine ⟨min δ_low (min η₁ (η₂ / 2)), lt_min hδ_low (lt_min hη₁ (by linarith)), ?_⟩
    intro x hx
    have hx_low : dist x x₀ < δ_low := lt_of_lt_of_le hx (min_le_left _ _)
    have hx_η₁ : dist x x₀ < η₁ := lt_of_lt_of_le hx (le_trans (min_le_right _ _) (min_le_left _ _))
    have hx_η₂ : dist x x₀ < η₂ / 2 := lt_of_lt_of_le hx (le_trans (min_le_right _ _) (min_le_right _ _))
    -- Pick nearest point `p ∈ E` minimizing `‖x - p‖` on compact nonempty `E`
    obtain ⟨p, hpE, hp_min⟩ := hE.exists_isMinOn ⟨x₀, hx₀E⟩ (continuous_const.sub continuous_id).norm.continuousOn
    have hpx_le : ‖x - p‖ ≤ ‖x - x₀‖ := hp_min hx₀E
    have hpx₀ : dist p x₀ < η₂ := by
      have htri : dist p x₀ ≤ dist p x + dist x x₀ := dist_triangle p x x₀
      rw [dist_comm p x] at htri
      have hxp : dist x p ≤ dist x x₀ := by rwa [dist_eq_norm, dist_eq_norm]
      linarith
    have hrpot₁_p : rpot μ₁ p < ε / 3 := by
      have h1 : |rpot μ₁ p - rpot μ₁ x₀| < ε / 6 := by simpa [Real.dist_eq] using hBη₂ hpE hpx₀
      have h0 : rpot μ₁ x₀ < ε / 6 := hsmall
      linarith [(abs_lt.mp h1).2]
    have hμ₁E : μ₁ Eᶜ = 0 :=
      le_antisymm (le_trans (Measure.restrict_le_self (μ := μ) (s := Metric.ball x₀ δ) Eᶜ) (le_of_eq hμE)) zero_le
    have hrpot₁_x : rpot μ₁ x ≤ 2 * rpot μ₁ p :=
      rpot_le_two_mul_of_nearest hμ₁E (fun y hy => hp_min hy) (hfin₁ x) (hfin₁ p)
    have hrpot₂_x : rpot μ₂ x < rpot μ₂ x₀ + ε / 3 := by
      have h := hBη₁ hx_η₁
      rw [Real.dist_eq, abs_lt] at h
      linarith
    have hup : rpot μ x < rpot μ x₀ + ε := by
      have h1 : rpot μ₁ x < 2 * (ε / 3) := by linarith
      have h2 : rpot μ₂ x₀ ≤ rpot μ x₀ := by linarith [hrpot_split x₀, rpot_nonneg μ₁ x₀]
      linarith [hrpot_split x]
    have hlo : rpot μ x₀ - ε < rpot μ x := hB_low hx_low
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  · -- Off compact `E`, `rpot μ` is immediately continuous at `x₀`
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hE.isClosed.isOpen_compl x₀ hx₀E
    exact continuousAt_rpot_of_ball_zero hr (measure_mono_null hball hμE)

/-- **Unified Domination Principle:** Suppose `μ` is a finite measure supported on compact `K`,
    `P` is a closed pole set disjoint from `K`, `h : Space → ℝ` is nonnegative, continuous, and
    superharmonic on `Pᶜ`, and `h x → +∞` at every `p ∈ P`. If `pot μ x ≤ ENNReal.ofReal (h x)`
    for `μ`-a.e. `x`, then `pot μ x ≤ ENNReal.ofReal (h x)` for ALL `x ∈ Pᶜ`! -/
theorem domination_principle {μ : Measure Space} [IsFiniteMeasure μ]
    {K P : Set Space} (hK : IsCompact K) (hμK : μ Kᶜ = 0)
    (hP_closed : IsClosed P) (hKP : Disjoint K P)
    {h : Space → ℝ} (hh_cont : ContinuousOn h Pᶜ) (hh_nn : ∀ x ∈ Pᶜ, 0 ≤ h x)
    (hh_super : ∀ a ∈ Pᶜ, ∀ R > 0, Metric.closedBall a R ⊆ Pᶜ →
      IntegrableOn h (Metric.ball a R) volume ∧
      (volume (Metric.ball a R)).toReal⁻¹ * ∫ x in Metric.ball a R, h x ≤ h a)
    (hh_pole : ∀ p ∈ P, Tendsto h (𝓝[Pᶜ] p) atTop)
    (hae : ∀ᵐ x : Space ∂μ, pot μ x ≤ ENNReal.ofReal (h x)) :
    ∀ x ∈ Pᶜ, pot μ x ≤ ENNReal.ofReal (h x) := by
  have hae_fin : ∀ᵐ x : Space ∂μ, pot μ x < ⊤ := by
    filter_upwards [hae] with x hx
    exact lt_of_le_of_lt hx ENNReal.ofReal_lt_top
  -- For `μ`-a.e. `x`, `potTrunc M μ x → rpot μ x` as `M → ∞`
  have hae_tendsto : ∀ᵐ x : Space ∂μ, Tendsto (fun M : ℕ => potTrunc M μ x) atTop (𝓝 (rpot μ x)) := by
    filter_upwards [hae_fin] with x hx
    have hsup : ⨆ M : ℕ, ENNReal.ofReal (potTrunc M μ x) = ENNReal.ofReal (rpot μ x) := by
      rw [← pot_eq_iSup_potTrunc, pot_eq_ofReal_rpot_of_lt_top hx]
    have hmono : Monotone (fun M : ℕ => potTrunc M μ x) := fun _ _ hM => potTrunc_mono hM μ x
    have hbdd : BddAbove (Set.range fun M : ℕ => potTrunc M μ x) := by
      refine ⟨rpot μ x, ?_⟩
      rintro _ ⟨M, rfl⟩
      have hle : ENNReal.ofReal (potTrunc M μ x) ≤ ENNReal.ofReal (rpot μ x) := by
        rw [← hsup]; exact le_iSup (fun k => ENNReal.ofReal (potTrunc k μ x)) M
      exact (ENNReal.ofReal_le_ofReal_iff (rpot_nonneg μ x)).mp hle
    have hlim := tendsto_atTop_ciSup hmono hbdd
    have hlim_eq : (⨆ M : ℕ, potTrunc M μ x) = rpot μ x := by
      apply le_antisymm
      · refine ciSup_le fun M => ?_
        have hle : ENNReal.ofReal (potTrunc M μ x) ≤ ENNReal.ofReal (rpot μ x) := by
          rw [← hsup]; exact le_iSup (fun k => ENNReal.ofReal (potTrunc k μ x)) M
        exact (ENNReal.ofReal_le_ofReal_iff (rpot_nonneg μ x)).mp hle
      · have hle : ENNReal.ofReal (rpot μ x) ≤ ENNReal.ofReal (⨆ M : ℕ, potTrunc M μ x) := by
          rw [← hsup]
          exact iSup_le fun M => ENNReal.ofReal_le_ofReal (le_ciSup hbdd M)
        have hnn : 0 ≤ ⨆ M : ℕ, potTrunc M μ x :=
          le_trans (potTrunc_nonneg 0 μ x) (le_ciSup hbdd 0)
        exact (ENNReal.ofReal_le_ofReal_iff hnn).mp hle
    rwa [hlim_eq] at hlim
  -- Measurability of `x ↦ (pot μ x).toReal` (which equals `rpot μ x` `μ`-a.e.)
  let g : Space → ℝ := fun x => (pot μ x).toReal
  have hg_sm : StronglyMeasurable g := (measurable_pot μ).ennreal_toReal.stronglyMeasurable
  have hae_tendsto_g : ∀ᵐ x : Space ∂μ, Tendsto (fun M : ℕ => potTrunc M μ x) atTop (𝓝 (g x)) := by
    filter_upwards [hae_fin, hae_tendsto] with x hx ht
    rwa [show g x = rpot μ x from toReal_pot_eq_rpot_of_lt_top hx]
  -- Pick a measurable null superset `N₀` of the exceptional set `{x | ¬ (x ∈ K ∧ pot μ x ≤ ofReal (h x))}`
  have hae_K : ∀ᵐ x : Space ∂μ, x ∈ K ∧ pot μ x ≤ ENNReal.ofReal (h x) := by
    have hKae : ∀ᵐ x : Space ∂μ, x ∈ K := by
      rw [ae_iff]; have hset : {x : Space | ¬ x ∈ K} = Kᶜ := rfl; rw [hset]; exact hμK
    exact hKae.and hae
  obtain ⟨N₀, hN₀_sub, hN₀_meas, hN₀_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hae_K)
  -- For each `k : ℕ`, Egorov + inner regularity give compact `E_k ⊆ K \ N₀` with `μ (E_kᶜ) < 2 / (k + 1)`
  -- and uniform convergence `potTrunc M μ → g` on `E_k`
  have hex_compact : ∀ k : ℕ, ∃ E : Set Space,
      IsCompact E ∧ E ⊆ K ∧ (∀ x ∈ E, pot μ x ≤ ENNReal.ofReal (h x)) ∧
      TendstoUniformlyOn (fun M => potTrunc M μ) g atTop E ∧
      μ Eᶜ < ENNReal.ofReal (2 / (k + 1 : ℝ)) := by
    intro k
    have hεk : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
    obtain ⟨t, ht_meas, ht_le, hunif⟩ := tendstoUniformlyOn_of_ae_tendsto'
      (fun M => (continuous_potTrunc M μ).stronglyMeasurable) hg_sm hae_tendsto_g (ε := 1 / (k + 1 : ℝ)) hεk
    let A : Set Space := (t ∪ N₀)ᶜ
    have hA_meas : MeasurableSet A := (ht_meas.union hN₀_meas).compl
    have hA_fin : μ A ≠ ⊤ := measure_ne_top μ A
    have hε_ne : ENNReal.ofReal (1 / (k + 1 : ℝ)) ≠ 0 := (ENNReal.ofReal_pos.mpr hεk).ne'
    obtain ⟨E, hEA, hE_comp, hE_diff⟩ := hA_meas.exists_isCompact_sdiff_lt hA_fin hε_ne
    refine ⟨E, hE_comp, ?_, ?_, hunif.mono (fun x hx => fun hxt => hEA hx (Or.inl hxt)), ?_⟩
    · intro x hx
      have hnotN : x ∉ N₀ := fun h => hEA hx (Or.inr h)
      have hnot : x ∉ {y | ¬ (y ∈ K ∧ pot μ y ≤ ENNReal.ofReal (h y))} := fun h => hnotN (hN₀_sub h)
      exact (not_not.mp hnot).1
    · intro x hx
      have hnotN : x ∉ N₀ := fun h => hEA hx (Or.inr h)
      have hnot : x ∉ {y | ¬ (y ∈ K ∧ pot μ y ≤ ENNReal.ofReal (h y))} := fun h => hnotN (hN₀_sub h)
      exact (not_not.mp hnot).2
    · have hsub : Eᶜ ⊆ (A \ E) ∪ t ∪ N₀ := by
        intro x hx
        by_cases hxA : x ∈ A
        · exact Or.inl (Or.inl ⟨hxA, hx⟩)
        · simp only [A, Set.mem_compl_iff, Set.mem_union, not_not] at hxA
          rcases hxA with hxt | hxN
          · exact Or.inl (Or.inr hxt)
          · exact Or.inr hxN
      calc μ Eᶜ
          ≤ μ ((A \ E) ∪ t ∪ N₀) := measure_mono hsub
        _ ≤ μ ((A \ E) ∪ t) + μ N₀ := measure_union_le _ _
        _ ≤ (μ (A \ E) + μ t) + μ N₀ := add_le_add_left (measure_union_le _ _) _
        _ = μ (A \ E) + μ t := by rw [hN₀_zero, add_zero]
        _ < ENNReal.ofReal (1 / (k + 1 : ℝ)) + ENNReal.ofReal (1 / (k + 1 : ℝ)) :=
            ENNReal.add_lt_add_of_lt_of_le (measure_ne_top μ t) hE_diff ht_le
        _ = ENNReal.ofReal (2 / (k + 1 : ℝ)) := by
            rw [← ENNReal.ofReal_add hεk.le hεk.le]; congr 1; ring
  choose E hE_comp hE_subK hE_le hE_unif hE_meas using hex_compact
  -- Build monotone increasing compact chain `F k = ⋃ i ∈ Finset.range (k + 1), E i`
  let F : ℕ → Set Space := fun k => ⋃ i ∈ Finset.range (k + 1), E i
  have hF_comp : ∀ k, IsCompact (F k) := fun k =>
    (Finset.range (k + 1)).isCompact_biUnion fun i _ => hE_comp i
  have hF_subK : ∀ k, F k ⊆ K := fun k x hx => by
    rcases Set.mem_iUnion₂.mp hx with ⟨i, _, hxi⟩; exact hE_subK i hxi
  have hF_le : ∀ k, ∀ x ∈ F k, pot μ x ≤ ENNReal.ofReal (h x) := fun k x hx => by
    rcases Set.mem_iUnion₂.mp hx with ⟨i, _, hxi⟩; exact hE_le i x hxi
  -- On each `F k`, `rpot μ` is continuous (uniform limit of continuous `potTrunc M μ` on finite union!)
  have hF_cont_g : ∀ k, ContinuousOn g (F k) := by
    intro k
    have hunif_F : TendstoUniformlyOn (fun M => potTrunc M μ) g atTop (F k) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have hexN : ∀ i ∈ Finset.range (k + 1), ∃ N : ℕ, ∀ M ≥ N, ∀ x ∈ E i, dist (g x) (potTrunc M μ x) < ε :=
        fun i _ => Filter.eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp (hE_unif i)) ε hε)
      choose Ni hNi using hexN
      let Nmax : ℕ := (Finset.range (k + 1)).attach.sup fun i => Ni i.1 i.2
      refine Filter.eventually_atTop.mpr ⟨Nmax, fun M hM x hx => ?_⟩
      rcases Set.mem_iUnion₂.mp hx with ⟨i, hi, hxi⟩
      have hle : Ni i hi ≤ Nmax :=
        Finset.le_sup (f := fun j : {j // j ∈ Finset.range (k + 1)} => Ni j.1 j.2)
          (Finset.mem_attach _ ⟨i, hi⟩)
      exact hNi i hi M (le_trans hle hM) x hxi
    exact hunif_F.continuousOn (Eventually.of_forall fun M => (continuous_potTrunc M μ).continuousOn).frequently
  -- For every `k`, show `pot (μ.restrict (F k)) x ≤ ENNReal.ofReal (h x)` for ALL `x ∈ Pᶜ`!
  have hFk_dom : ∀ k, ∀ x ∈ Pᶜ, pot (μ.restrict (F k)) x ≤ ENNReal.ofReal (h x) := by
    intro k
    let μk : Measure Space := μ.restrict (F k)
    let νk : Measure Space := μ.restrict (F k)ᶜ
    have hFk_meas : MeasurableSet (F k) := (hF_comp k).isClosed.measurableSet
    have hfin_Fk : ∀ x ∈ F k, pot μ x < ⊤ := fun x hx =>
      lt_of_le_of_lt (hF_le k x hx) ENNReal.ofReal_lt_top
    have hfin_μk : ∀ x ∈ F k, pot μk x < ⊤ := fun x hx =>
      lt_of_le_of_lt (pot_restrict_le μ (F k) x) (hfin_Fk x hx)
    have hfin_νk : ∀ x ∈ F k, pot νk x < ⊤ := fun x hx =>
      lt_of_le_of_lt (pot_restrict_le μ (F k)ᶜ x) (hfin_Fk x hx)
    have hcont_rpot_Fk : ContinuousOn (rpot μ) (F k) := by
      refine (hF_cont_g k).congr fun x hx => ?_
      exact (toReal_pot_eq_rpot_of_lt_top (hfin_Fk x hx)).symm
    have hsplit_Fk : ∀ x ∈ F k, rpot μk x + rpot νk x = rpot μ x := fun x hx => by
      have hs := pot_eq_restrict_add_compl μ hFk_meas x
      rw [pot_eq_ofReal_rpot_of_lt_top (hfin_Fk x hx),
        pot_eq_ofReal_rpot_of_lt_top (hfin_μk x hx),
        pot_eq_ofReal_rpot_of_lt_top (hfin_νk x hx),
        ← ENNReal.ofReal_add (rpot_nonneg μk x) (rpot_nonneg νk x)] at hs
      exact ((ENNReal.ofReal_eq_ofReal_iff (rpot_nonneg μ x)
        (add_nonneg (rpot_nonneg μk x) (rpot_nonneg νk x))).mp hs).symm
    have hlsc_μk : LowerSemicontinuousOn (rpot μk) (F k) :=
      lowerSemicontinuousOn_rpot_of_finite hfin_μk
    have hlsc_νk : LowerSemicontinuousOn (rpot νk) (F k) :=
      lowerSemicontinuousOn_rpot_of_finite hfin_νk
    have hcont_μk_Fk : ContinuousOn (rpot μk) (F k) :=
      continuousOn_of_lsc_add_lsc (hcont_rpot_Fk.congr hsplit_Fk) hlsc_μk hlsc_νk
    have hμk_compl : μk (F k)ᶜ = 0 := by simp [μk, Measure.restrict_apply hFk_meas.compl]
    obtain ⟨hfin_μk_all, hcont_μk_all⟩ :=
      evans_vasilesco_continuous (hF_comp k) hμk_compl hfin_μk hcont_μk_Fk
    -- Apply `superharmonic_min_principle` to `u x = h x - rpot μk x` on `U = (F k ∪ P)ᶜ`
    let U : Set Space := (F k ∪ P)ᶜ
    have hU_open : IsOpen U := ((hF_comp k).isClosed.union hP_closed).isOpen_compl
    have hU_subP : U ⊆ Pᶜ := fun x hx hxP => hx (Or.inr hxP)
    let u : Space → ℝ := fun x => h x - rpot μk x
    have hu_lsc : LowerSemicontinuousOn u U :=
      ((hh_cont.mono hU_subP).sub hcont_μk_all.continuousOn).lowerSemicontinuousOn
    have hu_mean : ∀ a ∈ U, ∀ R > 0, Metric.closedBall a R ⊆ U →
        IntegrableOn u (Metric.ball a R) volume ∧
        (volume (Metric.ball a R)).toReal⁻¹ * ∫ x in Metric.ball a R, u x ≤ u a := by
      intro a ha R hR hcb
      obtain ⟨hint_h, havg_h⟩ := hh_super a (hU_subP ha) R hR (hcb.trans hU_subP)
      have hμk_ball : μk (Metric.ball a R) = 0 := by
        refine measure_mono_null (fun x hx => ?_) hμk_compl
        exact fun hxF => hcb (Metric.ball_subset_closedBall hx) (Or.inl hxF)
      have hint_p := integrableOn_rpot_ball μk a hR
      have havg_p := ballAvg_rpot_eq μk hR hμk_ball
      refine ⟨hint_h.sub hint_p, ?_⟩
      rw [integral_sub hint_h hint_p, mul_sub, havg_p]
      linarith
    -- Boundedness of `K` gives `R₀` with `F k ⊆ closedBall 0 R₀`
    obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : Space)
    have hμk_cb : μk (Metric.closedBall (0 : Space) R₀)ᶜ = 0 :=
      measure_mono_null (fun x hx hxF => hx (hR₀ (hF_subK k hxF))) hμk_compl
    have hu_sub : ∀ ε < 0, IsCompact {x ∈ U | u x ≤ ε} := by
      intro ε hε
      refine isCompact_sublevel_of_bdry_and_infty hU_open hu_lsc ?_ ?_
      · -- Near infinity: `rpot μk x → 0` and `h x ≥ 0`
        let R₁ : ℝ := max R₀ 0 + ((μk Set.univ).toReal + 1) / (-ε)
        refine ⟨R₁, fun x hxU hxn => ?_⟩
        have hneg_ε : 0 < -ε := by linarith
        have hpos_term : 0 < ((μk Set.univ).toReal + 1) / (-ε) :=
          div_pos (by linarith [ENNReal.toReal_nonneg (a := μk Set.univ)]) hneg_ε
        have hxn' : max R₀ 0 + ((μk Set.univ).toReal + 1) / (-ε) < ‖x‖ := hxn
        have hxR₀ : R₀ < ‖x‖ := by linarith [le_max_left R₀ 0]
        have hle := rpot_le_of_support_closedBall hμk_cb hxR₀
        have hdiff : ((μk Set.univ).toReal + 1) / (-ε) < ‖x‖ - R₀ := by
          linarith [le_max_left R₀ 0]
        have hinv : (‖x‖ - R₀)⁻¹ * (μk Set.univ).toReal < -ε := by
          have hpos : 0 < ‖x‖ - R₀ := by linarith
          rw [inv_mul_eq_div, div_lt_iff₀ hpos]
          have hmul : (μk Set.univ).toReal + 1 < (-ε) * (‖x‖ - R₀) := by
            rwa [div_lt_iff₀ hneg_ε, mul_comm] at hdiff
          linarith
        have hnn : 0 ≤ h x := hh_nn x (hU_subP hxU)
        change ε < h x - rpot μk x
        linarith
      · -- Near `frontier U ⊆ F k ∪ P`
        intro p hp
        have hp_mem : p ∈ F k ∪ P := by
          have hcl : frontier U ⊆ Uᶜ := by
            intro q hq hqU; exact hq.2 (hU_open.interior_eq.symm ▸ hqU)
          have hnotU : p ∉ U := hcl hp
          by_contra hnot; exact hnotU hnot
        rcases hp_mem with hpF | hpP
        · have hpP : p ∈ Pᶜ := Set.disjoint_left.mp hKP (hF_subK k hpF)
          have hup_ge : 0 ≤ u p := by
            have hle : pot μk p ≤ ENNReal.ofReal (h p) :=
              le_trans (pot_restrict_le μ (F k) p) (hF_le k p hpF)
            rw [pot_eq_ofReal_rpot_of_lt_top (hfin_μk_all p)] at hle
            have hrle : rpot μk p ≤ h p := (ENNReal.ofReal_le_ofReal_iff (hh_nn p hpP)).mp hle
            change 0 ≤ h p - rpot μk p
            linarith
          have hu_cont_p : ContinuousAt u p :=
            (hh_cont.continuousAt (hP_closed.isOpen_compl.mem_nhds hpP)).sub hcont_μk_all.continuousAt
          have hev := (hu_cont_p.eventually (isOpen_Ioi.mem_nhds (show ε < u p by linarith)))
          exact hev.filter_mono nhdsWithin_le_nhds
        · have hbd_p : ∀ᶠ x in 𝓝 p, rpot μk x < rpot μk p + 1 :=
            hcont_μk_all.continuousAt.eventually (isOpen_Iio.mem_nhds (show rpot μk p < rpot μk p + 1 by linarith))
          have hpole_p : ∀ᶠ x in 𝓝[Pᶜ] p, ε + (rpot μk p + 1) < h x :=
            (hh_pole p hpP).eventually (eventually_gt_atTop _)
          have hle_filt : 𝓝[U] p ≤ 𝓝[Pᶜ] p := nhdsWithin_mono p hU_subP
          filter_upwards [hbd_p.filter_mono nhdsWithin_le_nhds, hpole_p.filter_mono hle_filt] with x hx1 hx2
          change ε < h x - rpot μk x
          linarith
    have hmin := superharmonic_min_principle hU_open hu_lsc hu_mean hu_sub
    intro x hxP
    by_cases hxF : x ∈ F k
    · exact le_trans (pot_restrict_le μ (F k) x) (hF_le k x hxF)
    · have hxU : x ∈ U := fun h => h.elim hxF hxP
      have hge : 0 ≤ h x - rpot μk x := hmin x hxU
      rw [pot_eq_ofReal_rpot_of_lt_top (hfin_μk_all x)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  -- Finally let `k → ∞` via Monotone Convergence Theorem!
  let Finf : Set Space := ⋃ k : ℕ, F k
  have hFinf_compl : μ Finfᶜ = 0 := by
    apply le_antisymm _ zero_le
    apply le_of_forall_pos_le_add
    intro δ hδ
    rw [zero_add]
    by_cases hδtop : δ = ⊤
    · subst hδtop; exact le_top
    have hδpos : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' hδtop
    obtain ⟨k, hk⟩ := exists_nat_gt (2 / δ.toReal)
    have hsub : Finfᶜ ⊆ (E k)ᶜ := fun x hx hxEk =>
      hx (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion₂.mpr ⟨k, Finset.self_mem_range_succ k, hxEk⟩⟩)
    calc μ Finfᶜ
        ≤ μ (E k)ᶜ := measure_mono hsub
      _ ≤ ENNReal.ofReal (2 / (k + 1 : ℝ)) := (hE_meas k).le
      _ ≤ ENNReal.ofReal δ.toReal := by
          apply ENNReal.ofReal_le_ofReal
          rw [div_le_iff₀ (by positivity)]
          have : 2 < δ.toReal * k := by rwa [div_lt_iff₀ hδpos, mul_comm] at hk
          nlinarith
      _ = δ := ENNReal.ofReal_toReal hδtop
  intro x hxP
  have hpot_Finf : pot μ x = ∫⁻ y in Finf, newtonKernel x y ∂μ := by
    simp only [pot]
    rw [← lintegral_indicator (MeasurableSet.iUnion fun k => (hF_comp k).isClosed.measurableSet)]
    refine lintegral_congr_ae ?_
    have hae_Finf : ∀ᵐ y : Space ∂μ, y ∈ Finf := by
      rw [ae_iff]; have hset : {y : Space | ¬ y ∈ Finf} = Finfᶜ := rfl; rw [hset]; exact hFinf_compl
    filter_upwards [hae_Finf] with y hy
    rw [Set.indicator_of_mem hy]
  have hmono_F : Monotone F := fun k₁ k₂ hk x hx => by
    rcases Set.mem_iUnion₂.mp hx with ⟨i, hi, hxi⟩
    exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi)
      (Nat.succ_le_succ hk)), hxi⟩
  have hind_eq : ∀ y : Space,
      Finf.indicator (fun y => newtonKernel x y) y =
      ⨆ k : ℕ, (F k).indicator (fun y => newtonKernel x y) y := fun y => by
    by_cases hy : y ∈ Finf
    · rw [Set.indicator_of_mem hy]
      rcases Set.mem_iUnion.mp hy with ⟨k₀, hk₀⟩
      apply le_antisymm
      · rw [← Set.indicator_of_mem hk₀ (fun y => newtonKernel x y)]
        exact le_iSup (fun k => (F k).indicator (fun y => newtonKernel x y) y) k₀
      · refine iSup_le fun k => ?_
        by_cases hyk : y ∈ F k
        · rw [Set.indicator_of_mem hyk]
        · rw [Set.indicator_of_notMem hyk]; exact zero_le
    · rw [Set.indicator_of_notMem hy]
      symm
      refine le_antisymm (iSup_le fun k => ?_) zero_le
      have hnot : y ∉ F k := fun h => hy (Set.mem_iUnion.mpr ⟨k, h⟩)
      rw [Set.indicator_of_notMem hnot]
  rw [hpot_Finf, ← lintegral_indicator (MeasurableSet.iUnion fun k => (hF_comp k).isClosed.measurableSet)]
  rw [lintegral_congr hind_eq, lintegral_iSup]
  · refine iSup_le fun k => ?_
    rw [lintegral_indicator (hF_comp k).isClosed.measurableSet]
    exact hFk_dom k x hxP
  · intro k
    exact (measurable_newtonKernel_right x).indicator (hF_comp k).isClosed.measurableSet
  · intro k₁ k₂ hk y
    dsimp only
    by_cases hy1 : y ∈ F k₁
    · rw [Set.indicator_of_mem hy1, Set.indicator_of_mem (hmono_F hk hy1)]
    · rw [Set.indicator_of_notMem hy1]; exact zero_le

end EvansVasilescoAndDomination

end PotentialCore

section Variational

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open OMA.S_mo_335325 (Space)

section CompactProbability

/-- Any compact subset `K ⊆ Space` has a compact space of Borel probability measures
    `ProbabilityMeasure K` by Prokhorov's theorem (`isCompact_closure_of_isTightMeasureSet`). -/
lemma isCompact_univ_probabilityMeasure {K : Set Space} (hK : IsCompact K) :
    IsCompact (Set.univ : Set (ProbabilityMeasure K)) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have htight : IsTightMeasureSet {m : Measure K | ∃ μ ∈ (Set.univ : Set (ProbabilityMeasure K)), (μ : Measure K) = m} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε _
    exact ⟨Set.univ, isCompact_univ, fun _ _ => by simp⟩
  have hcomp := isCompact_closure_of_isTightMeasureSet htight
  rwa [closure_univ] at hcomp

/-- Pushforward of a `ProbabilityMeasure K` along `Subtype.val : K → Space`. -/
noncomputable def pushK {K : Set Space} (μ : ProbabilityMeasure K) : Measure Space :=
  (μ : Measure K).map Subtype.val

lemma isProbabilityMeasure_pushK {K : Set Space} (μ : ProbabilityMeasure K) :
    IsProbabilityMeasure (pushK μ) :=
  Measure.isProbabilityMeasure_map continuous_subtype_val.measurable.aemeasurable

lemma pushK_compl_eq_zero {K : Set Space} (hK : IsCompact K) (μ : ProbabilityMeasure K) :
    pushK μ Kᶜ = 0 := by
  rw [pushK, Measure.map_apply continuous_subtype_val.measurable hK.isClosed.measurableSet.compl]
  have hempty : (Subtype.val : K → Space) ⁻¹' Kᶜ = ∅ := by ext ⟨x, _⟩; simp
  rw [hempty, measure_empty]

/-- If `K` is closed and `f` is continuous on `K`, then `K.indicator f` is Borel measurable. -/
lemma measurable_indicator_of_continuousOn {K : Set Space} (hK : IsClosed K) {f : Space → ℝ}
    (hf : ContinuousOn f K) : Measurable (K.indicator f) := by
  refine measurable_of_isOpen fun U hU => ?_
  have hcont_sub : Continuous (fun x : K => f x.1) := hf.comp_continuous continuous_subtype_val (fun x => x.2)
  have hopen_sub : IsOpen ((fun x : K => f x.1) ⁻¹' U) := hU.preimage hcont_sub
  rw [isOpen_induced_iff] at hopen_sub
  obtain ⟨V, hV_open, hV_eq⟩ := hopen_sub
  by_cases h0 : (0 : ℝ) ∈ U
  · have hpre : (K.indicator f) ⁻¹' U = (K ∩ V) ∪ Kᶜ := by
      ext x
      by_cases hxK : x ∈ K
      · have hiff : f x ∈ U ↔ x ∈ V := by
          have := Set.ext_iff.mp hV_eq ⟨x, hxK⟩
          simpa using this.symm
        simp [Set.mem_preimage, hxK, hiff]
      · simp [Set.mem_preimage, hxK, h0]
    rw [hpre]
    exact (hK.measurableSet.inter hV_open.measurableSet).union hK.measurableSet.compl
  · have hpre : (K.indicator f) ⁻¹' U = K ∩ V := by
      ext x
      by_cases hxK : x ∈ K
      · have hiff : f x ∈ U ↔ x ∈ V := by
          have := Set.ext_iff.mp hV_eq ⟨x, hxK⟩
          simpa using this.symm
        simp [Set.mem_preimage, hxK, hiff]
      · simp [Set.mem_preimage, hxK, h0]
    rw [hpre]
    exact hK.measurableSet.inter hV_open.measurableSet

lemma integral_pushK {K : Set Space} (hK : IsCompact K) (μ : ProbabilityMeasure K)
    {f : Space → ℝ} (hf : ContinuousOn f K) :
    ∫ x, f x ∂(pushK μ) = ∫ x : K, f x.1 ∂(μ : Measure K) := by
  have : IsProbabilityMeasure (pushK μ) := isProbabilityMeasure_pushK μ
  have hmeas : AEStronglyMeasurable f (pushK μ) := by
    have hsm : StronglyMeasurable (K.indicator f) :=
      (measurable_indicator_of_continuousOn hK.isClosed hf).stronglyMeasurable
    refine hsm.aestronglyMeasurable.congr ?_
    have hae : ∀ᵐ x : Space ∂(pushK μ), x ∈ K := by
      rw [ae_iff]
      have hset : {x : Space | ¬ x ∈ K} = Kᶜ := rfl
      rw [hset]; exact pushK_compl_eq_zero hK μ
    filter_upwards [hae] with x hx
    exact Set.indicator_of_mem hx f
  exact integral_map continuous_subtype_val.measurable.aemeasurable hmeas

/-- Any continuous real-valued function on compact `K` lifts to a `BoundedContinuousFunction K ℝ`. -/
noncomputable def toBCFK {K : Set Space} (hK : IsCompact K) (f : K → ℝ) (hf : Continuous f) :
    BoundedContinuousFunction K ℝ := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  exact BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩

lemma continuous_integral_on_K {K : Set Space} (hK : IsCompact K)
    (f : K → ℝ) (hf : Continuous f) :
    Continuous (fun μ : ProbabilityMeasure K => ∫ x : K, f x ∂(μ : Measure K)) := by
  simpa [toBCFK] using ProbabilityMeasure.continuous_integral_boundedContinuousFunction (toBCFK hK f hf)

/-- Continuity of the double integral `μ ↦ ∫ x : K, ∫ y : K, F x y ∂μ ∂μ` for continuous `F : K × K → ℝ`,
    proved directly from uniform continuity on compact `K × K` and finite ball subcovers. -/
lemma continuous_doubleIntegral_on_K {K : Set Space} (hK : IsCompact K)
    (F : K → K → ℝ) (hF : Continuous (fun p : K × K => F p.1 p.2)) :
    Continuous (fun μ : ProbabilityMeasure K => ∫ x : K, (∫ y : K, F x y ∂(μ : Measure K)) ∂(μ : Measure K)) := by
  by_cases hKne : K.Nonempty
  · have : CompactSpace K := isCompact_iff_compactSpace.mp hK
    have : Nonempty K := hKne.to_subtype
    rw [continuous_iff_continuousAt]
    intro μ₀
    rw [Metric.continuousAt_iff']
    intro ε hε
    -- Uniform continuity of `F` on compact `K × K`
    have hunif : UniformContinuous (fun p : K × K => F p.1 p.2) :=
      CompactSpace.uniformContinuous_of_continuous hF
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp hunif (ε / 6) (by linarith)
    -- Finite cover of compact `K` by `δ`-balls centered at points `c ∈ s`
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
      (fun c : K => Metric.ball c δ) (fun _ => Metric.isOpen_ball)
      (fun x _ => Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self hδ_pos⟩)
    -- Continuity of `μ ↦ ∫ x, (∫ y, F x y dμ₀) dμ`
    have hcont_inner0 : Continuous (fun x : K => ∫ y : K, F x y ∂(μ₀ : Measure K)) := by
      have : CompactSpace (K × K) := inferInstance
      obtain ⟨pm, _, hpm⟩ := isCompact_univ.exists_isMaxOn ⟨(⟨hKne.some, hKne.some_mem⟩, ⟨hKne.some, hKne.some_mem⟩), trivial⟩
        hF.norm.continuousOn
      refine continuous_of_dominated (bound := fun _ : K => ‖F pm.1 pm.2‖) ?_ ?_ ?_ ?_
      · intro x; exact (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      · intro x; exact Eventually.of_forall fun y => hpm (Set.mem_univ (x, y))
      · exact integrable_const _
      · exact Eventually.of_forall fun y => hF.comp (continuous_id.prodMk continuous_const)
    have hnhd0' : ∀ᶠ (μ : ProbabilityMeasure K) in 𝓝 μ₀,
        |∫ x : K, (∫ y : K, F x y ∂(μ₀ : Measure K)) ∂(μ : Measure K) -
         ∫ x : K, (∫ y : K, F x y ∂(μ₀ : Measure K)) ∂(μ₀ : Measure K)| < ε / 2 := by
      have hc := Metric.continuousAt_iff'.mp
        ((continuous_integral_on_K hK _ hcont_inner0).continuousAt (x := μ₀)) (ε / 2) (by linarith)
      filter_upwards [hc] with μ hμ
      simpa [Real.dist_eq] using hμ
    have hnhd_s : ∀ᶠ (μ : ProbabilityMeasure K) in 𝓝 μ₀, ∀ c ∈ s,
        |∫ y : K, F c y ∂(μ : Measure K) - ∫ y : K, F c y ∂(μ₀ : Measure K)| < ε / 6 := by
      rw [eventually_all_finset]
      intro c _
      have hFc : Continuous (fun y : K => F c y) := hF.comp (continuous_const.prodMk continuous_id)
      have hc := Metric.continuousAt_iff'.mp
        ((continuous_integral_on_K hK _ hFc).continuousAt (x := μ₀)) (ε / 6) (by linarith)
      filter_upwards [hc] with μ hμ
      simpa [Real.dist_eq] using hμ
    -- Bound on continuous inner integrals
    have hF_bd : ∃ C : ℝ, ∀ x y : K, |F x y| ≤ C := by
      obtain ⟨pm, _, hpm⟩ := isCompact_univ.exists_isMaxOn
        ⟨(⟨hKne.some, hKne.some_mem⟩, ⟨hKne.some, hKne.some_mem⟩), trivial⟩ hF.abs.continuousOn
      exact ⟨|F pm.1 pm.2|, fun x y => hpm (Set.mem_univ (x, y))⟩
    obtain ⟨C, hC⟩ := hF_bd
    have hint_F : ∀ (μ : ProbabilityMeasure K) (x : K), Integrable (fun y : K => F x y) (μ : Measure K) :=
      fun μ x => Integrable.mono' (integrable_const C)
        (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hC x y)
    have hcont_inner : ∀ (μ : ProbabilityMeasure K), Continuous (fun x : K => ∫ y : K, F x y ∂(μ : Measure K)) := fun μ => by
      refine continuous_of_dominated (bound := fun _ : K => C) ?_ ?_ ?_ ?_
      · intro x; exact (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      · intro x; exact Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hC x y
      · exact integrable_const _
      · exact Eventually.of_forall fun y => hF.comp (continuous_id.prodMk continuous_const)
    have hint_outer : ∀ (μ ν : ProbabilityMeasure K),
        Integrable (fun x : K => ∫ y : K, F x y ∂(ν : Measure K)) (μ : Measure K) := fun μ ν => by
      refine Integrable.mono' (integrable_const (max C 0)) (hcont_inner ν).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs]
      calc |∫ y : K, F x y ∂(ν : Measure K)|
          ≤ ∫ y : K, |F x y| ∂(ν : Measure K) := abs_integral_le_integral_abs
        _ ≤ ∫ _ : K, max C 0 ∂(ν : Measure K) :=
            integral_mono (hint_F ν x).abs (integrable_const _) (fun y => le_trans (hC x y) (le_max_left _ _))
        _ = max C 0 := by simp [Measure.real]
    filter_upwards [hnhd0', hnhd_s] with μ h0 hs_bd
    rw [Real.dist_eq]
    -- Pointwise bound on `|∫ y, F x y dμ - ∫ y, F x y dμ₀| < ε / 2` for every `x : K`
    have hpt : ∀ x : K, |∫ y : K, F x y ∂(μ : Measure K) - ∫ y : K, F x y ∂(μ₀ : Measure K)| ≤ ε / 2 := by
      intro x
      obtain ⟨c, hc_s, hxc⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
      have hdist_xc : dist x c < δ := Metric.mem_ball.mp hxc
      have hF_close : ∀ y : K, |F x y - F c y| < ε / 6 := fun y => by
        have hp : dist (x, y) (c, y) < δ := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hdist_xc
        simpa [Real.dist_eq] using hδ hp
      have h1 : |∫ y : K, F x y ∂(μ : Measure K) - ∫ y : K, F c y ∂(μ : Measure K)| ≤ ε / 6 := by
        rw [← integral_sub (hint_F μ x) (hint_F μ c)]
        calc |∫ y : K, (F x y - F c y) ∂(μ : Measure K)|
            ≤ ∫ y : K, |F x y - F c y| ∂(μ : Measure K) := abs_integral_le_integral_abs
          _ ≤ ∫ _ : K, (ε / 6) ∂(μ : Measure K) :=
              integral_mono ((hint_F μ x).sub (hint_F μ c)).abs (integrable_const _) (fun y => (hF_close y).le)
          _ = ε / 6 := by simp [Measure.real]
      have h2 : |∫ y : K, F x y ∂(μ₀ : Measure K) - ∫ y : K, F c y ∂(μ₀ : Measure K)| ≤ ε / 6 := by
        rw [← integral_sub (hint_F μ₀ x) (hint_F μ₀ c)]
        calc |∫ y : K, (F x y - F c y) ∂(μ₀ : Measure K)|
            ≤ ∫ y : K, |F x y - F c y| ∂(μ₀ : Measure K) := abs_integral_le_integral_abs
          _ ≤ ∫ _ : K, (ε / 6) ∂(μ₀ : Measure K) :=
              integral_mono ((hint_F μ₀ x).sub (hint_F μ₀ c)).abs (integrable_const _) (fun y => (hF_close y).le)
          _ = ε / 6 := by simp [Measure.real]
      have h3 : |∫ y : K, F c y ∂(μ : Measure K) - ∫ y : K, F c y ∂(μ₀ : Measure K)| < ε / 6 :=
        hs_bd c hc_s
      have htri : |∫ y : K, F x y ∂(μ : Measure K) - ∫ y : K, F x y ∂(μ₀ : Measure K)| ≤
          |∫ y : K, F x y ∂(μ : Measure K) - ∫ y : K, F c y ∂(μ : Measure K)| +
          |∫ y : K, F c y ∂(μ : Measure K) - ∫ y : K, F c y ∂(μ₀ : Measure K)| +
          |∫ y : K, F c y ∂(μ₀ : Measure K) - ∫ y : K, F x y ∂(μ₀ : Measure K)| := by
        linarith [abs_sub_le (∫ y : K, F x y ∂(μ : Measure K)) (∫ y : K, F c y ∂(μ : Measure K))
            (∫ y : K, F x y ∂(μ₀ : Measure K)),
          abs_sub_le (∫ y : K, F c y ∂(μ : Measure K)) (∫ y : K, F c y ∂(μ₀ : Measure K))
            (∫ y : K, F x y ∂(μ₀ : Measure K))]
      rw [abs_sub_comm (∫ y : K, F c y ∂(μ₀ : Measure K))] at htri
      linarith
    -- Split double integral difference into Term 1 + Term 2
    have hterm1 : |∫ x : K, (∫ y : K, F x y ∂(μ : Measure K)) ∂(μ : Measure K) -
        ∫ x : K, (∫ y : K, F x y ∂(μ₀ : Measure K)) ∂(μ : Measure K)| ≤ ε / 2 := by
      rw [← integral_sub (hint_outer μ μ) (hint_outer μ μ₀)]
      calc |∫ x : K, ((∫ y : K, F x y ∂(μ : Measure K)) - (∫ y : K, F x y ∂(μ₀ : Measure K))) ∂(μ : Measure K)|
          ≤ ∫ x : K, |(∫ y : K, F x y ∂(μ : Measure K)) - (∫ y : K, F x y ∂(μ₀ : Measure K))| ∂(μ : Measure K) :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _ : K, (ε / 2) ∂(μ : Measure K) :=
            integral_mono ((hint_outer μ μ).sub (hint_outer μ μ₀)).abs (integrable_const _) hpt
        _ = ε / 2 := by simp [Measure.real]
    have htri := abs_sub_le
      (∫ x : K, (∫ y : K, F x y ∂(μ : Measure K)) ∂(μ : Measure K))
      (∫ x : K, (∫ y : K, F x y ∂(μ₀ : Measure K)) ∂(μ : Measure K))
      (∫ x : K, (∫ y : K, F x y ∂(μ₀ : Measure K)) ∂(μ₀ : Measure K))
    linarith
  · -- Empty `K` has empty `ProbabilityMeasure K`
    have : IsEmpty K := ⟨fun x => hKne ⟨x.1, x.2⟩⟩
    have : IsEmpty (ProbabilityMeasure K) := ⟨fun μ => by
      have h1 : (μ : Measure K) Set.univ = 1 := measure_univ
      have h2 : (Set.univ : Set K) = ∅ := Set.eq_empty_of_isEmpty _
      rw [h2, measure_empty] at h1
      exact zero_ne_one h1⟩
    exact continuous_of_discreteTopology

lemma energyTrunc_pushK_eq {K : Set Space} (hK : IsCompact K) (M : ℕ) (μ : ProbabilityMeasure K) :
    energyTrunc M (pushK μ) =
      ∫ x : K, (∫ y : K, truncKernel M x.1 y.1 ∂(μ : Measure K)) ∂(μ : Measure K) := by
  have : IsProbabilityMeasure (pushK μ) := isProbabilityMeasure_pushK μ
  rw [energyTrunc, integral_pushK hK μ (continuous_potTrunc M (pushK μ)).continuousOn]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  exact integral_pushK hK μ (continuous_truncKernel_right M x.1).continuousOn

lemma continuous_energyTrunc_pushK {K : Set Space} (hK : IsCompact K) (M : ℕ) :
    Continuous (fun μ : ProbabilityMeasure K => energyTrunc M (pushK μ)) := by
  have heq : (fun μ : ProbabilityMeasure K => energyTrunc M (pushK μ)) =
      fun (μ : ProbabilityMeasure K) => ∫ x : K, (∫ y : K, truncKernel M x.1 y.1 ∂(μ : Measure K)) ∂(μ : Measure K) :=
    funext fun μ => energyTrunc_pushK_eq hK M μ
  rw [heq]
  have hcontF : Continuous (fun p : K × K => truncKernel M p.1.1 p.2.1) := by
    unfold truncKernel
    have hdiff : Continuous (fun p : K × K => p.1.1 - p.2.1) :=
      (continuous_subtype_val.comp continuous_fst).sub (continuous_subtype_val.comp continuous_snd)
    exact (hdiff.norm.max continuous_const).inv₀ fun p =>
      (lt_of_lt_of_le (by positivity : (0 : ℝ) < (M + 1 : ℝ)⁻¹) (le_max_right _ _)).ne'
  exact continuous_doubleIntegral_on_K hK (fun x y => truncKernel M x.1 y.1) hcontF

end CompactProbability

section GaussVariational

/-- Pull back a finite positive measure `σ` supported on `K` (`σ Kᶜ = 0`, `0 < σ Set.univ`) to a
    `ProbabilityMeasure K` whose pushforward scales back to `σ`. -/
lemma exists_probabilityMeasure_pushK_eq {K : Set Space} (hK : IsCompact K)
    {σ : Measure Space} [IsFiniteMeasure σ] (hσK : σ Kᶜ = 0) (hσ_pos : 0 < σ Set.univ) :
    ∃ μ : ProbabilityMeasure K, σ = (σ Set.univ) • pushK μ := by
  let σ₁ : Measure Space := (σ Set.univ)⁻¹ • σ
  have hσ₁_univ : σ₁ Set.univ = 1 := by
    simp [σ₁, ENNReal.inv_mul_cancel hσ_pos.ne' (measure_ne_top σ _)]
  have hσ₁_compl : σ₁ Kᶜ = 0 := by simp [σ₁, hσK]
  let ν : Measure K := Measure.comap Subtype.val σ₁
  have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun s hs => hK_meas.subtype_image hs) _ MeasurableSet.univ]
    simp only [Set.image_univ, Subtype.range_coe_subtype, Set.ofPred_mem_eq]
    have hadd : σ₁ K + σ₁ Kᶜ = σ₁ Set.univ := measure_add_measure_compl hK_meas
    rw [hσ₁_compl, add_zero, hσ₁_univ] at hadd
    exact hadd
  let μ : ProbabilityMeasure K := ⟨ν, hν_prob⟩
  refine ⟨μ, ?_⟩
  have hpush : pushK μ = σ₁ := by
    ext s hs
    rw [pushK, Measure.map_apply continuous_subtype_val.measurable hs]
    change ν (Subtype.val ⁻¹' s) = σ₁ s
    rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun t ht => hK_meas.subtype_image ht) _ (continuous_subtype_val.measurable hs)]
    have himg : Subtype.val '' ((Subtype.val : K → Space) ⁻¹' s) = s ∩ K := by
      ext x; simp [and_comm]
    rw [himg]
    have hsplit : σ₁ (s ∩ K) + σ₁ (s ∩ Kᶜ) = σ₁ s := measure_inter_add_sdiff s hK_meas
    have hnull : σ₁ (s ∩ Kᶜ) = 0 := measure_mono_null Set.inter_subset_right hσ₁_compl
    rw [hnull, add_zero] at hsplit
    exact hsplit
  rw [hpush]
  ext s _
  simp only [σ₁, Measure.smul_apply, smul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel hσ_pos.ne' (measure_ne_top σ _), one_mul]

/-- Bilinear expansion of `energy (μ + ν)` when `μ, ν` are finite measures. -/
lemma energy_add (μ ν : Measure Space) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    energy (μ + ν) = energy μ + 2 * mutualEnergy μ ν + energy ν := by
  simp only [energy, mutualEnergy]
  have h1 : ∀ x, pot (μ + ν) x = pot μ x + pot ν x := fun x => pot_add μ ν x
  simp_rw [h1]
  rw [lintegral_add_measure, lintegral_add_left (measurable_pot μ), lintegral_add_left (measurable_pot μ)]
  have hsym : ∫⁻ x, pot ν x ∂μ = ∫⁻ x, pot μ x ∂ν := mutualEnergy_comm ν μ
  rw [hsym, two_mul]
  ring

/-- **Unified Gauss Variational Theorem:**
    Let `K ⊆ Space` be compact with nonempty interior, `P` a closed pole set disjoint from `K`,
    and `h : Space → ℝ` continuous and harmonic on `Pᶜ`, nonnegative on `Pᶜ`, strictly positive on `K`,
    and tending to `+∞` at every `p ∈ P`. Then there exists a finite measure `μ₀` supported on `K`
    with `0 < μ₀ Set.univ`, `energy μ₀ < ⊤`, `pot μ₀ ≤ ofReal ∘ h` on `Pᶜ`, and
    `pot μ₀ = ofReal ∘ h` everywhere on `interior K`. -/
theorem gauss_variational_solution {K P : Set Space} (hK : IsCompact K) (hK_int : (interior K).Nonempty)
    (hP_closed : IsClosed P) (hKP : Disjoint K P)
    {h : Space → ℝ} (hh_cont : ContinuousOn h Pᶜ) (hh_nn : ∀ x ∈ Pᶜ, 0 ≤ h x)
    (hh_pos : ∀ x ∈ K, 0 < h x)
    (hh_harm : ∀ a ∈ Pᶜ, ∀ R > 0, Metric.closedBall a R ⊆ Pᶜ →
      IntegrableOn h (Metric.ball a R) volume ∧
      (volume (Metric.ball a R)).toReal⁻¹ * ∫ x in Metric.ball a R, h x = h a)
    (hh_pole : ∀ p ∈ P, Tendsto h (𝓝[Pᶜ] p) atTop) :
    ∃ μ₀ : Measure Space,
      IsFiniteMeasure μ₀ ∧ μ₀ Kᶜ = 0 ∧ 0 < μ₀ Set.univ ∧ energy μ₀ < ⊤ ∧
      (∀ x ∈ Pᶜ, pot μ₀ x ≤ ENNReal.ofReal (h x)) ∧
      (∀ x ∈ interior K, pot μ₀ x = ENNReal.ofReal (h x)) := by
  have hK_ne : K.Nonempty := hK_int.mono interior_subset
  have hK_subP : K ⊆ Pᶜ := Set.disjoint_left.mp hKP
  have hh_contK : ContinuousOn h K := hh_cont.mono hK_subP
  -- Extremes of `h` on compact nonempty `K`
  obtain ⟨xmax, hxmax_K, hxmax⟩ := hK.exists_isMaxOn hK_ne hh_contK
  obtain ⟨xmin, hxmin_K, hxmin⟩ := hK.exists_isMinOn hK_ne hh_contK
  let hmax : ℝ := h xmax
  let hmin : ℝ := h xmin
  have hhmin_pos : 0 < hmin := hh_pos xmin hxmin_K
  have hhmax_pos : 0 < hmax := lt_of_lt_of_le hhmin_pos (hxmax hxmin_K)
  -- Diameter bound `D ≥ 1` with `∀ x y ∈ K, ‖x - y‖ ≤ D`
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : Space)
  let D : ℝ := max (2 * max R₀ 0) 1
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hdiam : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D := by
    intro x hx y hy
    have hx' : ‖x‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hx
    have hy' : ‖y‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hy
    have htri : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
    have h1 : 2 * max R₀ 0 ≤ D := le_max_left _ _
    linarith [le_max_left R₀ 0]
  -- Upper mass cap `M₀ = 2 * D * hmax + 1`
  let M₀ : ℝ := 2 * D * hmax + 1
  have hM₀_pos : 0 < M₀ := by positivity
  -- Shifted nonnegative Gauss functional `Φ : ℝ × ProbabilityMeasure K → ℝ≥0∞`
  let C₀ : ℝ := 2 * M₀ * hmax
  have hC₀_pos : 0 < C₀ := by positivity
  let hK_fun : K → ℝ := fun x => h x.1
  have hhK_cont : Continuous hK_fun := hh_contK.comp_continuous continuous_subtype_val (fun x => x.2)
  have hIh_le : ∀ μ : ProbabilityMeasure K, ∫ x : K, hK_fun x ∂(μ : Measure K) ≤ hmax := by
    intro μ
    have hint : Integrable hK_fun (μ : Measure K) := by
      have : CompactSpace K := isCompact_iff_compactSpace.mp hK
      exact hhK_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc ∫ x : K, hK_fun x ∂(μ : Measure K)
        ≤ ∫ _ : K, hmax ∂(μ : Measure K) :=
          integral_mono hint (integrable_const _) (fun x => hxmax x.2)
      _ = hmax := by simp [Measure.real]
  have hIh_ge : ∀ μ : ProbabilityMeasure K, hmin ≤ ∫ x : K, hK_fun x ∂(μ : Measure K) := by
    intro μ
    have hint : Integrable hK_fun (μ : Measure K) := by
      have : CompactSpace K := isCompact_iff_compactSpace.mp hK
      exact hhK_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc hmin
        = ∫ _ : K, hmin ∂(μ : Measure K) := by simp [Measure.real]
      _ ≤ ∫ x : K, hK_fun x ∂(μ : Measure K) :=
          integral_mono (integrable_const _) hint (fun x => hxmin x.2)
  let Φ : ℝ × ProbabilityMeasure K → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (p.1 ^ 2) * energy (pushK p.2) +
    ENNReal.ofReal (C₀ - 2 * p.1 * ∫ x : K, hK_fun x ∂(p.2 : Measure K))
  let ΦM : ℕ → ℝ × ProbabilityMeasure K → ℝ := fun M p =>
    p.1 ^ 2 * energyTrunc M (pushK p.2) + (C₀ - 2 * p.1 * ∫ x : K, hK_fun x ∂(p.2 : Measure K))
  -- Continuity of `ΦM M` and `Φ = ⨆ M, ofReal ∘ ΦM M` on `S = Icc 0 M₀ ×ˢ univ`
  let S : Set (ℝ × ProbabilityMeasure K) := Set.Icc 0 M₀ ×ˢ Set.univ
  have hΦ_eq : ∀ p ∈ S, Φ p = ⨆ M : ℕ, ENNReal.ofReal (ΦM M p) := by
    intro ⟨t, μ⟩ ⟨⟨ht0, htM⟩, _⟩
    have : IsProbabilityMeasure (pushK μ) := isProbabilityMeasure_pushK μ
    have hshift_nn : 0 ≤ C₀ - 2 * t * ∫ x : K, hK_fun x ∂(μ : Measure K) := by
      have hle := hIh_le μ
      have hge := hIh_ge μ
      nlinarith
    have hE_eq := energy_eq_iSup_energyTrunc (pushK μ)
    by_cases ht_zero : t = 0
    · subst ht_zero
      simp only [Φ, ΦM, sq, mul_zero, zero_mul, ENNReal.ofReal_zero, sub_zero, zero_add]
      exact (ciSup_const).symm
    · have ht2_pos : 0 < t ^ 2 := sq_pos_of_ne_zero ht_zero
      simp only [Φ, ΦM]
      rw [hE_eq, ENNReal.mul_iSup, ENNReal.iSup_add]
      refine iSup_congr fun M => ?_
      have hEM_nn : 0 ≤ energyTrunc M (pushK μ) := integral_nonneg fun x => potTrunc_nonneg M _ x
      rw [← ENNReal.ofReal_mul ht2_pos.le, ← ENNReal.ofReal_add (mul_nonneg ht2_pos.le hEM_nn) hshift_nn]
  have hΦM_cont : ∀ M : ℕ, Continuous (ΦM M) := fun M => by
    have h1 : Continuous (fun p : ℝ × ProbabilityMeasure K => p.1 ^ 2 * energyTrunc M (pushK p.2)) :=
      (continuous_fst.pow 2).mul ((continuous_energyTrunc_pushK hK M).comp continuous_snd)
    have h2 : Continuous (fun p : ℝ × ProbabilityMeasure K =>
        C₀ - 2 * p.1 * ∫ x : K, hK_fun x ∂(p.2 : Measure K)) :=
      continuous_const.sub ((continuous_const.mul continuous_fst).mul
        ((continuous_integral_on_K hK hK_fun hhK_cont).comp continuous_snd))
    exact h1.add h2
  have hΦ_lsc : LowerSemicontinuousOn Φ S := by
    have h1 : LowerSemicontinuous (fun p => ⨆ M : ℕ, ENNReal.ofReal (ΦM M p)) :=
      lowerSemicontinuous_iSup fun M => (ENNReal.continuous_ofReal.comp (hΦM_cont M)).lowerSemicontinuous
    intro p hp y hy
    rw [hΦ_eq p hp] at hy
    have hev := (h1 p y hy).filter_mono (nhdsWithin_le_nhds (s := S))
    filter_upwards [hev, self_mem_nhdsWithin] with q hq hqS
    rwa [hΦ_eq q hqS]
  have hS_comp : IsCompact S := isCompact_Icc.prod (isCompact_univ_probabilityMeasure hK)
  -- Nonemptiness of `S`: construct normalized Lebesgue test measure `lam0` on `ball x₀ r₀ ⊆ K`
  obtain ⟨x₀, hx₀_int⟩ := hK_int
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀_int
  let B₀ : Set Space := Metric.ball x₀ r₀
  have hB₀_sub : B₀ ⊆ K := hr₀_sub.trans interior_subset
  have hvol₀_pos : 0 < volume B₀ := Metric.measure_ball_pos volume x₀ hr₀_pos
  have hvol₀_ne : volume B₀ ≠ ⊤ := (measure_ball_lt_top (x := x₀) (r := r₀)).ne
  let lam0 : Measure Space := (volume B₀)⁻¹ • volume.restrict B₀
  have hlam0_univ : lam0 Set.univ = 1 := by
    simp [lam0, ENNReal.inv_mul_cancel hvol₀_pos.ne' hvol₀_ne]
  have : IsProbabilityMeasure lam0 := ⟨hlam0_univ⟩
  have hlam0_compl : lam0 Kᶜ = 0 := by
    have hsub : Kᶜ ⊆ B₀ᶜ := Set.compl_subset_compl.mpr hB₀_sub
    have h0 : lam0 B₀ᶜ = 0 := by
      rw [Measure.smul_apply, Measure.restrict_apply Metric.isOpen_ball.measurableSet.compl,
        Set.compl_inter_self, measure_empty, smul_zero]
    exact measure_mono_null hsub h0
  obtain ⟨μ_test, hμ_test_eq⟩ := exists_probabilityMeasure_pushK_eq hK hlam0_compl (by rw [hlam0_univ]; exact zero_lt_one)
  rw [hlam0_univ, one_smul] at hμ_test_eq
  -- Bound `energy lam0 ≤ ENNReal.ofReal (3 / (2 * r₀))`
  have hE_test : energy (pushK μ_test) ≤ ENNReal.ofReal (3 / (2 * r₀)) := by
    rw [← hμ_test_eq]
    simp only [energy, mutualEnergy]
    calc ∫⁻ y, pot lam0 y ∂lam0
        ≤ ∫⁻ _ : Space, ENNReal.ofReal (3 / (2 * r₀)) ∂lam0 := by
          refine lintegral_mono fun y => ?_
          simp only [pot, lam0, lintegral_smul_measure, smul_eq_mul]
          have hsym : ∫⁻ x in B₀, newtonKernel y x = ∫⁻ x in B₀, newtonKernel x y :=
            lintegral_congr fun x => newtonKernel_symm y x
          rw [hsym]
          exact ballAvg_newtonKernel_le_const x₀ y hr₀_pos
      _ = ENNReal.ofReal (3 / (2 * r₀)) := by simp [hlam0_univ]
  -- Minimize `Φ` over compact nonempty `S`
  have hS_ne : S.Nonempty := ⟨(0, μ_test), ⟨⟨le_rfl, hM₀_pos.le⟩, trivial⟩⟩
  obtain ⟨⟨t₀, μ₁⟩, ⟨⟨ht₀_nn, ht₀_le⟩, _⟩, hΦ_min⟩ := hΦ_lsc.exists_isMinOn hS_ne hS_comp
  have : IsProbabilityMeasure (pushK μ₁) := isProbabilityMeasure_pushK μ₁
  -- Strictly beat `ENNReal.ofReal C₀` using `t_test = min M₀ (r₀ * hmin / 3)` and `μ_test`
  let t_test : ℝ := min M₀ (r₀ * hmin / 3)
  have ht_test_pos : 0 < t_test := lt_min hM₀_pos (by positivity)
  have ht_test_le : t_test ≤ M₀ := min_le_left _ _
  have hΦ_lt_C₀ : Φ (t₀, μ₁) < ENNReal.ofReal C₀ := by
    have hle1 : Φ (t₀, μ₁) ≤ Φ (t_test, μ_test) := hΦ_min ⟨⟨ht_test_pos.le, ht_test_le⟩, trivial⟩
    have hIh_test : hmin ≤ ∫ x : K, hK_fun x ∂(μ_test : Measure K) := hIh_ge μ_test
    have hΦ_test_le : Φ (t_test, μ_test) ≤
        ENNReal.ofReal (t_test ^ 2 * (3 / (2 * r₀)) + (C₀ - 2 * t_test * hmin)) := by
      simp only [Φ]
      have h1 : ENNReal.ofReal (t_test ^ 2) * energy (pushK μ_test) ≤
          ENNReal.ofReal (t_test ^ 2) * ENNReal.ofReal (3 / (2 * r₀)) :=
        mul_le_mul' le_rfl hE_test
      have h2 : ENNReal.ofReal (C₀ - 2 * t_test * ∫ x : K, hK_fun x ∂(μ_test : Measure K)) ≤
          ENNReal.ofReal (C₀ - 2 * t_test * hmin) :=
        ENNReal.ofReal_le_ofReal (by nlinarith)
      have hC_nn : 0 ≤ C₀ - 2 * t_test * hmin := by
        have hCdef : C₀ = 2 * M₀ * hmax := rfl
        have hle_hm : hmin ≤ hmax := hxmax hxmin_K
        nlinarith
      calc ENNReal.ofReal (t_test ^ 2) * energy (pushK μ_test) +
            ENNReal.ofReal (C₀ - 2 * t_test * ∫ x : K, hK_fun x ∂(μ_test : Measure K))
          ≤ ENNReal.ofReal (t_test ^ 2) * ENNReal.ofReal (3 / (2 * r₀)) +
            ENNReal.ofReal (C₀ - 2 * t_test * hmin) := add_le_add h1 h2
        _ = ENNReal.ofReal (t_test ^ 2 * (3 / (2 * r₀)) + (C₀ - 2 * t_test * hmin)) := by
            rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_add (by positivity) hC_nn]
    have hstrict : t_test ^ 2 * (3 / (2 * r₀)) + (C₀ - 2 * t_test * hmin) < C₀ := by
      have htle2 : t_test ≤ r₀ * hmin / 3 := min_le_right _ _
      have hprod : t_test * (3 / (2 * r₀)) ≤ hmin / 2 := by
        have : t_test * (3 / (2 * r₀)) ≤ (r₀ * hmin / 3) * (3 / (2 * r₀)) :=
          mul_le_mul_of_nonneg_right htle2 (by positivity)
        have hsimp : (r₀ * hmin / 3) * (3 / (2 * r₀)) = hmin / 2 := by field_simp [hr₀_pos.ne']
        linarith
      nlinarith
    exact lt_of_le_of_lt (le_trans hle1 hΦ_test_le) ((ENNReal.ofReal_lt_ofReal_iff hC₀_pos).mpr hstrict)
  -- Deduce `0 < t₀`
  have ht₀_pos : 0 < t₀ := by
    by_contra hle; push Not at hle
    have ht0 : t₀ = 0 := le_antisymm hle ht₀_nn
    rw [ht0] at hΦ_lt_C₀
    simp only [Φ, sq, mul_zero, zero_mul, ENNReal.ofReal_zero, sub_zero, zero_add] at hΦ_lt_C₀
    exact lt_irrefl _ hΦ_lt_C₀
  -- Deduce `energy (pushK μ₁) < ⊤`
  have hE1_lt_top : energy (pushK μ₁) < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    have hlt_top : Φ (t₀, μ₁) < ⊤ := lt_of_lt_of_le hΦ_lt_C₀ le_top
    have hpos_ofReal : ENNReal.ofReal (t₀ ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (sq_pos_of_pos ht₀_pos)).ne'
    simp only [Φ, htop, ENNReal.mul_top hpos_ofReal, top_add] at hlt_top
    exact lt_irrefl ⊤ hlt_top
  -- Deduce `t₀ < M₀` using the lower bound `energy (pushK μ₁) ≥ ofReal D⁻¹`
  have hE1_ge : ENNReal.ofReal D⁻¹ ≤ energy (pushK μ₁) := by
    have haeK : ∀ᵐ x : Space ∂(pushK μ₁), x ∈ K := by
      rw [ae_iff]; have hset : {x : Space | ¬ x ∈ K} = Kᶜ := rfl; rw [hset]; exact pushK_compl_eq_zero hK μ₁
    have hpot_ge : ∀ x ∈ K, ENNReal.ofReal D⁻¹ ≤ pot (pushK μ₁) x := by
      intro x hx
      calc ENNReal.ofReal D⁻¹
          = ∫⁻ _ : Space, ENNReal.ofReal D⁻¹ ∂(pushK μ₁) := by simp
        _ ≤ ∫⁻ y, newtonKernel x y ∂(pushK μ₁) := by
            refine lintegral_mono_ae ?_
            filter_upwards [haeK] with y hy
            by_cases hxy : x = y
            · subst hxy; rw [newtonKernel_self]; exact le_top
            · rw [newtonKernel_eq_ofReal_inv hxy]
              exact ENNReal.ofReal_le_ofReal (inv_anti₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) (hdiam x hx y hy))
    calc ENNReal.ofReal D⁻¹
        = ∫⁻ _ : Space, ENNReal.ofReal D⁻¹ ∂(pushK μ₁) := by simp
      _ ≤ ∫⁻ x, pot (pushK μ₁) x ∂(pushK μ₁) := by
          refine lintegral_mono_ae ?_
          filter_upwards [haeK] with x hx
          exact hpot_ge x hx
  have ht₀_lt : t₀ < M₀ := by
    by_contra hge; push Not at hge
    have htM : t₀ = M₀ := le_antisymm ht₀_le hge
    have hΦ_ge : ENNReal.ofReal C₀ ≤ Φ (t₀, μ₁) := by
      simp only [Φ, htM]
      have h1 : ENNReal.ofReal (M₀ ^ 2) * ENNReal.ofReal D⁻¹ ≤
          ENNReal.ofReal (M₀ ^ 2) * energy (pushK μ₁) := mul_le_mul' le_rfl hE1_ge
      have h2 : ENNReal.ofReal (C₀ - 2 * M₀ * hmax) ≤
          ENNReal.ofReal (C₀ - 2 * M₀ * ∫ x : K, hK_fun x ∂(μ₁ : Measure K)) :=
        ENNReal.ofReal_le_ofReal (by nlinarith [hIh_le μ₁])
      have hC0_zero : C₀ - 2 * M₀ * hmax = 0 := by simp [C₀]
      rw [hC0_zero, ENNReal.ofReal_zero] at h2
      have hM_big : C₀ ≤ M₀ ^ 2 * D⁻¹ := by
        have hinv : M₀ * D⁻¹ = 2 * hmax + D⁻¹ := by
          simp only [M₀]; field_simp [hD_pos.ne']
        have : M₀ ^ 2 * D⁻¹ = M₀ * (M₀ * D⁻¹) := by ring
        rw [this, hinv]
        have : 0 < M₀ * D⁻¹ := by positivity
        simp only [C₀]; nlinarith
      calc ENNReal.ofReal C₀
          ≤ ENNReal.ofReal (M₀ ^ 2 * D⁻¹) := ENNReal.ofReal_le_ofReal hM_big
        _ = ENNReal.ofReal (M₀ ^ 2) * ENNReal.ofReal D⁻¹ + 0 := by
            rw [add_zero, ENNReal.ofReal_mul (sq_nonneg _)]
        _ ≤ ENNReal.ofReal (M₀ ^ 2) * energy (pushK μ₁) +
            ENNReal.ofReal (C₀ - 2 * M₀ * ∫ x : K, hK_fun x ∂(μ₁ : Measure K)) := add_le_add h1 h2
    exact not_lt_of_ge hΦ_ge hΦ_lt_C₀
  -- Define the optimal measure `μ₀ = ENNReal.ofReal t₀ • pushK μ₁`
  let μ₀ : Measure Space := ENNReal.ofReal t₀ • pushK μ₁
  have hμ₀_univ : μ₀ Set.univ = ENNReal.ofReal t₀ := by simp [μ₀]
  have hμ₀_fin : IsFiniteMeasure μ₀ := ⟨by rw [hμ₀_univ]; exact ENNReal.ofReal_lt_top⟩
  have hμ₀_compl : μ₀ Kᶜ = 0 := by simp [μ₀, pushK_compl_eq_zero hK μ₁]
  have hμ₀_pos : 0 < μ₀ Set.univ := by rw [hμ₀_univ]; exact ENNReal.ofReal_pos.mpr ht₀_pos
  have hE₀_eq : energy μ₀ = ENNReal.ofReal (t₀ ^ 2) * energy (pushK μ₁) := by
    simp only [μ₀, energy, mutualEnergy]
    have hpot_s : ∀ x, pot (ENNReal.ofReal t₀ • pushK μ₁) x = ENNReal.ofReal t₀ * pot (pushK μ₁) x :=
      fun x => pot_smul _ _ x
    simp_rw [hpot_s]
    rw [lintegral_smul_measure, lintegral_const_mul _ (measurable_pot _), smul_eq_mul, ← mul_assoc,
      ← ENNReal.ofReal_mul ht₀_pos.le, sq]
  have hE₀_lt_top : energy μ₀ < ⊤ := by
    rw [hE₀_eq]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE1_lt_top
  -- Real Gauss objective `G(σ) = (energy σ).toReal - 2 * ∫ h dσ` minimized by `μ₀` among all finite-energy
  -- measures `σ` supported on `K` with `0 < (σ Set.univ).toReal ≤ M₀`
  have hG_min : ∀ (σ : Measure Space), IsFiniteMeasure σ → σ Kᶜ = 0 →
      0 < σ Set.univ → (σ Set.univ).toReal ≤ M₀ → energy σ < ⊤ →
      (energy μ₀).toReal - 2 * (∫ x, h x ∂μ₀) ≤ (energy σ).toReal - 2 * (∫ x, h x ∂σ) := by
    intro σ hσ_fin hσK hσ_pos hσ_le hEσ_lt
    obtain ⟨ν, hσ_eq⟩ := exists_probabilityMeasure_pushK_eq hK hσK hσ_pos
    let s : ℝ := (σ Set.univ).toReal
    have hs_pos : 0 < s := ENNReal.toReal_pos hσ_pos.ne' (measure_ne_top σ _)
    have hs_mem : (s, ν) ∈ S := ⟨⟨hs_pos.le, hσ_le⟩, trivial⟩
    have hΦ_le : Φ (t₀, μ₁) ≤ Φ (s, ν) := hΦ_min hs_mem
    have hσ_eq' : σ = ENNReal.ofReal s • pushK ν := by
      rwa [show ENNReal.ofReal s = σ Set.univ from ENNReal.ofReal_toReal (measure_ne_top σ _)]
    have : IsProbabilityMeasure (pushK ν) := isProbabilityMeasure_pushK ν
    have hEσ_eq : energy σ = ENNReal.ofReal (s ^ 2) * energy (pushK ν) := by
      conv_lhs => rw [hσ_eq']
      simp only [energy, mutualEnergy]
      have hpot_s : ∀ x, pot (ENNReal.ofReal s • pushK ν) x = ENNReal.ofReal s * pot (pushK ν) x :=
        fun x => pot_smul _ _ x
      simp_rw [hpot_s]
      rw [lintegral_smul_measure, lintegral_const_mul _ (measurable_pot _), smul_eq_mul, ← mul_assoc,
        ← ENNReal.ofReal_mul hs_pos.le, sq]
    have hIh_μ₀ : ∫ x, h x ∂μ₀ = t₀ * ∫ x : K, hK_fun x ∂(μ₁ : Measure K) := by
      simp only [μ₀, integral_smul_measure, ENNReal.toReal_ofReal ht₀_pos.le, smul_eq_mul]
      rw [integral_pushK hK μ₁ hh_contK]
    have hIh_σ : ∫ x, h x ∂σ = s * ∫ x : K, hK_fun x ∂(ν : Measure K) := by
      conv_lhs => rw [hσ_eq']
      simp only [integral_smul_measure, ENNReal.toReal_ofReal hs_pos.le, smul_eq_mul]
      rw [integral_pushK hK ν hh_contK]
    have hΦ_μ₀_eq : Φ (t₀, μ₁) = ENNReal.ofReal ((energy μ₀).toReal - 2 * (∫ x, h x ∂μ₀) + C₀) := by
      change ENNReal.ofReal (t₀ ^ 2) * energy (pushK μ₁) +
          ENNReal.ofReal (C₀ - 2 * t₀ * ∫ x : K, hK_fun x ∂(μ₁ : Measure K)) = _
      conv_lhs => rw [← hE₀_eq, ← ENNReal.ofReal_toReal hE₀_lt_top.ne]
      rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg (by nlinarith [hIh_le μ₁, hIh_ge μ₁])]
      congr 1; rw [hIh_μ₀]; ring
    have hΦ_σ_eq : Φ (s, ν) = ENNReal.ofReal ((energy σ).toReal - 2 * (∫ x, h x ∂σ) + C₀) := by
      change ENNReal.ofReal (s ^ 2) * energy (pushK ν) +
          ENNReal.ofReal (C₀ - 2 * s * ∫ x : K, hK_fun x ∂(ν : Measure K)) = _
      conv_lhs => rw [← hEσ_eq, ← ENNReal.ofReal_toReal hEσ_lt.ne]
      rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg (by nlinarith [hIh_le ν, hIh_ge ν])]
      congr 1; rw [hIh_σ]; ring
    rw [hΦ_μ₀_eq, hΦ_σ_eq] at hΦ_le
    have hnn_rhs : 0 ≤ (energy σ).toReal - 2 * (∫ x, h x ∂σ) + C₀ := by
      have : 0 ≤ C₀ - 2 * s * ∫ x : K, hK_fun x ∂(ν : Measure K) := by nlinarith [hIh_le ν, hIh_ge ν]
      rw [hIh_σ]; linarith [ENNReal.toReal_nonneg (a := energy σ)]
    have hle_real := (ENNReal.ofReal_le_ofReal_iff hnn_rhs).mp hΦ_le
    linarith
  -- Variation A: Radial scaling `(1 + δ) • μ₀` gives `(energy μ₀).toReal = ∫ x, h x ∂μ₀`
  have hE₀_eq_Ih : (energy μ₀).toReal = ∫ x, h x ∂μ₀ := by
    have hderiv : ∀ δ : ℝ, |δ| ≤ min (1 / 2) ((M₀ - t₀) / (2 * t₀)) →
        0 ≤ 2 * δ * ((energy μ₀).toReal - ∫ x, h x ∂μ₀) + δ ^ 2 * (energy μ₀).toReal := by
      intro δ hδ
      have hδ1 : |δ| ≤ 1 / 2 := le_trans hδ (min_le_left _ _)
      have hδ2 : |δ| ≤ (M₀ - t₀) / (2 * t₀) := le_trans hδ (min_le_right _ _)
      have h1d_pos : 0 < 1 + δ := by linarith [(abs_le.mp hδ1).1]
      have h1d_le : (1 + δ) * t₀ ≤ M₀ := by
        have : δ * t₀ ≤ (M₀ - t₀) / 2 := by
          have h := (abs_le.mp hδ2).2
          have hmul := mul_le_mul_of_nonneg_right h ht₀_pos.le
          have hsimp : (M₀ - t₀) / (2 * t₀) * t₀ = (M₀ - t₀) / 2 := by field_simp [ht₀_pos.ne']
          linarith
        linarith
      let σ : Measure Space := ENNReal.ofReal (1 + δ) • μ₀
      have hσ_univ : σ Set.univ = ENNReal.ofReal ((1 + δ) * t₀) := by
        simp [σ, hμ₀_univ, ENNReal.ofReal_mul h1d_pos.le]
      have hσ_fin : IsFiniteMeasure σ := ⟨by rw [hσ_univ]; exact ENNReal.ofReal_lt_top⟩
      have hσK : σ Kᶜ = 0 := by simp [σ, hμ₀_compl]
      have hσ_pos : 0 < σ Set.univ := by rw [hσ_univ]; exact ENNReal.ofReal_pos.mpr (mul_pos h1d_pos ht₀_pos)
      have hσ_le : (σ Set.univ).toReal ≤ M₀ := by
        rw [hσ_univ, ENNReal.toReal_ofReal (mul_nonneg h1d_pos.le ht₀_pos.le)]; exact h1d_le
      have hEσ : energy σ = ENNReal.ofReal ((1 + δ) ^ 2) * energy μ₀ := by
        simp only [σ, energy, mutualEnergy]
        have hpot_s : ∀ x, pot (ENNReal.ofReal (1 + δ) • μ₀) x = ENNReal.ofReal (1 + δ) * pot μ₀ x :=
          fun x => pot_smul _ _ x
        simp_rw [hpot_s]
        rw [lintegral_smul_measure, lintegral_const_mul _ (measurable_pot _), smul_eq_mul, ← mul_assoc,
          ← ENNReal.ofReal_mul h1d_pos.le, sq]
      have hEσ_lt : energy σ < ⊤ := by rw [hEσ]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE₀_lt_top
      have hmin_σ := hG_min σ hσ_fin hσK hσ_pos hσ_le hEσ_lt
      have hEσ_real : (energy σ).toReal = (1 + δ) ^ 2 * (energy μ₀).toReal := by
        rw [hEσ, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)]
      have hIσ_real : ∫ x, h x ∂σ = (1 + δ) * ∫ x, h x ∂μ₀ := by
        simp [σ, integral_smul_measure, ENNReal.toReal_ofReal h1d_pos.le, smul_eq_mul]
      rw [hEσ_real, hIσ_real] at hmin_σ
      linarith
    set η : ℝ := min (1 / 2) ((M₀ - t₀) / (2 * t₀))
    have hη_pos : 0 < η := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
    set D0 : ℝ := (energy μ₀).toReal - ∫ x, h x ∂μ₀
    have hD0_ge : 0 ≤ D0 := by
      by_contra hneg; push Not at hneg
      let δ : ℝ := min η (-D0 / ((energy μ₀).toReal + 1))
      have hδ_pos : 0 < δ := lt_min hη_pos (div_pos (by linarith) (by linarith [ENNReal.toReal_nonneg (a := energy μ₀)]))
      have hδ_abs : |δ| ≤ η := by rw [abs_of_pos hδ_pos]; exact min_le_left _ _
      have h1 := hderiv δ hδ_abs
      have hδ_le : δ ≤ -D0 / ((energy μ₀).toReal + 1) := min_le_right _ _
      have hmul : δ * ((energy μ₀).toReal + 1) ≤ -D0 :=
        (le_div_iff₀ (by linarith [ENNReal.toReal_nonneg (a := energy μ₀)])).mp hδ_le
      have hlt : 2 * δ * D0 + δ ^ 2 * (energy μ₀).toReal < 0 := by nlinarith
      linarith
    have hD0_le : D0 ≤ 0 := by
      by_contra hpos; push Not at hpos
      let δ : ℝ := -(min η (D0 / ((energy μ₀).toReal + 1)))
      have hneg_δ : δ < 0 := neg_lt_zero.mpr (lt_min hη_pos (div_pos hpos (by linarith [ENNReal.toReal_nonneg (a := energy μ₀)])))
      have hδ_abs : |δ| ≤ η := by
        rw [abs_of_neg hneg_δ]; simp [δ]
      have h1 := hderiv δ hδ_abs
      have hδ_le : -δ ≤ D0 / ((energy μ₀).toReal + 1) := by simp [δ]
      have hmul : (-δ) * ((energy μ₀).toReal + 1) ≤ D0 :=
        (le_div_iff₀ (by linarith [ENNReal.toReal_nonneg (a := energy μ₀)])).mp hδ_le
      have hlt : 2 * δ * D0 + δ ^ 2 * (energy μ₀).toReal < 0 := by nlinarith
      linarith
    linarith
  -- Variation B: Adding `ε • σ` for any finite-energy `σ` supported on `K` with `mutualEnergy μ₀ σ < ⊤`
  have hvar_add : ∀ (σ : Measure Space), IsFiniteMeasure σ → σ Kᶜ = 0 →
      energy σ < ⊤ → mutualEnergy μ₀ σ < ⊤ →
      ∫ x, h x ∂σ ≤ (mutualEnergy μ₀ σ).toReal := by
    intro σ hσ_fin hσK hEσ hMσ
    by_cases hσ0 : σ Set.univ = 0
    · have hσ_eq0 : σ = 0 := Measure.measure_univ_eq_zero.mp hσ0
      subst hσ_eq0; simp
    have hσ_pos : 0 < (σ Set.univ).toReal := ENNReal.toReal_pos hσ0 (measure_ne_top σ _)
    by_contra hlt; push Not at hlt
    set gap : ℝ := ∫ x, h x ∂σ - (mutualEnergy μ₀ σ).toReal
    have hgap_pos : 0 < gap := by linarith
    let ε : ℝ := min ((M₀ - t₀) / (2 * (σ Set.univ).toReal)) (gap / ((energy σ).toReal + 1))
    have hε_pos : 0 < ε := lt_min (div_pos (by linarith) (by positivity))
      (div_pos hgap_pos (by linarith [ENNReal.toReal_nonneg (a := energy σ)]))
    let τ : Measure Space := μ₀ + ENNReal.ofReal ε • σ
    have hτ_fin : IsFiniteMeasure τ := by
      refine ⟨?_⟩
      simp only [τ, Measure.add_apply, Measure.smul_apply, smul_eq_mul, hμ₀_univ]
      exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top σ _)⟩
    have hτK : τ Kᶜ = 0 := by simp [τ, hμ₀_compl, hσK]
    have hτ_pos : 0 < τ Set.univ := by
      have : μ₀ Set.univ ≤ τ Set.univ := by simp [τ]
      exact lt_of_lt_of_le hμ₀_pos this
    have hτ_le : (τ Set.univ).toReal ≤ M₀ := by
      have h1 : τ Set.univ = ENNReal.ofReal t₀ + ENNReal.ofReal ε * σ Set.univ := by
        simp [τ, hμ₀_univ]
      rw [h1, ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top σ _)),
        ENNReal.toReal_ofReal ht₀_pos.le, ENNReal.toReal_mul, ENNReal.toReal_ofReal hε_pos.le]
      have hε1 : ε ≤ (M₀ - t₀) / (2 * (σ Set.univ).toReal) := min_le_left _ _
      have hmul : ε * (σ Set.univ).toReal ≤ (M₀ - t₀) / 2 := by
        have := mul_le_mul_of_nonneg_right hε1 hσ_pos.le
        have hsimp : (M₀ - t₀) / (2 * (σ Set.univ).toReal) * (σ Set.univ).toReal = (M₀ - t₀) / 2 := by
          field_simp [hσ_pos.ne']
        linarith
      linarith
    have hEε : energy (ENNReal.ofReal ε • σ) = ENNReal.ofReal (ε ^ 2) * energy σ := by
      simp only [energy, mutualEnergy]
      have hpot_s : ∀ x, pot (ENNReal.ofReal ε • σ) x = ENNReal.ofReal ε * pot σ x :=
        fun x => pot_smul _ _ x
      simp_rw [hpot_s]
      rw [lintegral_smul_measure, lintegral_const_mul _ (measurable_pot _), smul_eq_mul, ← mul_assoc,
        ← ENNReal.ofReal_mul hε_pos.le, sq]
    have hMε : mutualEnergy μ₀ (ENNReal.ofReal ε • σ) = ENNReal.ofReal ε * mutualEnergy μ₀ σ := by
      simp only [mutualEnergy, lintegral_smul_measure, smul_eq_mul]
    have hEτ : energy τ = energy μ₀ + 2 * (ENNReal.ofReal ε * mutualEnergy μ₀ σ) +
        ENNReal.ofReal (ε ^ 2) * energy σ := by
      have : IsFiniteMeasure (ENNReal.ofReal ε • σ) := ⟨by
        simp only [Measure.smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top σ _)⟩
      rw [energy_add μ₀ (ENNReal.ofReal ε • σ), hMε, hEε]
    have hEτ_lt : energy τ < ⊤ := by
      rw [hEτ]
      exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hE₀_lt_top,
        ENNReal.mul_lt_top (by norm_num) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hMσ)⟩,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top hEσ⟩
    have hmin_τ := hG_min τ hτ_fin hτK hτ_pos hτ_le hEτ_lt
    have hEτ_real : (energy τ).toReal = (energy μ₀).toReal + 2 * ε * (mutualEnergy μ₀ σ).toReal +
        ε ^ 2 * (energy σ).toReal := by
      rw [hEτ,
        ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hE₀_lt_top.ne,
          ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hMσ.ne)⟩)
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hEσ.ne),
        ENNReal.toReal_add hE₀_lt_top.ne (ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hMσ.ne)),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hε_pos.le, ENNReal.toReal_ofReal (sq_nonneg _),
        show (2 : ℝ≥0∞).toReal = 2 by norm_num]
      ring
    have hint_h_μ₀ : Integrable h μ₀ := by
      refine Integrable.mono' (integrable_const (max hmax 0)) ?_ ?_
      · have hsm : StronglyMeasurable (K.indicator h) := (measurable_indicator_of_continuousOn hK.isClosed hh_contK).stronglyMeasurable
        refine hsm.aestronglyMeasurable.congr ?_
        have hae : ∀ᵐ x : Space ∂μ₀, x ∈ K := by
          rw [ae_iff]; have hset : {x : Space | ¬ x ∈ K} = Kᶜ := rfl; rw [hset]; exact hμ₀_compl
        filter_upwards [hae] with x hx; exact Set.indicator_of_mem hx h
      · have hae : ∀ᵐ x : Space ∂μ₀, x ∈ K := by
          rw [ae_iff]; have hset : {x : Space | ¬ x ∈ K} = Kᶜ := rfl; rw [hset]; exact hμ₀_compl
        filter_upwards [hae] with x hx
        rw [Real.norm_of_nonneg (hh_pos x hx).le]
        exact le_trans (hxmax hx) (le_max_left _ _)
    have hint_h_σ : Integrable h σ := by
      refine Integrable.mono' (integrable_const (max hmax 0)) ?_ ?_
      · have hsm : StronglyMeasurable (K.indicator h) := (measurable_indicator_of_continuousOn hK.isClosed hh_contK).stronglyMeasurable
        refine hsm.aestronglyMeasurable.congr ?_
        have hae : ∀ᵐ x : Space ∂σ, x ∈ K := by
          rw [ae_iff]; have hset : {x : Space | ¬ x ∈ K} = Kᶜ := rfl; rw [hset]; exact hσK
        filter_upwards [hae] with x hx; exact Set.indicator_of_mem hx h
      · have hae : ∀ᵐ x : Space ∂σ, x ∈ K := by
          rw [ae_iff]; have hset : {x : Space | ¬ x ∈ K} = Kᶜ := rfl; rw [hset]; exact hσK
        filter_upwards [hae] with x hx
        rw [Real.norm_of_nonneg (hh_pos x hx).le]
        exact le_trans (hxmax hx) (le_max_left _ _)
    have hIτ_real : ∫ x, h x ∂τ = (∫ x, h x ∂μ₀) + ε * ∫ x, h x ∂σ := by
      have hsm : ∫ x, h x ∂(ENNReal.ofReal ε • σ) = ε * ∫ x, h x ∂σ := by
        rw [integral_smul_measure, ENNReal.toReal_ofReal hε_pos.le, smul_eq_mul]
      change ∫ x, h x ∂(μ₀ + ENNReal.ofReal ε • σ) = _
      rw [integral_add_measure hint_h_μ₀ (hint_h_σ.smul_measure ENNReal.ofReal_ne_top), hsm]
    rw [hEτ_real, hIτ_real] at hmin_τ
    have hε2 : ε ≤ gap / ((energy σ).toReal + 1) := min_le_right _ _
    have hmul : ε * ((energy σ).toReal + 1) ≤ gap :=
      (le_div_iff₀ (by linarith [ENNReal.toReal_nonneg (a := energy σ)])).mp hε2
    nlinarith
  -- Step 1: `ENNReal.ofReal (h x) ≤ pot μ₀ x` for `μ₀`-a.e. `x`
  have hae_ge : ∀ᵐ x : Space ∂μ₀, ENNReal.ofReal (h x) ≤ pot μ₀ x := by
    let E : Set Space := {x ∈ K | pot μ₀ x < ENNReal.ofReal (h x)}
    have hE_meas : MeasurableSet E := by
      have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
      have hmeas_hK : Measurable (fun x => ENNReal.ofReal (K.indicator h x)) :=
        (measurable_indicator_of_continuousOn hK.isClosed hh_contK).ennreal_ofReal
      have hE_eq : E = K ∩ {x : Space | pot μ₀ x < ENNReal.ofReal (K.indicator h x)} := by
        ext x; constructor
        · rintro ⟨hxK, hlt⟩
          refine ⟨hxK, ?_⟩
          change pot μ₀ x < ENNReal.ofReal (K.indicator h x)
          rwa [Set.indicator_of_mem hxK]
        · rintro ⟨hxK, hlt⟩
          change pot μ₀ x < ENNReal.ofReal (K.indicator h x) at hlt
          rw [Set.indicator_of_mem hxK] at hlt
          exact ⟨hxK, hlt⟩
      rw [hE_eq]
      exact hK_meas.inter (measurableSet_lt (measurable_pot μ₀) hmeas_hK)
    have hE_zero : μ₀ E = 0 := by
      by_contra hE_ne
      let σ : Measure Space := μ₀.restrict E
      have hσ_le : σ ≤ μ₀ := Measure.restrict_le_self
      have hσ_fin : IsFiniteMeasure σ := isFiniteMeasure_of_le μ₀ hσ_le
      have hσK : σ Kᶜ = 0 := le_antisymm (le_trans (hσ_le Kᶜ) (le_of_eq hμ₀_compl)) zero_le
      have hEσ : energy σ < ⊤ := lt_of_le_of_lt
        (calc energy σ = ∫⁻ x, pot σ x ∂σ := rfl
          _ ≤ ∫⁻ x, pot μ₀ x ∂μ₀ := lintegral_mono' hσ_le (fun x => pot_mono_measure hσ_le x)) hE₀_lt_top
      have hMσ : mutualEnergy μ₀ σ < ⊤ := lt_of_le_of_lt (lintegral_mono' hσ_le le_rfl) hE₀_lt_top
      have hge := hvar_add σ hσ_fin hσK hEσ hMσ
      -- Strict inequality `mutualEnergy μ₀ σ < ofReal (∫ x, h x ∂σ)` on `E`!
      have hae_E : ∀ᵐ x : Space ∂σ, x ∈ E := ae_restrict_mem hE_meas
      have hfin_σ : ∀ᵐ x : Space ∂σ, pot μ₀ x < ⊤ := by
        filter_upwards [hae_E] with x hx; exact lt_of_le_of_lt hx.2.le ENNReal.ofReal_lt_top
      have hint_pot : Integrable (fun x => (pot μ₀ x).toReal) σ := by
        refine ⟨(measurable_pot μ₀).ennreal_toReal.aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)]
        refine lt_of_le_of_lt (lintegral_mono fun _ => ENNReal.ofReal_toReal_le) hMσ
      have hint_h : Integrable h σ := by
        refine Integrable.mono' (integrable_const (max hmax 0)) ?_ ?_
        · have hsm : StronglyMeasurable (K.indicator h) := (measurable_indicator_of_continuousOn hK.isClosed hh_contK).stronglyMeasurable
          refine hsm.aestronglyMeasurable.congr ?_
          filter_upwards [hae_E] with x hx; exact Set.indicator_of_mem hx.1 h
        · filter_upwards [hae_E] with x hx
          rw [Real.norm_of_nonneg (hh_pos x hx.1).le]
          exact le_trans (hxmax hx.1) (le_max_left _ _)
      have hMσ_real : (mutualEnergy μ₀ σ).toReal = ∫ x, (pot μ₀ x).toReal ∂σ := by
        have h1 : mutualEnergy μ₀ σ = ∫⁻ x, ENNReal.ofReal (pot μ₀ x).toReal ∂σ := by
          refine lintegral_congr_ae ?_
          filter_upwards [hfin_σ] with x hx
          exact (ENNReal.ofReal_toReal hx.ne).symm
        rw [h1, ← ofReal_integral_eq_lintegral_ofReal hint_pot (Eventually.of_forall fun _ => ENNReal.toReal_nonneg),
          ENNReal.toReal_ofReal (integral_nonneg fun _ => ENNReal.toReal_nonneg)]
      have hpos_diff : 0 < ∫ x, (h x - (pot μ₀ x).toReal) ∂σ := by
        have hgt_ae : ∀ᵐ x : Space ∂σ, 0 < h x - (pot μ₀ x).toReal := by
          filter_upwards [hae_E] with x ⟨hxK, hlt⟩
          have hfin_x : pot μ₀ x < ⊤ := lt_of_le_of_lt hlt.le ENNReal.ofReal_lt_top
          have hreal_lt : (pot μ₀ x).toReal < h x := by
            have := (ENNReal.toReal_lt_toReal hfin_x.ne ENNReal.ofReal_ne_top).mpr hlt
            rwa [ENNReal.toReal_ofReal (hh_pos x hxK).le] at this
          linarith
        have hsupp_eq : Function.support (fun x => h x - (pot μ₀ x).toReal) =ᵐ[σ] Set.univ := by
          filter_upwards [hgt_ae] with x hx
          exact propext ⟨fun _ => trivial, fun _ => hx.ne'⟩
        have hpos_meas : 0 < σ (Function.support (fun x => h x - (pot μ₀ x).toReal)) := by
          rw [measure_congr hsupp_eq]
          simp only [σ, Measure.restrict_apply_univ]
          exact pos_iff_ne_zero.mpr hE_ne
        exact (integral_pos_iff_support_of_nonneg_ae (by filter_upwards [hgt_ae] with x hx; exact hx.le)
          (hint_h.sub hint_pot)).mpr hpos_meas
      rw [integral_sub hint_h hint_pot, ← hMσ_real] at hpos_diff
      linarith
    have haeK : ∀ᵐ x : Space ∂μ₀, x ∈ K := by
      rw [ae_iff]; have hset : {x : Space | ¬ x ∈ K} = Kᶜ := rfl; rw [hset]; exact hμ₀_compl
    have hae_notE : ∀ᵐ x : Space ∂μ₀, x ∉ E := by
      rw [ae_iff]
      have hset : {x : Space | ¬ x ∉ E} = E := by ext x; simp
      rw [hset]; exact hE_zero
    filter_upwards [haeK, hae_notE] with x hxK hxnotE
    by_contra hlt; push Not at hlt
    exact hxnotE ⟨hxK, hlt⟩
  -- Step 2: Combine `hae_ge` with `(energy μ₀).toReal = ∫ h dμ₀` to obtain `pot μ₀ x ≤ ofReal (h x)` `μ₀`-a.e.!
  have hae_le : ∀ᵐ x : Space ∂μ₀, pot μ₀ x ≤ ENNReal.ofReal (h x) := by
    have hfin_ae : ∀ᵐ x : Space ∂μ₀, pot μ₀ x < ⊤ := ae_lt_top (measurable_pot μ₀) hE₀_lt_top.ne
    have haeK : ∀ᵐ x : Space ∂μ₀, x ∈ K := by
      rw [ae_iff]; have hset : {x : Space | ¬ x ∈ K} = Kᶜ := rfl; rw [hset]; exact hμ₀_compl
    have hint_pot : Integrable (fun x => (pot μ₀ x).toReal) μ₀ := by
      refine ⟨(measurable_pot μ₀).ennreal_toReal.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)]
      refine lt_of_le_of_lt (lintegral_mono fun _ => ENNReal.ofReal_toReal_le) hE₀_lt_top
    have hint_h : Integrable h μ₀ := by
      refine Integrable.mono' (integrable_const (max hmax 0)) ?_ ?_
      · have hsm : StronglyMeasurable (K.indicator h) := (measurable_indicator_of_continuousOn hK.isClosed hh_contK).stronglyMeasurable
        refine hsm.aestronglyMeasurable.congr ?_
        filter_upwards [haeK] with x hx; exact Set.indicator_of_mem hx h
      · filter_upwards [haeK] with x hx
        rw [Real.norm_of_nonneg (hh_pos x hx).le]
        exact le_trans (hxmax hx) (le_max_left _ _)
    have hE₀_int : (energy μ₀).toReal = ∫ x, (pot μ₀ x).toReal ∂μ₀ := by
      have h1 : energy μ₀ = ∫⁻ x, ENNReal.ofReal (pot μ₀ x).toReal ∂μ₀ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hfin_ae] with x hx
        exact (ENNReal.ofReal_toReal hx.ne).symm
      rw [h1, ← ofReal_integral_eq_lintegral_ofReal hint_pot (Eventually.of_forall fun _ => ENNReal.toReal_nonneg),
        ENNReal.toReal_ofReal (integral_nonneg fun _ => ENNReal.toReal_nonneg)]
    have hnn_diff : ∀ᵐ x : Space ∂μ₀, 0 ≤ (pot μ₀ x).toReal - h x := by
      filter_upwards [hae_ge, hfin_ae, haeK] with x hge hfin hxK
      have := ENNReal.toReal_mono hfin.ne hge
      rw [ENNReal.toReal_ofReal (hh_pos x hxK).le] at this
      linarith
    have hint_zero : ∫ x, ((pot μ₀ x).toReal - h x) ∂μ₀ = 0 := by
      rw [integral_sub hint_pot hint_h, ← hE₀_int, hE₀_eq_Ih, sub_self]
    have hae_eq0 := (integral_eq_zero_iff_of_nonneg_ae hnn_diff (hint_pot.sub hint_h)).mp hint_zero
    filter_upwards [hae_eq0, hfin_ae, haeK] with x hx0 hfin hxK
    have hreal : (pot μ₀ x).toReal = h x := sub_eq_zero.mp hx0
    rw [← ENNReal.ofReal_toReal hfin.ne, hreal]
  -- Step 3: Domination principle upgrades `hae_le` to EVERYWHERE on `Pᶜ`!
  have hdom : ∀ x ∈ Pᶜ, pot μ₀ x ≤ ENNReal.ofReal (h x) :=
    domination_principle hK hμ₀_compl hP_closed hKP hh_cont hh_nn
      (fun a ha R hR hcb => ⟨(hh_harm a ha R hR hcb).1, (hh_harm a ha R hR hcb).2.le⟩)
      hh_pole hae_le
  -- Step 4: Test `hvar_add` with interior ball measure `λ_{x, r}` to get equality on `interior K`!
  have hint_eq : ∀ x ∈ interior K, pot μ₀ x = ENNReal.ofReal (h x) := by
    intro x hx
    apply le_antisymm (hdom x (hK_subP (interior_subset hx)))
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    let R : ℝ := r / 2
    have hR_pos : 0 < R := by positivity
    have hcb : Metric.closedBall x R ⊆ interior K := fun y hy => hr_sub (by
      rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hy
      have : R < r := by change r / 2 < r; linarith
      linarith)
    have hball_subK : Metric.ball x R ⊆ K :=
      (Metric.ball_subset_closedBall.trans hcb).trans interior_subset
    have hvol_pos : 0 < volume (Metric.ball x R) := Metric.measure_ball_pos volume x hR_pos
    have hvol_ne : volume (Metric.ball x R) ≠ ⊤ := (measure_ball_lt_top (x := x) (r := R)).ne
    let σ : Measure Space := (volume (Metric.ball x R))⁻¹ • volume.restrict (Metric.ball x R)
    have hσ_univ : σ Set.univ = 1 := by
      rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
        ENNReal.inv_mul_cancel hvol_pos.ne' hvol_ne]
    have : IsProbabilityMeasure σ := ⟨hσ_univ⟩
    have hσK : σ Kᶜ = 0 := by
      have h0 : σ (Metric.ball x R)ᶜ = 0 := by
        rw [Measure.smul_apply, Measure.restrict_apply Metric.isOpen_ball.measurableSet.compl,
          Set.compl_inter_self, measure_empty, smul_zero]
      exact measure_mono_null (Set.compl_subset_compl.mpr hball_subK) h0
    have hpot_σ_le : ∀ y : Space, pot σ y ≤ ENNReal.ofReal (3 / (2 * R)) := fun y => by
      simp only [pot, σ, lintegral_smul_measure, smul_eq_mul]
      have hsym : ∫⁻ z in Metric.ball x R, newtonKernel y z = ∫⁻ z in Metric.ball x R, newtonKernel z y :=
        lintegral_congr fun z => newtonKernel_symm y z
      rw [hsym]
      exact ballAvg_newtonKernel_le_const x y hR_pos
    have hEσ : energy σ < ⊤ := by
      refine lt_of_le_of_lt (calc energy σ = ∫⁻ y, pot σ y ∂σ := rfl
        _ ≤ ∫⁻ _ : Space, ENNReal.ofReal (3 / (2 * R)) ∂σ := lintegral_mono hpot_σ_le
        _ = ENNReal.ofReal (3 / (2 * R)) := by simp [hσ_univ]) ENNReal.ofReal_lt_top
    have hMσ : mutualEnergy μ₀ σ < ⊤ := by
      rw [mutualEnergy_comm]
      refine lt_of_le_of_lt (calc mutualEnergy σ μ₀ = ∫⁻ y, pot σ y ∂μ₀ := rfl
        _ ≤ ∫⁻ _ : Space, ENNReal.ofReal (3 / (2 * R)) ∂μ₀ := lintegral_mono hpot_σ_le
        _ = ENNReal.ofReal (3 / (2 * R)) * μ₀ Set.univ := lintegral_const _)
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ₀ _))
    have hge_var := hvar_add σ inferInstance hσK hEσ hMσ
    have hIh_σ : ∫ y, h y ∂σ = h x := by
      simp only [σ, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
      exact (hh_harm x (hK_subP (interior_subset hx)) R hR_pos (hcb.trans (interior_subset.trans hK_subP))).2
    rw [hIh_σ] at hge_var
    have havg_eq : mutualEnergy μ₀ σ = (volume (Metric.ball x R))⁻¹ * ∫⁻ y in Metric.ball x R, pot μ₀ y := by
      simp only [mutualEnergy, σ, lintegral_smul_measure, smul_eq_mul]
    calc ENNReal.ofReal (h x)
        ≤ ENNReal.ofReal (mutualEnergy μ₀ σ).toReal := ENNReal.ofReal_le_ofReal hge_var
      _ = mutualEnergy μ₀ σ := ENNReal.ofReal_toReal hMσ.ne
      _ = (volume (Metric.ball x R))⁻¹ * ∫⁻ y in Metric.ball x R, pot μ₀ y := havg_eq
      _ ≤ pot μ₀ x := ballAvg_pot_le μ₀ x hR_pos
  exact ⟨μ₀, hμ₀_fin, hμ₀_compl, hμ₀_pos, hE₀_lt_top, hdom, hint_eq⟩

end GaussVariational

end Variational

section PoissonUniqueness

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open OMA.S_mo_335325 (Space)

section LaplacianAndGreen

/-- Standard orthonormal basis vector `e_i` of `Space = EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def stdBasis (i : Fin 3) : Space :=
  EuclideanSpace.single i (1 : ℝ)

/-- Coordinate partial derivative `∂_i φ(x)`. -/
noncomputable def partialDeriv (i : Fin 3) (φ : Space → ℝ) (x : Space) : ℝ :=
  fderiv ℝ φ x (stdBasis i)

/-- Euclidean Laplacian `Δ φ = ∑ i, ∂_i (∂_i φ)` on `Space = ℝ³`. -/
noncomputable def laplacian (φ : Space → ℝ) (x : Space) : ℝ :=
  ∑ i : Fin 3, partialDeriv i (partialDeriv i φ) x

lemma continuous_partialDeriv {φ : Space → ℝ} (hφ : ContDiff ℝ 1 φ) (i : Fin 3) :
    Continuous (partialDeriv i φ) :=
  (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma contDiff_partialDeriv {φ : Space → ℝ} (hφ : ContDiff ℝ 2 φ) (i : Fin 3) :
    ContDiff ℝ 1 (partialDeriv i φ) :=
  (hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

lemma continuous_laplacian {φ : Space → ℝ} (hφ : ContDiff ℝ 2 φ) :
    Continuous (laplacian φ) :=
  continuous_finsetSum _ fun i _ => continuous_partialDeriv (contDiff_partialDeriv hφ i) i

/-- If `φ` vanishes on an open neighborhood of `x`, then `fderiv ℝ φ x = 0` and `partialDeriv i φ x = 0`. -/
lemma fderiv_eq_zero_of_notMem_tsupport {φ : Space → ℝ} {x : Space} (hx : x ∉ tsupport φ) :
    fderiv ℝ φ x = 0 := by
  have hopen : IsOpen (tsupport φ)ᶜ := isClosed_tsupport φ |>.isOpen_compl
  have hev : φ =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  rw [hev.fderiv_eq, fderiv_const_apply]

lemma partialDeriv_eq_zero_of_notMem_tsupport {φ : Space → ℝ} {x : Space}
    (hx : x ∉ tsupport φ) (i : Fin 3) : partialDeriv i φ x = 0 := by
  simp [partialDeriv, fderiv_eq_zero_of_notMem_tsupport hx]

lemma laplacian_eq_zero_of_notMem_tsupport {φ : Space → ℝ} {x : Space}
    (hx : x ∉ tsupport φ) : laplacian φ x = 0 := by
  have hopen : IsOpen (tsupport φ)ᶜ := isClosed_tsupport φ |>.isOpen_compl
  simp only [laplacian]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hev : partialDeriv i φ =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact partialDeriv_eq_zero_of_notMem_tsupport hy i
  simp [partialDeriv, hev.fderiv_eq]

/-- Symmetric Green's identity on `Space = ℝ³` via the box divergence theorem (`s = ∅`):
    for `φ ∈ C_c²(Space)` and `ψ ∈ C²(Space)`, `∫ x, laplacian φ x * ψ x = ∫ x, φ x * laplacian ψ x`. -/
theorem integral_laplacian_mul_eq_of_compactSupport {φ ψ : Space → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hφ_supp : HasCompactSupport φ) (hψ : ContDiff ℝ 2 ψ) :
    ∫ x : Space, laplacian φ x * ψ x = ∫ x : Space, φ x * laplacian ψ x := by
  -- Choose `M > 0` so `tsupport φ ⊆ Metric.ball 0 (M / 2)`
  obtain ⟨R, hR⟩ := hφ_supp.isBounded.subset_closedBall (0 : Space)
  let M : ℝ := 2 * max R 0 + 2
  have hM_pos : 0 < M := by positivity
  have htsupp_sub : tsupport φ ⊆ Metric.ball (0 : Space) (M / 2) := by
    intro x hx
    have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
    rw [Metric.mem_ball, dist_zero_right]
    have hMdef : M = 2 * max R 0 + 2 := rfl
    linarith [le_max_left R 0]
  -- Transfer via `e : (Fin 3 → ℝ) ≃L[ℝ] Space` (`WithLp.toLp 2`)
  let e : (Fin 3 → ℝ) ≃L[ℝ] Space := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearEquiv
  have he_single : ∀ i : Fin 3, e (Pi.single i (1 : ℝ)) = stdBasis i := fun i => by
    ext j; simp [e, stdBasis, PiLp.single_apply]
  -- Define vector field `F : (Fin 3 → ℝ) → Fin 3 → ℝ`
  let F : (Fin 3 → ℝ) → Fin 3 → ℝ := fun v i =>
    φ (e v) * partialDeriv i ψ (e v) - ψ (e v) * partialDeriv i φ (e v)
  -- Differentiability of each component `F_i`
  have hF_comp_c1 : ∀ i : Fin 3, ContDiff ℝ 1 (fun v : Fin 3 → ℝ => F v i) := fun i => by
    have hφ1 : ContDiff ℝ 1 (fun v => φ (e v)) := (hφ.of_le (by norm_num)).comp e.contDiff
    have hψ1 : ContDiff ℝ 1 (fun v => ψ (e v)) := (hψ.of_le (by norm_num)).comp e.contDiff
    have hdφ1 : ContDiff ℝ 1 (fun v => partialDeriv i φ (e v)) := (contDiff_partialDeriv hφ i).comp e.contDiff
    have hdψ1 : ContDiff ℝ 1 (fun v => partialDeriv i ψ (e v)) := (contDiff_partialDeriv hψ i).comp e.contDiff
    exact (hφ1.mul hdψ1).sub (hψ1.mul hdφ1)
  have hF_c1 : ContDiff ℝ 1 F := contDiff_pi.mpr hF_comp_c1
  have hF_diff : ∀ v : Fin 3 → ℝ, HasFDerivAt F (fderiv ℝ F v) v := fun v =>
    (hF_c1.differentiable one_ne_zero).differentiableAt.hasFDerivAt
  -- Compute divergence `∑ i, (fderiv ℝ F v) (Pi.single i 1) i = φ(e v) Δψ(e v) - ψ(e v) Δφ(e v)`
  have hdiv_eq : ∀ v : Fin 3 → ℝ,
      (∑ i : Fin 3, (fderiv ℝ F v) (Pi.single i (1 : ℝ)) i) =
      φ (e v) * laplacian ψ (e v) - ψ (e v) * laplacian φ (e v) := by
    intro v
    have hcomp_deriv : ∀ i : Fin 3,
        (fderiv ℝ F v) (Pi.single i (1 : ℝ)) i =
        φ (e v) * partialDeriv i (partialDeriv i ψ) (e v) -
        ψ (e v) * partialDeriv i (partialDeriv i φ) (e v) := by
      intro i
      have hproj : HasFDerivAt (fun w : Fin 3 → ℝ => F w i)
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp (fderiv ℝ F v)) v :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp v (hF_diff v)
      have hφ_at : HasFDerivAt (fun w => φ (e w)) ((fderiv ℝ φ (e v)).comp e.toContinuousLinearMap) v :=
        ((hφ.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp v e.hasFDerivAt
      have hψ_at : HasFDerivAt (fun w => ψ (e w)) ((fderiv ℝ ψ (e v)).comp e.toContinuousLinearMap) v :=
        ((hψ.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp v e.hasFDerivAt
      have hdφ_at : HasFDerivAt (fun w => partialDeriv i φ (e w))
          ((fderiv ℝ (partialDeriv i φ) (e v)).comp e.toContinuousLinearMap) v :=
        (((contDiff_partialDeriv hφ i).differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp v e.hasFDerivAt
      have hdψ_at : HasFDerivAt (fun w => partialDeriv i ψ (e w))
          ((fderiv ℝ (partialDeriv i ψ) (e v)).comp e.toContinuousLinearMap) v :=
        (((contDiff_partialDeriv hψ i).differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp v e.hasFDerivAt
      have hprod := (hφ_at.mul hdψ_at).sub (hψ_at.mul hdφ_at)
      have huniq := hproj.unique hprod
      have heval := congrArg (fun L => L (Pi.single i (1 : ℝ))) huniq
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        sub_apply, add_apply, smul_apply, smul_eq_mul, ContinuousLinearEquiv.coe_coe, he_single] at heval
      change (fderiv ℝ F v) (Pi.single i 1) i = _
      rw [heval]
      simp only [partialDeriv]; ring
    simp_rw [hcomp_deriv, Finset.sum_sub_distrib, ← Finset.mul_sum, laplacian]
  -- Apply box divergence theorem on `[-M, M]³` (`a = fun _ => -M`, `b = fun _ => M`)
  let a : Fin 3 → ℝ := fun _ => -M
  let b : Fin 3 → ℝ := fun _ => M
  have hab : a ≤ b := fun _ => by linarith
  have hcont_div : Continuous (fun v : Fin 3 → ℝ => ∑ i : Fin 3, (fderiv ℝ F v) (Pi.single i (1 : ℝ)) i) := by
    simp_rw [hdiv_eq]
    exact (((hφ.continuous.comp e.continuous).mul ((continuous_laplacian hψ).comp e.continuous)).sub
      ((hψ.continuous.comp e.continuous).mul ((continuous_laplacian hφ).comp e.continuous)))
  have hdiv_thm := integral_divergence_of_hasFDerivAt_off_countable (E := ℝ) a b hab F (fderiv ℝ F)
    ∅ Set.countable_empty hF_c1.continuous.continuousOn (fun x _ => hF_diff x)
    (hcont_div.integrableOn_Icc)
  -- Every boundary face integral vanishes because `‖e v‖ ≥ M > M / 2` on faces!
  have hface_zero : ∀ (i : Fin 3) (c : ℝ), |c| = M → ∀ x : Fin 2 → ℝ, F (i.insertNth c x) i = 0 := by
    intro i c hc x
    have hnorm_ge : M ≤ ‖e (i.insertNth c x)‖ := by
      have hcoord : |(e (i.insertNth c x)).ofLp i| ≤ ‖e (i.insertNth c x)‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (e (i.insertNth c x)) i
      have heq : (e (i.insertNth c x)).ofLp i = c := by simp [e]
      rw [heq, hc] at hcoord
      exact hcoord
    have hnot : e (i.insertNth c x) ∉ tsupport φ := fun hmem => by
      have hlt : ‖e (i.insertNth c x)‖ < M / 2 := by
        simpa [Metric.mem_ball, dist_zero_right] using htsupp_sub hmem
      linarith
    simp [F, image_eq_zero_of_notMem_tsupport hnot, partialDeriv_eq_zero_of_notMem_tsupport hnot i]
  have hrhs_zero : (∑ i : Fin 3,
      ((∫ x : Fin 2 → ℝ in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove), F (i.insertNth (b i) x) i) -
       ∫ x : Fin 2 → ℝ in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove), F (i.insertNth (a i) x) i)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have h1 : ∀ x, F (i.insertNth (b i) x) i = 0 := hface_zero i M (abs_of_pos hM_pos)
    have h2 : ∀ x, F (i.insertNth (a i) x) i = 0 := hface_zero i (-M) (by rw [abs_neg, abs_of_pos hM_pos])
    simp [h1, h2]
  rw [hrhs_zero] at hdiv_thm
  simp_rw [hdiv_eq] at hdiv_thm
  -- Extend box integral on `Icc a b` to all of `Fin 3 → ℝ` (integrand vanishes outside `Icc a b`!)
  have hout_zero : ∀ v : Fin 3 → ℝ, v ∉ Set.Icc a b →
      φ (e v) * laplacian ψ (e v) - ψ (e v) * laplacian φ (e v) = 0 := by
    intro v hv
    have hnot : e v ∉ tsupport φ := fun hmem => by
      have hlt : ‖e v‖ < M / 2 := by simpa [Metric.mem_ball, dist_zero_right] using htsupp_sub hmem
      apply hv
      constructor
      · intro i
        have hle : |v i| ≤ ‖e v‖ := by simpa [Real.norm_eq_abs, e] using PiLp.norm_apply_le (e v) i
        linarith [(abs_le.mp (le_trans hle hlt.le)).1]
      · intro i
        have hle : |v i| ≤ ‖e v‖ := by simpa [Real.norm_eq_abs, e] using PiLp.norm_apply_le (e v) i
        linarith [(abs_le.mp (le_trans hle hlt.le)).2]
    simp [image_eq_zero_of_notMem_tsupport hnot, laplacian_eq_zero_of_notMem_tsupport hnot]
  have hfull_eq_box :
      ∫ v : Fin 3 → ℝ, (φ (e v) * laplacian ψ (e v) - ψ (e v) * laplacian φ (e v)) =
      ∫ v : Fin 3 → ℝ in Set.Icc a b, (φ (e v) * laplacian ψ (e v) - ψ (e v) * laplacian φ (e v)) := by
    rw [← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    by_cases hv : v ∈ Set.Icc a b
    · rw [Set.indicator_of_mem hv]
    · rw [Set.indicator_of_notMem hv]; dsimp only; exact hout_zero v hv
  have hfull_zero : ∫ v : Fin 3 → ℝ, (φ (e v) * laplacian ψ (e v) - ψ (e v) * laplacian φ (e v)) = 0 := by
    rw [hfull_eq_box, hdiv_thm]
  -- Pull back to `Space` via `PiLp.volume_preserving_toLp (Fin 3)`
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin 3)
  have hpull : ∫ x : Space, (φ x * laplacian ψ x - ψ x * laplacian φ x) =
      ∫ v : Fin 3 → ℝ, (φ (e v) * laplacian ψ (e v) - ψ (e v) * laplacian φ (e v)) :=
    (hmp.integral_comp (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding
      (fun x : Space => φ x * laplacian ψ x - ψ x * laplacian φ x)).symm
  rw [hfull_zero] at hpull
  have hint1 : Integrable (fun x : Space => φ x * laplacian ψ x) volume :=
    (hφ.continuous.mul (continuous_laplacian hψ)).integrable_of_hasCompactSupport
      (hφ_supp.mul_right)
  have hint2 : Integrable (fun x : Space => ψ x * laplacian φ x) volume := by
    refine (hψ.continuous.mul (continuous_laplacian hφ)).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact hφ_supp fun x hx => ?_
    by_contra hnot
    exact hx (by simp [laplacian_eq_zero_of_notMem_tsupport hnot])
  rw [integral_sub hint1 hint2] at hpull
  have hcomm : ∫ x : Space, laplacian φ x * ψ x = ∫ x : Space, ψ x * laplacian φ x :=
    integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
  linarith

lemma integral_laplacian_eq_zero {φ : Space → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ_supp : HasCompactSupport φ) :
    ∫ x : Space, laplacian φ x = 0 := by
  have h := integral_laplacian_mul_eq_of_compactSupport hφ hφ_supp (ψ := fun _ => (1 : ℝ)) contDiff_const
  have hlap1 : ∀ x : Space, laplacian (fun _ => (1 : ℝ)) x = 0 := fun x => by
    have hp0 : ∀ i : Fin 3, partialDeriv i (fun _ : Space => (1 : ℝ)) = fun _ => 0 := fun i =>
      funext fun z => by simp [partialDeriv, fderiv_const_apply]
    simp [laplacian, hp0, partialDeriv, fderiv_const_apply]
  simp only [mul_one, hlap1, mul_zero, integral_zero] at h
  exact h

end LaplacianAndGreen

section PoissonFormula

/-- Smooth regularized Newtonian kernel `G_ε(v) = (‖v‖² + ε²)^{-1/2}`. -/
noncomputable def regKernel (ε : ℝ) (v : Space) : ℝ :=
  (Real.sqrt (‖v‖ ^ 2 + ε ^ 2))⁻¹

/-- Positive integrable Poisson density `3 / ((1 + ‖w‖²)² √(1 + ‖w‖²))` on `ℝ³`. -/
noncomputable def poissonDens (w : Space) : ℝ :=
  3 / ((‖w‖ ^ 2 + 1) ^ 2 * Real.sqrt (‖w‖ ^ 2 + 1))

/-- Positive distributional Laplacian constant `C₃ = ∫ w : Space, poissonDens w` (`= 4π`). -/
noncomputable def poissonConst : ℝ :=
  ∫ w : Space, poissonDens w

lemma contDiff_norm_sq : ContDiff ℝ (⊤ : ℕ∞) (fun v : Space => ‖v‖ ^ 2) := by
  have heq : (fun v : Space => ‖v‖ ^ 2) = fun v => inner ℝ v v :=
    funext fun v => (real_inner_self_eq_norm_sq v).symm
  rw [heq]
  exact contDiff_id.inner ℝ contDiff_id

lemma contDiff_regKernel {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ 2 (regKernel ε) := by
  unfold regKernel
  have h1 : ContDiff ℝ 2 (fun v : Space => ‖v‖ ^ 2 + ε ^ 2) :=
    (contDiff_norm_sq.of_le (WithTop.coe_le_coe.mpr le_top)).add contDiff_const
  have hpos : ∀ v : Space, ‖v‖ ^ 2 + ε ^ 2 ≠ 0 := fun v => (by positivity : 0 < ‖v‖ ^ 2 + ε ^ 2).ne'
  have h2 : ContDiff ℝ 2 (fun v : Space => Real.sqrt (‖v‖ ^ 2 + ε ^ 2)) := h1.sqrt hpos
  exact h2.inv fun v => (Real.sqrt_pos.mpr (by positivity)).ne'

lemma norm_sq_add_smul_stdBasis (x : Space) (i : Fin 3) (t : ℝ) :
    ‖x + t • stdBasis i‖ ^ 2 = ‖x‖ ^ 2 + 2 * x.ofLp i * t + t ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, stdBasis]
  fin_cases i <;> simp <;> ring

/-- Exact Laplacian of the regularized kernel: `Δ G_ε(v) = -3 ε² / ((‖v‖² + ε²)² √(‖v‖² + ε²))`. -/
lemma laplacian_regKernel {ε : ℝ} (hε : 0 < ε) (v : Space) :
    laplacian (regKernel ε) v = -3 * ε ^ 2 / ((‖v‖ ^ 2 + ε ^ 2) ^ 2 * Real.sqrt (‖v‖ ^ 2 + ε ^ 2)) := by
  -- First compute `partialDeriv i (regKernel ε) x = -x.ofLp i / ((‖x‖^2 + ε^2) * √(‖x‖^2 + ε^2))`
  have hpart1 : ∀ (i : Fin 3) (x : Space),
      partialDeriv i (regKernel ε) x = -x.ofLp i / ((‖x‖ ^ 2 + ε ^ 2) * Real.sqrt (‖x‖ ^ 2 + ε ^ 2)) := by
    intro i x
    let g : ℝ → ℝ := fun t => regKernel ε (x + t • stdBasis i)
    have h0 : x + (0 : ℝ) • stdBasis i = x := by simp
    have hline : HasDerivAt (fun t : ℝ => x + t • stdBasis i) (stdBasis i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (stdBasis i)).const_add x
    have hcomp_deriv : deriv g 0 = partialDeriv i (regKernel ε) x := by
      have hfd : HasFDerivAt (regKernel ε) (fderiv ℝ (regKernel ε) x) (x + (0 : ℝ) • stdBasis i) := by
        rw [h0]; exact ((contDiff_regKernel hε).differentiable (by norm_num)).differentiableAt.hasFDerivAt
      exact (hfd.comp_hasDerivAt 0 hline).deriv
    have hnsq : HasDerivAt (fun t : ℝ => ‖x + t • stdBasis i‖ ^ 2 + ε ^ 2) (2 * x.ofLp i) 0 := by
      have heq_f : (fun t : ℝ => ‖x + t • stdBasis i‖ ^ 2 + ε ^ 2) =
          fun t => (‖x‖ ^ 2 + 2 * x.ofLp i * t + t ^ 2) + ε ^ 2 :=
        funext fun t => by rw [norm_sq_add_smul_stdBasis]
      rw [heq_f]
      have h1 : HasDerivAt (fun t : ℝ => 2 * x.ofLp i * t) (2 * x.ofLp i) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * x.ofLp i)
      have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * (0 : ℝ) ^ (2 - 1)) 0 := hasDerivAt_pow 2 0
      simpa using (((h1.const_add (‖x‖ ^ 2)).add h2).add_const (ε ^ 2))
    have hpos : 0 < ‖x‖ ^ 2 + ε ^ 2 := by positivity
    have hpos0 : ‖x + (0 : ℝ) • stdBasis i‖ ^ 2 + ε ^ 2 ≠ 0 := by rw [h0]; exact hpos.ne'
    have hsq : HasDerivAt (fun t : ℝ => Real.sqrt (‖x + t • stdBasis i‖ ^ 2 + ε ^ 2))
        (2 * x.ofLp i / (2 * Real.sqrt (‖x‖ ^ 2 + ε ^ 2))) 0 := by
      have := hnsq.sqrt hpos0
      rwa [h0] at this
    have hsq_ne0 : Real.sqrt (‖x + (0 : ℝ) • stdBasis i‖ ^ 2 + ε ^ 2) ≠ 0 := by
      rw [h0]; exact (Real.sqrt_pos.mpr hpos).ne'
    have hinv : HasDerivAt g
        (-(2 * x.ofLp i / (2 * Real.sqrt (‖x‖ ^ 2 + ε ^ 2))) / (Real.sqrt (‖x‖ ^ 2 + ε ^ 2)) ^ 2) 0 := by
      have := hsq.inv hsq_ne0
      rw [h0] at this
      exact this
    have heq := hcomp_deriv.symm.trans hinv.deriv
    rw [heq, Real.sq_sqrt hpos.le]
    field_simp [(Real.sqrt_pos.mpr hpos).ne', hpos.ne']
  -- Next differentiate `partialDeriv i (regKernel ε)` along `stdBasis i`
  have hpart2 : ∀ i : Fin 3,
      partialDeriv i (partialDeriv i (regKernel ε)) v =
      -(‖v‖ ^ 2 + ε ^ 2 - 3 * v.ofLp i ^ 2) / ((‖v‖ ^ 2 + ε ^ 2) ^ 2 * Real.sqrt (‖v‖ ^ 2 + ε ^ 2)) := by
    intro i
    let hfun : ℝ → ℝ := fun t => partialDeriv i (regKernel ε) (v + t • stdBasis i)
    have h0 : v + (0 : ℝ) • stdBasis i = v := by simp
    have hline : HasDerivAt (fun t : ℝ => v + t • stdBasis i) (stdBasis i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (stdBasis i)).const_add v
    have hcomp_deriv : deriv hfun 0 = partialDeriv i (partialDeriv i (regKernel ε)) v := by
      have hfd : HasFDerivAt (partialDeriv i (regKernel ε))
          (fderiv ℝ (partialDeriv i (regKernel ε)) v) (v + (0 : ℝ) • stdBasis i) := by
        rw [h0]; exact ((contDiff_partialDeriv (contDiff_regKernel hε) i).differentiable one_ne_zero).differentiableAt.hasFDerivAt
      exact (hfd.comp_hasDerivAt 0 hline).deriv
    have hcoord : ∀ t : ℝ, (v + t • stdBasis i).ofLp i = v.ofLp i + t := fun t => by
      simp [stdBasis]
    have hfun_eq : hfun = fun t => -(v.ofLp i + t) /
        ((‖v + t • stdBasis i‖ ^ 2 + ε ^ 2) * Real.sqrt (‖v + t • stdBasis i‖ ^ 2 + ε ^ 2)) :=
      funext fun t => by rw [show hfun t = _ from hpart1 i (v + t • stdBasis i), hcoord t]
    have hnum : HasDerivAt (fun t : ℝ => -(v.ofLp i + t)) (-1) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add (v.ofLp i)).neg
    have hnsq : HasDerivAt (fun t : ℝ => ‖v + t • stdBasis i‖ ^ 2 + ε ^ 2) (2 * v.ofLp i) 0 := by
      have heq_f : (fun t : ℝ => ‖v + t • stdBasis i‖ ^ 2 + ε ^ 2) =
          fun t => (‖v‖ ^ 2 + 2 * v.ofLp i * t + t ^ 2) + ε ^ 2 :=
        funext fun t => by rw [norm_sq_add_smul_stdBasis]
      rw [heq_f]
      have h1 : HasDerivAt (fun t : ℝ => 2 * v.ofLp i * t) (2 * v.ofLp i) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * v.ofLp i)
      have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * (0 : ℝ) ^ (2 - 1)) 0 := hasDerivAt_pow 2 0
      simpa using (((h1.const_add (‖v‖ ^ 2)).add h2).add_const (ε ^ 2))
    have hpos : 0 < ‖v‖ ^ 2 + ε ^ 2 := by positivity
    have hpos0 : ‖v + (0 : ℝ) • stdBasis i‖ ^ 2 + ε ^ 2 ≠ 0 := by rw [h0]; exact hpos.ne'
    have hsq : HasDerivAt (fun t : ℝ => Real.sqrt (‖v + t • stdBasis i‖ ^ 2 + ε ^ 2))
        (2 * v.ofLp i / (2 * Real.sqrt (‖v‖ ^ 2 + ε ^ 2))) 0 := by
      have := hnsq.sqrt hpos0
      rwa [h0] at this
    have hden := hnsq.mul hsq
    have hden_ne : (‖v + (0 : ℝ) • stdBasis i‖ ^ 2 + ε ^ 2) * Real.sqrt (‖v + (0 : ℝ) • stdBasis i‖ ^ 2 + ε ^ 2) ≠ 0 := by
      rw [h0]; exact mul_ne_zero hpos.ne' (Real.sqrt_pos.mpr hpos).ne'
    have hquot := hnum.div hden hden_ne
    have hquot_eq : ((fun t : ℝ => -(v.ofLp i + t)) /
        ((fun t : ℝ => ‖v + t • stdBasis i‖ ^ 2 + ε ^ 2) *
          fun t : ℝ => Real.sqrt (‖v + t • stdBasis i‖ ^ 2 + ε ^ 2))) = hfun :=
      funext fun t => by rw [hfun_eq]; rfl
    rw [hquot_eq] at hquot
    have heq := hcomp_deriv.symm.trans hquot.deriv
    rw [heq, h0]
    set R : ℝ := ‖v‖ ^ 2 + ε ^ 2
    set S : ℝ := Real.sqrt R
    have hSpos : 0 < S := Real.sqrt_pos.mpr hpos
    have hS2 : S ^ 2 = R := Real.sq_sqrt hpos.le
    have hRne : R ≠ 0 := hpos.ne'
    have hSne : S ≠ 0 := hSpos.ne'
    simp only [Pi.mul_apply, h0]
    change (-1 * (R * S) - -(v.ofLp i + 0) * (2 * v.ofLp i * S + R * (2 * v.ofLp i / (2 * S)))) /
        (R * S) ^ 2 = -(R - 3 * v.ofLp i ^ 2) / (R ^ 2 * S)
    field_simp [hRne, hSne]
    nlinarith [hS2]
  simp only [laplacian]
  simp_rw [hpart2]
  rw [← Finset.sum_div, Fin.sum_univ_three]
  have hnorm_sum : v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 + v.ofLp 2 ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]
  congr 1; linarith

lemma continuous_poissonDens : Continuous poissonDens := by
  unfold poissonDens
  refine continuous_const.div ?_ fun w =>
    mul_ne_zero (by positivity) (Real.sqrt_pos.mpr (by positivity)).ne'
  exact ((continuous_norm.pow 2).add continuous_const).pow 2 |>.mul
    (((continuous_norm.pow 2).add continuous_const).sqrt)

/-- Integrability and strict positivity of `poissonDens` on `Space = ℝ³` via 3D polar coordinates. -/
lemma integrable_poissonDens : Integrable poissonDens volume := by
  refine ⟨continuous_poissonDens.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun w => by unfold poissonDens; positivity)]
  -- Compute 3D polar integral via `homeomorphUnitSphereProd Space`
  have hmp := Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure Space)
  set σ := (volume : Measure Space).toSphere
  set ν := Measure.volumeIoiPow (Module.finrank ℝ Space - 1)
  let e := (homeomorphUnitSphereProd Space).toMeasurableEquiv
  have hcompl : ∫⁻ w : Space, ENNReal.ofReal (poissonDens w) =
      ∫⁻ w in ({(0 : Space)}ᶜ : Set Space), ENNReal.ofReal (poissonDens w) := by
    rw [← lintegral_indicator (measurableSet_singleton (0 : Space)).compl]
    refine lintegral_congr_ae ?_
    have hne : ∀ᵐ w : Space ∂volume, w ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hne] with w hw
    rw [Set.indicator_of_mem hw]
  rw [hcompl, ← lintegral_subtype_comap (measurableSet_singleton (0 : Space)).compl]
  let radial : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (3 / ((r ^ 2 + 1) ^ 2 * Real.sqrt (r ^ 2 + 1)))
  have hcomp_eq : ∫⁻ z : ↥({(0 : Space)}ᶜ : Set Space), ENNReal.ofReal (poissonDens z.val)
        ∂(Measure.comap Subtype.val volume) =
      ∫⁻ q : Metric.sphere (0 : Space) 1 × Set.Ioi (0 : ℝ), radial q.2.val ∂(σ.prod ν) := by
    have h1 := hmp.lintegral_comp_emb e.measurableEmbedding
      (fun q : Metric.sphere (0 : Space) 1 × Set.Ioi (0 : ℝ) => radial q.2.val)
    rw [← h1]
    congr 1; funext z
    have hnorm : ((homeomorphUnitSphereProd Space z).2 : ℝ) = ‖z.val‖ := by
      simp [homeomorphUnitSphereProd]
    simp [radial, poissonDens, hnorm]
  rw [hcomp_eq]
  have hmeas_rad : Measurable radial := by
    refine Continuous.measurable ?_
    refine ENNReal.continuous_ofReal.comp (continuous_const.div ?_ fun r =>
      mul_ne_zero (by positivity) (Real.sqrt_pos.mpr (by positivity)).ne')
    exact ((continuous_pow 2).add continuous_const).pow 2 |>.mul
      (((continuous_pow 2).add continuous_const).sqrt)
  have hmeas_q : Measurable (fun q : Metric.sphere (0 : Space) 1 × Set.Ioi (0 : ℝ) => radial q.2.val) :=
    hmeas_rad.comp (measurable_subtype_coe.comp measurable_snd)
  rw [lintegral_prod _ hmeas_q.aemeasurable]
  simp only [lintegral_const]
  have hfin : Module.finrank ℝ Space - 1 = 2 := by rw [finrank_euclideanSpace_fin]
  have hν_eq : ν = (Measure.comap Subtype.val volume).withDensity
      (fun r : Set.Ioi (0 : ℝ) => ENNReal.ofReal (r.val ^ 2)) := by
    simp only [ν, Measure.volumeIoiPow, hfin]
  have hmeas_sq' : Measurable (fun r : Set.Ioi (0 : ℝ) => ENNReal.ofReal (r.val ^ 2)) :=
    ((continuous_pow 2).comp continuous_subtype_val).measurable.ennreal_ofReal
  have hmeas_rad' : Measurable (fun r : Set.Ioi (0 : ℝ) => radial r.val) :=
    hmeas_rad.comp measurable_subtype_coe
  rw [hν_eq, lintegral_withDensity_eq_lintegral_mul _ hmeas_sq' hmeas_rad']
  simp only [Pi.mul_apply]
  have hsub_mul : ∀ r : Set.Ioi (0 : ℝ),
      ENNReal.ofReal (r.val ^ 2) * radial r.val =
      ENNReal.ofReal (3 * r.val ^ 2 / ((r.val ^ 2 + 1) ^ 2 * Real.sqrt (r.val ^ 2 + 1))) := fun r => by
    simp only [radial]
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1; ring
  rw [lintegral_congr hsub_mul,
    lintegral_subtype_comap (f := fun r : ℝ => ENNReal.ofReal (3 * r ^ 2 / ((r ^ 2 + 1) ^ 2 * Real.sqrt (r ^ 2 + 1)))) measurableSet_Ioi]
  -- Bound `∫⁻ r in Ioi 0, ENNReal.ofReal (3 r² / ((r²+1)² √(r²+1))) ≤ 1` by FTC on `[0, n+1]` + MCT!
  let g1 : ℝ → ℝ := fun r => 3 * r ^ 2 / ((r ^ 2 + 1) ^ 2 * Real.sqrt (r ^ 2 + 1))
  have hg1_cont : Continuous g1 := by
    refine (continuous_const.mul (continuous_pow 2)).div ?_ fun r =>
      mul_ne_zero (by positivity) (Real.sqrt_pos.mpr (by positivity)).ne'
    exact ((continuous_pow 2).add continuous_const).pow 2 |>.mul
      (((continuous_pow 2).add continuous_const).sqrt)
  have hIoo_le : ∀ n : ℕ, ∫⁻ r in Set.Ioo (0 : ℝ) (n + 1 : ℝ), ENNReal.ofReal (g1 r) ≤ 1 := by
    intro n
    rw [lintegral_Ioo_ofReal_eq_intervalIntegral (by positivity) (fun r _ => by unfold g1; positivity)
      (hg1_cont.intervalIntegrable 0 (n + 1 : ℝ))]
    let F1 : ℝ → ℝ := fun r => r ^ 3 / ((r ^ 2 + 1) * Real.sqrt (r ^ 2 + 1))
    have hF1_deriv : ∀ r ∈ Set.uIcc (0 : ℝ) (n + 1 : ℝ), HasDerivAt F1 (g1 r) r := by
      intro r _
      have hpos : 0 < r ^ 2 + 1 := by positivity
      have h1 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * r ^ 2) r := by
        simpa using hasDerivAt_pow 3 r
      have h2 : HasDerivAt (fun t : ℝ => t ^ 2 + 1) (2 * r) r := by
        simpa using (hasDerivAt_pow 2 r).add_const (1 : ℝ)
      have h3 : HasDerivAt (fun t : ℝ => Real.sqrt (t ^ 2 + 1))
          (2 * r / (2 * Real.sqrt (r ^ 2 + 1))) r := h2.sqrt hpos.ne'
      have hden := h2.mul h3
      have hden_ne : (r ^ 2 + 1) * Real.sqrt (r ^ 2 + 1) ≠ 0 :=
        mul_ne_zero hpos.ne' (Real.sqrt_pos.mpr hpos).ne'
      have hq := h1.div hden hden_ne
      have hq_eq : ((fun t : ℝ => t ^ 3) /
          ((fun t : ℝ => t ^ 2 + 1) * fun t : ℝ => Real.sqrt (t ^ 2 + 1))) = F1 :=
        funext fun _ => rfl
      rw [hq_eq] at hq
      refine hq.congr_deriv ?_
      set R : ℝ := r ^ 2 + 1
      set S : ℝ := Real.sqrt R
      have hS2 : S ^ 2 = R := Real.sq_sqrt hpos.le
      have hSne : S ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      have hRne : R ≠ 0 := hpos.ne'
      simp only [Pi.mul_apply]
      change (3 * r ^ 2 * (R * S) - r ^ 3 * (2 * r * S + R * (2 * r / (2 * S)))) / (R * S) ^ 2 =
        3 * r ^ 2 / (R ^ 2 * S)
      field_simp [hRne, hSne]
      rw [hS2]
      have hRdef : R = r ^ 2 + 1 := rfl
      rw [hRdef]; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF1_deriv
      (hg1_cont.intervalIntegrable 0 (n + 1 : ℝ))
    rw [hftc]
    have hF0 : F1 0 = 0 := by simp [F1]
    rw [hF0, sub_zero]
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 from ENNReal.ofReal_one.symm]
    apply ENNReal.ofReal_le_ofReal
    rw [div_le_one (mul_pos (by positivity) (Real.sqrt_pos.mpr (by positivity)))]
    have hL_nn : (0 : ℝ) ≤ (n + 1 : ℝ) := by positivity
    have h1 : (n + 1 : ℝ) ≤ Real.sqrt ((n + 1 : ℝ) ^ 2 + 1) :=
      calc (n + 1 : ℝ) = Real.sqrt ((n + 1 : ℝ) ^ 2) := (Real.sqrt_sq hL_nn).symm
        _ ≤ Real.sqrt ((n + 1 : ℝ) ^ 2 + 1) := Real.sqrt_le_sqrt (by linarith)
    have h2 : (n + 1 : ℝ) ^ 2 ≤ (n + 1 : ℝ) ^ 2 + 1 := by linarith
    calc (n + 1 : ℝ) ^ 3 = (n + 1 : ℝ) ^ 2 * (n + 1 : ℝ) := by ring
      _ ≤ ((n + 1 : ℝ) ^ 2 + 1) * Real.sqrt ((n + 1 : ℝ) ^ 2 + 1) :=
          mul_le_mul h2 h1 hL_nn (by positivity)
  have hIoi_le : ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (g1 r) ≤ 1 := by
    have hunion : Set.Ioi (0 : ℝ) = ⋃ n : ℕ, Set.Ioo (0 : ℝ) (n + 1 : ℝ) := by
      ext r; simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioo]
      constructor
      · intro hr; obtain ⟨n, hn⟩ := exists_nat_gt r; exact ⟨n, hr, by linarith⟩
      · rintro ⟨_, hr, _⟩; exact hr
    rw [← lintegral_indicator measurableSet_Ioi]
    have hind : ∀ r : ℝ, (Set.Ioi (0 : ℝ)).indicator (fun t => ENNReal.ofReal (g1 t)) r =
        ⨆ n : ℕ, (Set.Ioo (0 : ℝ) (n + 1 : ℝ)).indicator (fun t => ENNReal.ofReal (g1 t)) r := fun r => by
      by_cases hr : r ∈ Set.Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem hr]
        obtain ⟨n₀, hn₀⟩ := exists_nat_gt r
        apply le_antisymm
        · have hr0 : r ∈ Set.Ioo (0 : ℝ) (n₀ + 1 : ℝ) := ⟨hr, by linarith⟩
          rw [← Set.indicator_of_mem hr0 (fun t => ENNReal.ofReal (g1 t))]
          exact le_iSup (fun n : ℕ => (Set.Ioo (0 : ℝ) (n + 1 : ℝ)).indicator (fun t => ENNReal.ofReal (g1 t)) r) n₀
        · refine iSup_le fun n => ?_
          by_cases hn : r ∈ Set.Ioo (0 : ℝ) (n + 1 : ℝ)
          · rw [Set.indicator_of_mem hn]
          · rw [Set.indicator_of_notMem hn]; exact zero_le
      · rw [Set.indicator_of_notMem hr]
        symm
        refine le_antisymm (iSup_le fun n => ?_) zero_le
        have hnot : r ∉ Set.Ioo (0 : ℝ) (n + 1 : ℝ) := fun h => hr h.1
        rw [Set.indicator_of_notMem hnot]
    rw [lintegral_congr hind, lintegral_iSup]
    · refine iSup_le fun n => ?_
      rw [lintegral_indicator measurableSet_Ioo]
      exact hIoo_le n
    · intro n; exact hg1_cont.measurable.ennreal_ofReal.indicator measurableSet_Ioo
    · intro n₁ n₂ hn r
      dsimp only
      by_cases hr : r ∈ Set.Ioo (0 : ℝ) (n₁ + 1 : ℝ)
      · have hr2 : r ∈ Set.Ioo (0 : ℝ) (n₂ + 1 : ℝ) :=
          ⟨hr.1, lt_of_lt_of_le hr.2 (by exact_mod_cast Nat.succ_le_succ hn)⟩
        rw [Set.indicator_of_mem hr, Set.indicator_of_mem hr2]
      · rw [Set.indicator_of_notMem hr]; exact zero_le
  exact ENNReal.mul_lt_top (lt_of_le_of_lt hIoi_le ENNReal.one_lt_top) (measure_lt_top σ _)

lemma poissonConst_pos : 0 < poissonConst := by
  unfold poissonConst
  rw [integral_pos_iff_support_of_nonneg (fun w => by unfold poissonDens; positivity) integrable_poissonDens]
  have hsupp : Function.support poissonDens = Set.univ := by
    ext w; simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact (by unfold poissonDens; positivity : 0 < poissonDens w).ne'
  rw [hsupp]
  exact (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩).trans_le
    (measure_mono (Set.subset_univ _))

/-- **Distributional Poisson Formula:**
    For every `φ ∈ C_c²(Space)` and every `y : Space`,
    `∫ x, laplacian φ x * ‖x - y‖⁻¹ = -poissonConst * φ y`. -/
theorem integral_laplacian_inv_norm_eq {φ : Space → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hφ_supp : HasCompactSupport φ) (y : Space) :
    ∫ x : Space, laplacian φ x * ‖x - y‖⁻¹ = -poissonConst * φ y := by
  -- For each `n : ℕ`, let `ε_n = 1 / (n + 1)` and apply Green's identity to `φ` and `x ↦ regKernel ε_n (x - y)`
  let ε : ℕ → ℝ := fun n => 1 / (n + 1 : ℝ)
  have hε_pos : ∀ n, 0 < ε n := fun n => by positivity
  have hgreen : ∀ n : ℕ,
      ∫ x : Space, laplacian φ x * regKernel (ε n) (x - y) =
      - ∫ w : Space, φ (y + ε n • w) * poissonDens w := by
    intro n
    have hψ : ContDiff ℝ 2 (fun x : Space => regKernel (ε n) (x - y)) :=
      (contDiff_regKernel (hε_pos n)).comp (contDiff_id.sub contDiff_const)
    have hg := integral_laplacian_mul_eq_of_compactSupport hφ hφ_supp hψ
    rw [hg]
    -- Translate `x ↦ x - y` inside `laplacian`
    have hlap_shift : ∀ x : Space,
        laplacian (fun z => regKernel (ε n) (z - y)) x = laplacian (regKernel (ε n)) (x - y) := by
      intro x
      have hpart_shift : ∀ (i : Fin 3) (f : Space → ℝ) (z : Space),
          partialDeriv i (fun u => f (u - y)) z = partialDeriv i f (z - y) := fun i f z => by
        simp only [partialDeriv]
        rw [fderiv_comp_sub y]
      simp only [laplacian]
      refine Finset.sum_congr rfl fun i _ => ?_
      have heq : partialDeriv i (fun u => regKernel (ε n) (u - y)) =
          fun z => partialDeriv i (regKernel (ε n)) (z - y) :=
        funext fun z => hpart_shift i (regKernel (ε n)) z
      rw [heq, hpart_shift]
    simp_rw [hlap_shift, laplacian_regKernel (hε_pos n)]
    -- Substitute `x = y + ε_n • w` (translation + scaling by `ε_n` in `ℝ³`, Jacobian `|ε_n|^3 = ε_n^3`)
    have htrans : ∫ x : Space, φ x * (-3 * ε n ^ 2 / ((‖x - y‖ ^ 2 + ε n ^ 2) ^ 2 * Real.sqrt (‖x - y‖ ^ 2 + ε n ^ 2))) =
        ∫ v : Space, φ (y + v) * (-3 * ε n ^ 2 / ((‖v‖ ^ 2 + ε n ^ 2) ^ 2 * Real.sqrt (‖v‖ ^ 2 + ε n ^ 2))) := by
      rw [← integral_add_left_eq_self _ y]
      refine integral_congr_ae (Eventually.of_forall fun v => by simp)
    rw [htrans]
    have hscale := Measure.integral_comp_smul_of_nonneg (volume : Measure Space)
      (fun v : Space => φ (y + v) * (-3 * ε n ^ 2 / ((‖v‖ ^ 2 + ε n ^ 2) ^ 2 * Real.sqrt (‖v‖ ^ 2 + ε n ^ 2))))
      (ε n) (hR := (hε_pos n).le)
    rw [finrank_euclideanSpace_fin, smul_eq_mul] at hscale
    have hscaled_val : ∫ v : Space, φ (y + v) *
          (-3 * ε n ^ 2 / ((‖v‖ ^ 2 + ε n ^ 2) ^ 2 * Real.sqrt (‖v‖ ^ 2 + ε n ^ 2))) =
        ε n ^ 3 * ∫ w : Space, φ (y + ε n • w) *
          (-3 * ε n ^ 2 / ((‖ε n • w‖ ^ 2 + ε n ^ 2) ^ 2 * Real.sqrt (‖ε n • w‖ ^ 2 + ε n ^ 2))) := by
      have := congrArg (fun r => ε n ^ 3 * r) hscale
      rw [← mul_assoc, mul_inv_cancel₀ (pow_pos (hε_pos n) 3).ne', one_mul] at this
      exact this.symm
    rw [hscaled_val, ← integral_const_mul, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    dsimp only
    have hnorm_smul : ‖ε n • w‖ ^ 2 + ε n ^ 2 = ε n ^ 2 * (‖w‖ ^ 2 + 1) := by
      rw [norm_smul, Real.norm_of_nonneg (hε_pos n).le]; ring
    rw [hnorm_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hε_pos n).le]
    unfold poissonDens
    have h1 : ε n ≠ 0 := (hε_pos n).ne'
    have h2 : ‖w‖ ^ 2 + 1 ≠ 0 := (by positivity : 0 < ‖w‖ ^ 2 + 1).ne'
    have h3 : Real.sqrt (‖w‖ ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [h1, h2, h3]
  -- LHS tends to `∫ x, laplacian φ x * ‖x - y‖⁻¹` by DCT
  obtain ⟨R, hR⟩ := hφ_supp.isBounded.subset_closedBall (0 : Space)
  let R1 : ℝ := max R 0 + 1
  have htsupp_ball : tsupport φ ⊆ Metric.ball (0 : Space) R1 := fun x hx => by
    rw [Metric.mem_ball, dist_zero_right]
    have : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
    linarith [le_max_left R 0]
  obtain ⟨Mlap, _, hMlap⟩ := (isCompact_closedBall (0 : Space) R1).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self (by positivity)⟩ (continuous_laplacian hφ).abs.continuousOn
  let Cl : ℝ := |laplacian φ Mlap|
  have hCl_nn : 0 ≤ Cl := abs_nonneg _
  have hbound_int : Integrable (fun x : Space => (Metric.ball (0 : Space) R1).indicator
      (fun x => Cl * ‖x - y‖⁻¹) x) volume := by
    rw [integrable_indicator_iff Metric.isOpen_ball.measurableSet]
    exact (integrableOn_inv_norm_ball 0 y (by positivity)).const_mul Cl
  have hlhs_tendsto : Tendsto (fun n : ℕ => ∫ x : Space, laplacian φ x * regKernel (ε n) (x - y))
      atTop (𝓝 (∫ x : Space, laplacian φ x * ‖x - y‖⁻¹)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => (Metric.ball (0 : Space) R1).indicator (fun x => Cl * ‖x - y‖⁻¹) x) ?_ hbound_int ?_ ?_
    · intro n
      exact ((continuous_laplacian hφ).mul
        ((contDiff_regKernel (hε_pos n)).continuous.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
    · intro n
      have hne : ∀ᵐ x : Space ∂volume, x ≠ y := by rw [ae_iff]; simp
      filter_upwards [hne] with x hxy
      by_cases hx : x ∈ Metric.ball (0 : Space) R1
      · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_mul]
        have hlap_le : |laplacian φ x| ≤ Cl := hMlap (Metric.ball_subset_closedBall hx)
        have hreg_nn : 0 ≤ regKernel (ε n) (x - y) := by unfold regKernel; positivity
        rw [abs_of_nonneg hreg_nn]
        have hreg_le : regKernel (ε n) (x - y) ≤ ‖x - y‖⁻¹ := by
          unfold regKernel
          apply inv_anti₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
          calc ‖x - y‖ = Real.sqrt (‖x - y‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
            _ ≤ Real.sqrt (‖x - y‖ ^ 2 + ε n ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg (ε n)])
        exact mul_le_mul hlap_le hreg_le hreg_nn hCl_nn
      · rw [Set.indicator_of_notMem hx]
        have hnot : x ∉ tsupport φ := fun h => hx (htsupp_ball h)
        simp [laplacian_eq_zero_of_notMem_tsupport hnot]
    · have hne : ∀ᵐ x : Space ∂volume, x ≠ y := by rw [ae_iff]; simp
      filter_upwards [hne] with x hx
      have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
      have hε_lim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have harg : Tendsto (fun n => ‖x - y‖ ^ 2 + ε n ^ 2) atTop (𝓝 (‖x - y‖ ^ 2)) := by
        simpa using tendsto_const_nhds.add (hε_lim.pow 2)
      have hsqrt : Tendsto (fun n => Real.sqrt (‖x - y‖ ^ 2 + ε n ^ 2)) atTop (𝓝 ‖x - y‖) := by
        simpa [Real.sqrt_sq (norm_nonneg _)] using harg.sqrt
      exact tendsto_const_nhds.mul (hsqrt.inv₀ hpos.ne')
  -- RHS tends to `-poissonConst * φ y` by DCT
  obtain ⟨Mφ, _, hMφ⟩ := (isCompact_closedBall (0 : Space) R1).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self (by positivity)⟩ hφ.continuous.abs.continuousOn
  let Cφ : ℝ := |φ Mφ|
  have hCφ_bd : ∀ z : Space, |φ z| ≤ Cφ := fun z => by
    by_cases hz : z ∈ Metric.closedBall (0 : Space) R1
    · exact hMφ hz
    · have hnot : z ∉ tsupport φ := fun h => hz (Metric.ball_subset_closedBall (htsupp_ball h))
      rw [image_eq_zero_of_notMem_tsupport hnot, abs_zero]
      exact abs_nonneg _
  have hrhs_tendsto : Tendsto (fun n : ℕ => - ∫ w : Space, φ (y + ε n • w) * poissonDens w)
      atTop (𝓝 (-poissonConst * φ y)) := by
    have hlim_int : Tendsto (fun n : ℕ => ∫ w : Space, φ (y + ε n • w) * poissonDens w)
        atTop (𝓝 (∫ w : Space, φ y * poissonDens w)) := by
      refine tendsto_integral_of_dominated_convergence (fun w => Cφ * poissonDens w) ?_
        (integrable_poissonDens.const_mul Cφ) ?_ ?_
      · intro n
        exact ((hφ.continuous.comp (continuous_const.add (continuous_id.const_smul (ε n)))).mul
          continuous_poissonDens).aestronglyMeasurable
      · intro n
        exact Eventually.of_forall fun w => by
          have hd_nn : 0 ≤ poissonDens w := by unfold poissonDens; positivity
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hd_nn]
          exact mul_le_mul_of_nonneg_right (hCφ_bd _) hd_nn
      · exact Eventually.of_forall fun w => by
          have hε_lim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
          have harg : Tendsto (fun n => y + ε n • w) atTop (𝓝 y) := by
            simpa using tendsto_const_nhds.add (hε_lim.smul_const w)
          exact (hφ.continuous.continuousAt.tendsto.comp harg).mul tendsto_const_nhds
    have heq_target : -(∫ w : Space, φ y * poissonDens w) = -poissonConst * φ y := by
      rw [integral_const_mul]; unfold poissonConst; ring
    rw [← heq_target]
    exact hlim_int.neg
  have hsame : (fun n : ℕ => ∫ x : Space, laplacian φ x * regKernel (ε n) (x - y)) =
      (fun n : ℕ => - ∫ w : Space, φ (y + ε n • w) * poissonDens w) := funext hgreen
  rw [hsame] at hlhs_tendsto
  exact tendsto_nhds_unique hlhs_tendsto hrhs_tendsto

end PoissonFormula

section MeasureUniqueness

/-- Joint integrability + Fubini connecting `∫ φ dμ` to `∫ (Δ φ) * rpot μ` for any finite measure `μ`
    and any `φ ∈ C_c²(Space)`. -/
lemma integral_laplacian_mul_rpot_eq {μ : Measure Space} [IsFiniteMeasure μ]
    {φ : Space → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ_supp : HasCompactSupport φ) :
    ∫ x : Space, laplacian φ x * rpot μ x = -poissonConst * ∫ y : Space, φ y ∂μ := by
  obtain ⟨R, hR⟩ := hφ_supp.isBounded.subset_closedBall (0 : Space)
  let R1 : ℝ := max R 0 + 1
  have hR1_pos : 0 < R1 := by positivity
  have htsupp_ball : tsupport φ ⊆ Metric.ball (0 : Space) R1 := fun x hx => by
    rw [Metric.mem_ball, dist_zero_right]
    have : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
    linarith [le_max_left R 0]
  obtain ⟨Mlap, _, hMlap⟩ := (isCompact_closedBall (0 : Space) R1).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self hR1_pos.le⟩ (continuous_laplacian hφ).abs.continuousOn
  let Cl : ℝ := |laplacian φ Mlap|
  have hCl_nn : 0 ≤ Cl := abs_nonneg _
  -- Joint integrability of `(x, y) ↦ laplacian φ x * ‖x - y‖⁻¹` w.r.t. `volume.prod μ`
  have hjoint : Integrable (fun p : Space × Space => laplacian φ p.1 * ‖p.1 - p.2‖⁻¹) (volume.prod μ) := by
    have hmeas : AEStronglyMeasurable (fun p : Space × Space => laplacian φ p.1 * ‖p.1 - p.2‖⁻¹) (volume.prod μ) :=
      (((continuous_laplacian hφ).comp continuous_fst).measurable.mul
        ((continuous_fst.sub continuous_snd).norm.measurable.inv)).aestronglyMeasurable
    refine ⟨hmeas, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm _ hmeas.enorm]
    have hbound_y : ∀ y : Space,
        ∫⁻ x : Space, ‖laplacian φ x * ‖x - y‖⁻¹‖ₑ ∂volume ≤
          ENNReal.ofReal Cl * volume (Metric.ball (0 : Space) R1) * ENNReal.ofReal (3 / (2 * R1)) := by
      intro y
      have hpt : ∀ x : Space, ‖laplacian φ x * ‖x - y‖⁻¹‖ₑ ≤
          ENNReal.ofReal Cl * (Metric.ball (0 : Space) R1).indicator (fun x => newtonKernel x y) x := fun x => by
        by_cases hx : x ∈ Metric.ball (0 : Space) R1
        · rw [Set.indicator_of_mem hx, Real.enorm_eq_ofReal_abs, abs_mul,
            abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
            ENNReal.ofReal_mul (abs_nonneg _)]
          have h1 : ENNReal.ofReal |laplacian φ x| ≤ ENNReal.ofReal Cl :=
            ENNReal.ofReal_le_ofReal (hMlap (Metric.ball_subset_closedBall hx))
          have h2 : ENNReal.ofReal ‖x - y‖⁻¹ ≤ newtonKernel x y := by
            by_cases hxy : x = y
            · subst hxy; simp [newtonKernel_self]
            · rw [newtonKernel_eq_ofReal_inv hxy]
          exact mul_le_mul' h1 h2
        · have hnot : x ∉ tsupport φ := fun h => hx (htsupp_ball h)
          simp [laplacian_eq_zero_of_notMem_tsupport hnot]
      calc ∫⁻ x : Space, ‖laplacian φ x * ‖x - y‖⁻¹‖ₑ ∂volume
          ≤ ∫⁻ x : Space, ENNReal.ofReal Cl *
              (Metric.ball (0 : Space) R1).indicator (fun x => newtonKernel x y) x ∂volume :=
            lintegral_mono hpt
        _ = ENNReal.ofReal Cl * ∫⁻ x in Metric.ball (0 : Space) R1, newtonKernel x y ∂volume := by
            have hmeas_l : Measurable (fun x : Space => newtonKernel x y) :=
              ((continuous_id.sub continuous_const).norm.measurable.ennreal_ofReal).inv
            rw [lintegral_const_mul _ (hmeas_l.indicator Metric.isOpen_ball.measurableSet),
              lintegral_indicator Metric.isOpen_ball.measurableSet]
        _ ≤ ENNReal.ofReal Cl * (volume (Metric.ball (0 : Space) R1) * ENNReal.ofReal (3 / (2 * R1))) := by
            refine mul_le_mul' le_rfl ?_
            have havg := ballAvg_newtonKernel_le_const (0 : Space) y hR1_pos
            have hvol_ne : volume (Metric.ball (0 : Space) R1) ≠ ⊤ := (measure_ball_lt_top (x := 0) (r := R1)).ne
            have hvol_pos : volume (Metric.ball (0 : Space) R1) ≠ 0 := (Metric.measure_ball_pos volume 0 hR1_pos).ne'
            calc ∫⁻ x in Metric.ball (0 : Space) R1, newtonKernel x y
                = volume (Metric.ball (0 : Space) R1) *
                    ((volume (Metric.ball (0 : Space) R1))⁻¹ * ∫⁻ x in Metric.ball (0 : Space) R1, newtonKernel x y) := by
                  rw [← mul_assoc, ENNReal.mul_inv_cancel hvol_pos hvol_ne, one_mul]
              _ ≤ volume (Metric.ball (0 : Space) R1) * ENNReal.ofReal (3 / (2 * R1)) :=
                  mul_le_mul' le_rfl havg
        _ = ENNReal.ofReal Cl * volume (Metric.ball (0 : Space) R1) * ENNReal.ofReal (3 / (2 * R1)) := by
            rw [mul_assoc]
    calc ∫⁻ y : Space, (∫⁻ x : Space, ‖laplacian φ x * ‖x - y‖⁻¹‖ₑ ∂volume) ∂μ
        ≤ ∫⁻ _ : Space, (ENNReal.ofReal Cl * volume (Metric.ball (0 : Space) R1) * ENNReal.ofReal (3 / (2 * R1))) ∂μ :=
          lintegral_mono hbound_y
      _ = ENNReal.ofReal Cl * volume (Metric.ball (0 : Space) R1) * ENNReal.ofReal (3 / (2 * R1)) * μ Set.univ :=
          lintegral_const _
      _ < ⊤ := ENNReal.mul_lt_top
          (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_ball_lt_top (x := 0) (r := R1)))
            ENNReal.ofReal_lt_top) (measure_lt_top μ _)
  -- Apply Fubini (`integral_integral_swap`) + `integral_laplacian_inv_norm_eq`!
  have h1 : ∫ x : Space, laplacian φ x * rpot μ x =
      ∫ x : Space, (∫ y : Space, laplacian φ x * ‖x - y‖⁻¹ ∂μ) ∂volume := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [rpot]; rw [← integral_const_mul]
  rw [h1, integral_integral_swap hjoint]
  have h2 : ∀ y : Space, ∫ x : Space, laplacian φ x * ‖x - y‖⁻¹ = -poissonConst * φ y :=
    fun y => integral_laplacian_inv_norm_eq hφ hφ_supp y
  simp_rw [h2, integral_const_mul]

/-- If `μ` is a finite measure whose potential `rpot μ` equals a constant `c` on an open set `Ω`,
    then `μ Ω = 0`. -/
theorem measure_zero_of_rpot_eq_const_on_open {μ : Measure Space} [IsFiniteMeasure μ]
    {Ω : Set Space} (hΩ : IsOpen Ω) {c : ℝ} (heq : ∀ x ∈ Ω, rpot μ x = c) :
    μ Ω = 0 := by
  -- Every `x ∈ Ω` has an open ball `B(x, r) ⊆ Ω` with `μ (B(x, r)) = 0`
  have hloc : ∀ x ∈ Ω, ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ Ω ∧ μ (Metric.ball x r) = 0 := by
    intro x hx
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hΩ x hx
    let φ : ContDiffBump x := ⟨δ / 4, δ / 2, by linarith, by linarith⟩
    have hφ_c2 : ContDiff ℝ 2 (φ : Space → ℝ) := (φ.contDiff (n := (⊤ : ℕ∞))).of_le (WithTop.coe_le_coe.mpr le_top)
    have hφ_supp : HasCompactSupport (φ : Space → ℝ) := φ.hasCompactSupport
    have htsupp_sub : tsupport (φ : Space → ℝ) ⊆ Ω := by
      have hcl : tsupport (φ : Space → ℝ) ⊆ Metric.closedBall x (δ / 2) := by
        rw [tsupport, φ.support_eq]
        exact closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
      exact hcl.trans fun y hy => hδ_sub (by
        rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hy; linarith)
    have hpois := integral_laplacian_mul_rpot_eq (μ := μ) hφ_c2 hφ_supp
    have hlhs : ∫ y : Space, laplacian (φ : Space → ℝ) y * rpot μ y = 0 := by
      have hcongr : ∀ y : Space, laplacian (φ : Space → ℝ) y * rpot μ y =
          c * laplacian (φ : Space → ℝ) y := fun y => by
        by_cases hy : y ∈ tsupport (φ : Space → ℝ)
        · rw [heq y (htsupp_sub hy), mul_comm]
        · rw [laplacian_eq_zero_of_notMem_tsupport hy, zero_mul, mul_zero]
      simp_rw [hcongr, integral_const_mul, integral_laplacian_eq_zero hφ_c2 hφ_supp, mul_zero]
    rw [hlhs] at hpois
    have hint0 : ∫ y : Space, (φ : Space → ℝ) y ∂μ = 0 := by
      have hne : -poissonConst ≠ 0 := neg_ne_zero.mpr poissonConst_pos.ne'
      exact (mul_eq_zero.mp hpois.symm).resolve_left hne
    have hφ_int : Integrable (φ : Space → ℝ) μ :=
      φ.continuous.integrable_of_hasCompactSupport hφ_supp
    have hball_le : (μ (Metric.ball x (δ / 4))).toReal ≤ ∫ y : Space, (φ : Space → ℝ) y ∂μ := by
      have hind_le : ∀ y : Space, (Metric.ball x (δ / 4)).indicator (fun _ => (1 : ℝ)) y ≤ (φ : Space → ℝ) y := fun y => by
        by_cases hy : y ∈ Metric.ball x (δ / 4)
        · rw [Set.indicator_of_mem hy, φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)]
        · rw [Set.indicator_of_notMem hy]; exact φ.nonneg
      calc (μ (Metric.ball x (δ / 4))).toReal
          = ∫ y : Space, (Metric.ball x (δ / 4)).indicator (fun _ => (1 : ℝ)) y ∂μ := by
            rw [integral_indicator Metric.isOpen_ball.measurableSet, setIntegral_const, smul_eq_mul, mul_one]; rfl
        _ ≤ ∫ y : Space, (φ : Space → ℝ) y ∂μ :=
            integral_mono ((integrable_const (1 : ℝ)).indicator Metric.isOpen_ball.measurableSet) hφ_int hind_le
    rw [hint0] at hball_le
    have hball_zero : μ (Metric.ball x (δ / 4)) = 0 := by
      have h0 : (μ (Metric.ball x (δ / 4))).toReal = 0 := le_antisymm hball_le ENNReal.toReal_nonneg
      exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (measure_ne_top μ _)
    exact ⟨δ / 4, by linarith, fun y hy => hδ_sub (by rw [Metric.mem_ball] at hy ⊢; linarith), hball_zero⟩
  -- Cover open `Ω` by countably many of these zero-measure balls (second-countable space!)
  choose r hr_pos hr_sub hr_zero using hloc
  have hcover : Ω = ⋃ x : Ω, Metric.ball x.1 (r x.1 x.2) := by
    ext y; constructor
    · intro hy; exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hr_pos y hy)⟩
    · intro hy; rcases Set.mem_iUnion.mp hy with ⟨⟨x, hx⟩, hxy⟩; exact hr_sub x hx hxy
  obtain ⟨T, hT_count, hT_cov⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : Ω => Metric.ball x.1 (r x.1 x.2)) (fun _ => Metric.isOpen_ball)
  rw [hcover, ← hT_cov]
  exact measure_biUnion_null_iff hT_count |>.mpr fun x _ => hr_zero x.1 x.2

/-- If `μ` is a finite measure whose potential `rpot μ` equals `q * ‖x - z‖⁻¹` on an open set `Ω`
    with `z ∉ Ω`, then `μ Ω = 0`. -/
theorem measure_zero_of_rpot_eq_point_on_open {μ : Measure Space} [IsFiniteMeasure μ]
    {Ω : Set Space} (hΩ : IsOpen Ω) {q : ℝ} {z : Space} (hz : z ∉ Ω)
    (heq : ∀ x ∈ Ω, rpot μ x = q * ‖x - z‖⁻¹) :
    μ Ω = 0 := by
  have hloc : ∀ x ∈ Ω, ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ Ω ∧ μ (Metric.ball x r) = 0 := by
    intro x hx
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hΩ x hx
    let φ : ContDiffBump x := ⟨δ / 4, δ / 2, by linarith, by linarith⟩
    have hφ_c2 : ContDiff ℝ 2 (φ : Space → ℝ) := (φ.contDiff (n := (⊤ : ℕ∞))).of_le (WithTop.coe_le_coe.mpr le_top)
    have hφ_supp : HasCompactSupport (φ : Space → ℝ) := φ.hasCompactSupport
    have htsupp_sub : tsupport (φ : Space → ℝ) ⊆ Ω := by
      have hcl : tsupport (φ : Space → ℝ) ⊆ Metric.closedBall x (δ / 2) := by
        rw [tsupport, φ.support_eq]
        exact closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
      exact hcl.trans fun y hy => hδ_sub (by
        rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hy; linarith)
    have hpois := integral_laplacian_mul_rpot_eq (μ := μ) hφ_c2 hφ_supp
    have hlhs : ∫ y : Space, laplacian (φ : Space → ℝ) y * rpot μ y = 0 := by
      have hcongr : ∀ y : Space, laplacian (φ : Space → ℝ) y * rpot μ y =
          q * (laplacian (φ : Space → ℝ) y * ‖y - z‖⁻¹) := fun y => by
        by_cases hy : y ∈ tsupport (φ : Space → ℝ)
        · rw [heq y (htsupp_sub hy)]; ring
        · rw [laplacian_eq_zero_of_notMem_tsupport hy, zero_mul, zero_mul, mul_zero]
      simp_rw [hcongr, integral_const_mul, integral_laplacian_inv_norm_eq hφ_c2 hφ_supp z]
      have hz_not : z ∉ tsupport (φ : Space → ℝ) := fun h => hz (htsupp_sub h)
      rw [image_eq_zero_of_notMem_tsupport hz_not, mul_zero, mul_zero]
    rw [hlhs] at hpois
    have hint0 : ∫ y : Space, (φ : Space → ℝ) y ∂μ = 0 := by
      have hne : -poissonConst ≠ 0 := neg_ne_zero.mpr poissonConst_pos.ne'
      exact (mul_eq_zero.mp hpois.symm).resolve_left hne
    have hφ_int : Integrable (φ : Space → ℝ) μ :=
      φ.continuous.integrable_of_hasCompactSupport hφ_supp
    have hball_le : (μ (Metric.ball x (δ / 4))).toReal ≤ ∫ y : Space, (φ : Space → ℝ) y ∂μ := by
      have hind_le : ∀ y : Space, (Metric.ball x (δ / 4)).indicator (fun _ => (1 : ℝ)) y ≤ (φ : Space → ℝ) y := fun y => by
        by_cases hy : y ∈ Metric.ball x (δ / 4)
        · rw [Set.indicator_of_mem hy, φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)]
        · rw [Set.indicator_of_notMem hy]; exact φ.nonneg
      calc (μ (Metric.ball x (δ / 4))).toReal
          = ∫ y : Space, (Metric.ball x (δ / 4)).indicator (fun _ => (1 : ℝ)) y ∂μ := by
            rw [integral_indicator Metric.isOpen_ball.measurableSet, setIntegral_const, smul_eq_mul, mul_one]; rfl
        _ ≤ ∫ y : Space, (φ : Space → ℝ) y ∂μ :=
            integral_mono ((integrable_const (1 : ℝ)).indicator Metric.isOpen_ball.measurableSet) hφ_int hind_le
    rw [hint0] at hball_le
    have hball_zero : μ (Metric.ball x (δ / 4)) = 0 := by
      have h0 : (μ (Metric.ball x (δ / 4))).toReal = 0 := le_antisymm hball_le ENNReal.toReal_nonneg
      exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (measure_ne_top μ _)
    exact ⟨δ / 4, by linarith, fun y hy => hδ_sub (by rw [Metric.mem_ball] at hy ⊢; linarith), hball_zero⟩
  choose r hr_pos hr_sub hr_zero using hloc
  have hcover : Ω = ⋃ x : Ω, Metric.ball x.1 (r x.1 x.2) := by
    ext y; constructor
    · intro hy; exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hr_pos y hy)⟩
    · intro hy; rcases Set.mem_iUnion.mp hy with ⟨⟨x, hx⟩, hxy⟩; exact hr_sub x hx hxy
  obtain ⟨T, hT_count, hT_cov⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : Ω => Metric.ball x.1 (r x.1 x.2)) (fun _ => Metric.isOpen_ball)
  rw [hcover, ← hT_cov]
  exact measure_biUnion_null_iff hT_count |>.mpr fun x _ => hr_zero x.1 x.2

/-- **Uniqueness of Measures from Newtonian Potentials:**
    If two finite Borel measures `μ₁, μ₂` on `Space = ℝ³` have `rpot μ₁ =ᵐ[volume] rpot μ₂`,
    then `μ₁ = μ₂`! -/
theorem measure_eq_of_rpot_ae_eq {μ₁ μ₂ : Measure Space} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (hae : rpot μ₁ =ᵐ[volume] rpot μ₂) : μ₁ = μ₂ := by
  -- Step 1: Equal integrals against every `φ ∈ C_c²(Space)`
  have heq_c2 : ∀ (φ : Space → ℝ), ContDiff ℝ 2 φ → HasCompactSupport φ →
      ∫ y : Space, φ y ∂μ₁ = ∫ y : Space, φ y ∂μ₂ := by
    intro φ hφ hφ_supp
    have h1 := integral_laplacian_mul_rpot_eq (μ := μ₁) hφ hφ_supp
    have h2 := integral_laplacian_mul_rpot_eq (μ := μ₂) hφ hφ_supp
    have hsame : ∫ x : Space, laplacian φ x * rpot μ₁ x = ∫ x : Space, laplacian φ x * rpot μ₂ x := by
      refine integral_congr_ae ?_
      filter_upwards [hae] with x hx; rw [hx]
    rw [hsame, h2] at h1
    exact mul_left_cancel₀ (neg_ne_zero.mpr poissonConst_pos.ne') h1.symm
  -- Step 2: Upgrade to every `CompactlySupportedContinuousMap Space ℝ` via `ContDiffBump` mollification + DCT
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
  let b : ℕ → ContDiffBump (0 : Space) := fun n =>
    ⟨1 / (2 * (n + 1 : ℝ)), 1 / (n + 1 : ℝ), by positivity, by
      have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      field_simp [hpos.ne']; linarith⟩
  let φ : ℕ → Space → ℝ := fun n =>
    convolution ((b n).normed volume) (f : Space → ℝ) (ContinuousLinearMap.lsmul ℝ ℝ) volume
  have hφ_c2 : ∀ n, ContDiff ℝ 2 (φ n) := fun n =>
    ((b n).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      ((b n).contDiff_normed (n := (2 : ℕ∞)))
      (f.continuous.locallyIntegrable))
  have hφ_supp : ∀ n, HasCompactSupport (φ n) := fun n =>
    (b n).hasCompactSupport_normed.convolution (ContinuousLinearMap.lsmul ℝ ℝ) f.hasCompactSupport
  -- Uniform bound `|φ n x| ≤ C`
  have hbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Space, |f x| ≤ C := by
    obtain ⟨R, hR⟩ := f.hasCompactSupport.isBounded.subset_closedBall (0 : Space)
    obtain ⟨xm, _, hxm⟩ := (isCompact_closedBall (0 : Space) (max R 0)).exists_isMaxOn
      ⟨0, Metric.mem_closedBall_self (le_max_right R 0)⟩ f.continuous.abs.continuousOn
    refine ⟨|f xm|, abs_nonneg _, fun x => ?_⟩
    by_cases hx : x ∈ Metric.closedBall (0 : Space) (max R 0)
    · exact hxm hx
    · have hnot : x ∉ tsupport (f : Space → ℝ) := fun h => hx (Metric.closedBall_subset_closedBall (le_max_left R 0) (hR h))
      rw [image_eq_zero_of_notMem_tsupport hnot, abs_zero]; exact abs_nonneg _
  obtain ⟨C, hC_nn, hC_bd⟩ := hbdd
  have hφ_bd : ∀ n x, ‖φ n x‖ ≤ C := fun n x => by
    rw [Real.norm_eq_abs]
    change |∫ t : Space, (b n).normed volume t * f (x - t)| ≤ C
    have hint_b : Integrable (fun t : Space => (b n).normed volume t) volume :=
      ((b n).contDiff_normed (n := (0 : ℕ∞))).continuous.integrable_of_hasCompactSupport
        (b n).hasCompactSupport_normed
    have hint_prod : Integrable (fun t : Space => (b n).normed volume t * f (x - t)) volume := by
      refine Integrable.mono' (hint_b.const_mul C) ?_ ?_
      · exact (((b n).contDiff_normed (n := (0 : ℕ∞))).continuous.mul
          (f.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
      · exact Eventually.of_forall fun t => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((b n).nonneg_normed t), mul_comm]
          exact mul_le_mul_of_nonneg_right (hC_bd _) ((b n).nonneg_normed t)
    calc |∫ t : Space, (b n).normed volume t * f (x - t)|
        ≤ ∫ t : Space, |(b n).normed volume t * f (x - t)| := abs_integral_le_integral_abs
      _ ≤ ∫ t : Space, C * (b n).normed volume t := by
          refine integral_mono hint_prod.abs (hint_b.const_mul C) fun t => ?_
          rw [abs_mul, abs_of_nonneg ((b n).nonneg_normed t), mul_comm]
          exact mul_le_mul_of_nonneg_right (hC_bd _) ((b n).nonneg_normed t)
      _ = C * ∫ t : Space, (b n).normed volume t := integral_const_mul _ _
      _ = C := by rw [(b n).integral_normed, mul_one]
  -- Pointwise convergence `φ n x → f x` via `ContDiffBump.convolution_tendsto_right`
  have hφ_lim : ∀ x : Space, Tendsto (fun n => φ n x) atTop (𝓝 (f x)) := fun x => by
    have hrOut : Tendsto (fun n : ℕ => (b n).rOut) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact ContDiffBump.convolution_tendsto_right (μ := volume) (φ := b) (g := fun _ => (f : Space → ℝ))
      (k := fun _ => x) hrOut
      (Eventually.of_forall fun _ => f.continuous.aestronglyMeasurable)
      (f.continuous.continuousAt.tendsto.comp tendsto_snd)
      tendsto_const_nhds
  -- Pass to the limit by DCT under `μ₁` and `μ₂`
  have hlim1 : Tendsto (fun n => ∫ y : Space, φ n y ∂μ₁) atTop (𝓝 (∫ y : Space, f y ∂μ₁)) :=
    tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (hφ_c2 n).continuous.aestronglyMeasurable) (integrable_const C)
      (fun n => Eventually.of_forall (hφ_bd n)) (Eventually.of_forall hφ_lim)
  have hlim2 : Tendsto (fun n => ∫ y : Space, φ n y ∂μ₂) atTop (𝓝 (∫ y : Space, f y ∂μ₂)) :=
    tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (hφ_c2 n).continuous.aestronglyMeasurable) (integrable_const C)
      (fun n => Eventually.of_forall (hφ_bd n)) (Eventually.of_forall hφ_lim)
  have hsame : (fun n => ∫ y : Space, φ n y ∂μ₁) = (fun n => ∫ y : Space, φ n y ∂μ₂) :=
    funext fun n => heq_c2 (φ n) (hφ_c2 n) (hφ_supp n)
  rw [hsame] at hlim1
  exact tendsto_nhds_unique hlim1 hlim2

end MeasureUniqueness

section KelvinBoundarySqueeze

/-- **Apollonius Sphere Reflection Identity:**
    If `‖x - a‖ = r` and `z* = a + (r² / ‖z - a‖²) • (z - a)` (`0 < r < ‖z - a‖`), then
    `‖x - z*‖ = (r / ‖z - a‖) * ‖x - z‖`. -/
lemma apollonius_norm_eq {a z x : Space} {r : ℝ} (hr : 0 < r) (hz : a ≠ z) (hx : ‖x - a‖ = r) :
    ‖x - (a + (r ^ 2 / ‖z - a‖ ^ 2) • (z - a))‖ = (r / ‖z - a‖) * ‖x - z‖ := by
  have hd_pos : 0 < ‖z - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz.symm)
  set d : ℝ := ‖z - a‖
  set t : ℝ := r ^ 2 / d ^ 2
  have hsq : ‖x - (a + t • (z - a))‖ ^ 2 = ((r / d) * ‖x - z‖) ^ 2 := by
    have h1 : x - (a + t • (z - a)) = (x - a) - t • (z - a) := by abel
    have h2 : x - z = (x - a) - (z - a) := by abel
    rw [h1, h2, mul_pow]
    have hlhs : ‖(x - a) - t • (z - a)‖ ^ 2 =
        ‖x - a‖ ^ 2 - 2 * inner ℝ (x - a) (t • (z - a)) + ‖t • (z - a)‖ ^ 2 :=
      norm_sub_sq_real (x - a) (t • (z - a))
    have hrhs : ‖(x - a) - (z - a)‖ ^ 2 =
        ‖x - a‖ ^ 2 - 2 * inner ℝ (x - a) (z - a) + ‖z - a‖ ^ 2 :=
      norm_sub_sq_real (x - a) (z - a)
    rw [hlhs, hrhs, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ t), real_inner_smul_right, hx]
    have hd_eq : ‖z - a‖ = d := rfl
    rw [hd_eq]
    simp only [t]
    field_simp [hd_pos.ne']
    ring
  have hnn1 : 0 ≤ ‖x - (a + t • (z - a))‖ := norm_nonneg _
  have hnn2 : 0 ≤ (r / d) * ‖x - z‖ := by positivity
  nlinarith

/-- **Kelvin Boundary Squeeze (Constant Potential):**
    If `μ` is finite, `pot μ ≤ ofReal c` everywhere (`0 < c`), `pot μ = ofReal c` on `Metric.ball a r`,
    and `‖p - a‖ = r` (`0 < r`), then `pot μ p = ENNReal.ofReal c`. -/
theorem boundary_squeeze_const {μ : Measure Space} [IsFiniteMeasure μ]
    {a p : Space} {r c : ℝ} (hr : 0 < r) (hc : 0 < c) (hpa : ‖p - a‖ = r)
    (hle : ∀ x : Space, pot μ x ≤ ENNReal.ofReal c)
    (heq : ∀ x ∈ Metric.ball a r, pot μ x = ENNReal.ofReal c) :
    pot μ p = ENNReal.ofReal c := by
  have hfin : ∀ x : Space, pot μ x < ⊤ := fun x => lt_of_le_of_lt (hle x) ENNReal.ofReal_lt_top
  apply le_antisymm (hle p)
  -- For every `r' ∈ (0, r)`, show `c * r' / r ≤ rpot μ p` via `superharmonic_min_principle` on `(closedBall a r')ᶜ`
  have hbound : ∀ r' : ℝ, 0 < r' → r' < r → c * r' / r ≤ rpot μ p := by
    intro r' hr' hr'lt
    let U : Set Space := (Metric.closedBall a r')ᶜ
    have hU_open : IsOpen U := Metric.isClosed_closedBall.isOpen_compl
    let u : Space → ℝ := fun x => rpot μ x - c * r' * ‖x - a‖⁻¹
    have hcont_k : ContinuousOn (fun x : Space => c * r' * ‖x - a‖⁻¹) U := by
      intro x hx
      have hne : ‖x - a‖ ≠ 0 := by
        have hgt : r' < ‖x - a‖ := by simpa [U, Metric.mem_closedBall, dist_eq_norm] using hx
        linarith
      exact (continuous_const.continuousAt.mul
        ((continuous_id.sub continuous_const).norm.continuousAt.inv₀ hne)).continuousWithinAt
    have hu_lsc : LowerSemicontinuousOn u U := by
      intro x hx y hy
      have hux : u x = rpot μ x - c * r' * ‖x - a‖⁻¹ := rfl
      have h1 : ∀ᶠ z in 𝓝[U] x, rpot μ x - (u x - y) / 2 < rpot μ z :=
        (lowerSemicontinuous_rpot_of_finite hfin x (rpot μ x - (u x - y) / 2) (by linarith)).filter_mono nhdsWithin_le_nhds
      have h2 : ∀ᶠ z in 𝓝[U] x, c * r' * ‖z - a‖⁻¹ < c * r' * ‖x - a‖⁻¹ + (u x - y) / 2 :=
        (hcont_k x hx).eventually (isOpen_Iio.mem_nhds
          (show c * r' * ‖x - a‖⁻¹ < c * r' * ‖x - a‖⁻¹ + (u x - y) / 2 by linarith))
      filter_upwards [h1, h2] with z hz1 hz2
      change y < rpot μ z - c * r' * ‖z - a‖⁻¹
      linarith
    have hu_mean : ∀ x ∈ U, ∀ R > 0, Metric.closedBall x R ⊆ U →
        IntegrableOn u (Metric.ball x R) volume ∧
        (volume (Metric.ball x R)).toReal⁻¹ * ∫ y in Metric.ball x R, u y ≤ u x := by
      intro x hx R hR hcb
      have hxa : R ≤ ‖x - a‖ := by
        by_contra hlt; push Not at hlt
        have ha_mem : a ∈ Metric.closedBall x R := by
          rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]; linarith
        exact hcb ha_mem (Metric.mem_closedBall_self hr'.le)
      have hint1 := integrableOn_rpot_ball μ x hR
      have hint2 := (integrableOn_inv_norm_ball x a hR).const_mul (c * r')
      refine ⟨hint1.sub hint2, ?_⟩
      rw [integral_sub hint1 hint2, integral_const_mul, mul_sub,
        show (volume (Metric.ball x R)).toReal⁻¹ * (c * r' * ∫ y in Metric.ball x R, ‖y - a‖⁻¹) =
            c * r' * ((volume (Metric.ball x R)).toReal⁻¹ * ∫ y in Metric.ball x R, ‖y - a‖⁻¹) by ring,
        ballAvg_inv_norm_eq x a hR hxa]
      have havg1 := ballAvg_rpot_le μ hR (hfin x)
      change ((volume (Metric.ball x R)).toReal⁻¹ * ∫ y in Metric.ball x R, rpot μ y) - c * r' * ‖x - a‖⁻¹ ≤
        rpot μ x - c * r' * ‖x - a‖⁻¹
      linarith
    have hu_sub : ∀ ε < 0, IsCompact {x ∈ U | u x ≤ ε} := by
      intro ε hε
      refine isCompact_sublevel_of_bdry_and_infty hU_open hu_lsc ?_ ?_
      · -- Near infinity: `rpot μ ≥ 0` and `c * r' / ‖x - a‖ → 0`
        let R₁ : ℝ := ‖a‖ + (c * r' + 1) / (-ε)
        refine ⟨R₁, fun x _ hxn => ?_⟩
        have hxa : (c * r' + 1) / (-ε) < ‖x - a‖ := by
          have htri : ‖x‖ ≤ ‖x - a‖ + ‖a‖ := by simpa [sub_add_cancel] using norm_add_le (x - a) a
          change ‖a‖ + (c * r' + 1) / (-ε) < ‖x‖ at hxn
          linarith
        have hpos_xa : 0 < ‖x - a‖ := lt_of_lt_of_le (div_pos (by positivity) (by linarith)) hxa.le
        have hinv : c * r' * ‖x - a‖⁻¹ < -ε := by
          rw [← div_eq_mul_inv, div_lt_iff₀ hpos_xa]
          have hmul : c * r' + 1 < (-ε) * ‖x - a‖ := by
            have := (div_lt_iff₀ (by linarith : 0 < -ε)).mp hxa
            linarith
          linarith
        change ε < rpot μ x - c * r' * ‖x - a‖⁻¹
        linarith [rpot_nonneg μ x]
      · -- Near `frontier U ⊆ sphere a r' ⊆ ball a r`: `rpot μ` is lsc with value `c` at `q`, and `k` is continuous with value `c`!
        intro q hq
        have hq_dist : ‖q - a‖ = r' := by
          have hcl : q ∈ Metric.closedBall a r' := by
            by_contra hnot; exact hq.2 (hU_open.interior_eq.symm ▸ hnot)
          have hge : r' ≤ ‖q - a‖ := by
            by_contra hlt; push Not at hlt
            have hq_mem : q ∈ Metric.ball a r' := by simpa [Metric.mem_ball, dist_eq_norm] using hlt
            rcases mem_closure_iff.mp hq.1 (Metric.ball a r') Metric.isOpen_ball hq_mem with ⟨y, hyB, hyU⟩
            exact hyU (Metric.ball_subset_closedBall hyB)
          exact le_antisymm (by simpa [Metric.mem_closedBall, dist_eq_norm] using hcl) hge
        have hq_ball : q ∈ Metric.ball a r := by
          rw [Metric.mem_ball, dist_eq_norm, hq_dist]; exact hr'lt
        have hrpot_q : rpot μ q = c := by
          have h1 := heq q hq_ball
          rw [pot_eq_ofReal_rpot_of_lt_top (hfin q)] at h1
          exact (ENNReal.ofReal_eq_ofReal_iff (rpot_nonneg μ q) hc.le).mp h1
        have hlow_pot : ∀ᶠ x in 𝓝 q, c + ε / 2 < rpot μ x :=
          lowerSemicontinuous_rpot_of_finite hfin q (c + ε / 2) (by linarith)
        have hk_cont : ContinuousAt (fun x : Space => c * r' * ‖x - a‖⁻¹) q :=
          continuous_const.continuousAt.mul ((continuous_id.sub continuous_const).norm.continuousAt.inv₀
            (by change ‖q - a‖ ≠ 0; rw [hq_dist]; exact hr'.ne'))
        have hk_val : c * r' * ‖q - a‖⁻¹ = c := by rw [hq_dist]; field_simp [hr'.ne']
        have hup_k : ∀ᶠ x in 𝓝 q, c * r' * ‖x - a‖⁻¹ < c - ε / 2 :=
          hk_cont.eventually (isOpen_Iio.mem_nhds (show c * r' * ‖q - a‖⁻¹ < c - ε / 2 by rw [hk_val]; linarith))
        filter_upwards [hlow_pot.filter_mono nhdsWithin_le_nhds, hup_k.filter_mono nhdsWithin_le_nhds] with x hx1 hx2
        change ε < rpot μ x - c * r' * ‖x - a‖⁻¹
        linarith
    have hmin := superharmonic_min_principle hU_open hu_lsc hu_mean hu_sub
    have hpU : p ∈ U := by
      simp only [U, Set.mem_compl_iff, Metric.mem_closedBall, dist_eq_norm, hpa, not_le]
      exact hr'lt
    have hge := hmin p hpU
    change 0 ≤ rpot μ p - c * r' * ‖p - a‖⁻¹ at hge
    rw [hpa, ← div_eq_mul_inv] at hge
    linarith
  -- Let `r' ↑ r`
  have hrpot_ge : c ≤ rpot μ p := by
    by_contra hlt; push Not at hlt
    let r' : ℝ := r * (c + rpot μ p) / (2 * c)
    have hr'_pos : 0 < r' := div_pos (mul_pos hr (by linarith [rpot_nonneg μ p])) (by linarith)
    have hr'_lt : r' < r := by
      rw [div_lt_iff₀ (by linarith : 0 < 2 * c)]; nlinarith
    have hb := hbound r' hr'_pos hr'_lt
    have hsimp : c * r' / r = (c + rpot μ p) / 2 := by
      simp only [r']; field_simp [hr.ne', hc.ne']
    linarith
  rw [pot_eq_ofReal_rpot_of_lt_top (hfin p)]
  exact ENNReal.ofReal_le_ofReal hrpot_ge

/-- **Kelvin Boundary Squeeze (Point-Charge Potential, uniform version for `K_n ↗ Ω` as well as `closure Ω`):**
    If `μ` is finite, `pot μ x ≤ ofReal (q * ‖x - z‖⁻¹)` on `{z}ᶜ`, `pot μ z < ⊤` (e.g. `z` outside `supp μ`),
    `0 < r' < r`, `z ∉ closedBall a r`, `‖p - a‖ = r`, and `pot μ x = ofReal (q * ‖x - z‖⁻¹)` on `ball a r'`,
    then `q * (r' / ‖z - a‖) * ‖p - (a + (r'² / ‖z - a‖²) • (z - a))‖⁻¹ ≤ rpot μ p`. -/
lemma kelvin_point_lower_bound {μ : Measure Space} [IsFiniteMeasure μ]
    {a p z : Space} {r r' q : ℝ} (hr' : 0 < r') (hr'r : r' < r) (hq : 0 < q)
    (hpa : ‖p - a‖ = r) (hz_out : r < ‖z - a‖)
    (hfin : ∀ x : Space, pot μ x < ⊤)
    (heq : ∀ x ∈ Metric.closedBall a r', pot μ x = ENNReal.ofReal (q * ‖x - z‖⁻¹)) :
    q * (r' / ‖z - a‖) * ‖p - (a + (r' ^ 2 / ‖z - a‖ ^ 2) • (z - a))‖⁻¹ ≤ rpot μ p := by
  have hd_pos : 0 < ‖z - a‖ := lt_trans (lt_trans hr' hr'r) hz_out
  let zstar : Space := a + (r' ^ 2 / ‖z - a‖ ^ 2) • (z - a)
  have hzstar_in : ‖zstar - a‖ < r' := by
    have hsub : zstar - a = (r' ^ 2 / ‖z - a‖ ^ 2) • (z - a) := by simp [zstar]
    rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hsimp : r' ^ 2 / ‖z - a‖ ^ 2 * ‖z - a‖ = r' * (r' / ‖z - a‖) := by field_simp [hd_pos.ne']
    rw [hsimp]
    have hlt1 : r' / ‖z - a‖ < 1 := (div_lt_one hd_pos).mpr (lt_trans hr'r hz_out)
    nlinarith
  let U : Set Space := (Metric.closedBall a r')ᶜ
  have hU_open : IsOpen U := Metric.isClosed_closedBall.isOpen_compl
  let coeff : ℝ := q * (r' / ‖z - a‖)
  have hcoeff_pos : 0 < coeff := by positivity
  let u : Space → ℝ := fun x => rpot μ x - coeff * ‖x - zstar‖⁻¹
  have hxz_pos : ∀ x : Space, r' ≤ ‖x - a‖ → 0 < ‖x - zstar‖ := fun x hx => by
    have htri : ‖x - a‖ ≤ ‖x - zstar‖ + ‖zstar - a‖ := by
      simpa [sub_eq_add_neg, add_assoc] using norm_add_le (x - zstar) (zstar - a)
    linarith
  have hcont_k : ContinuousOn (fun x : Space => coeff * ‖x - zstar‖⁻¹) U := by
    intro x hx
    have hge : r' ≤ ‖x - a‖ := le_of_lt (by simpa [U, Metric.mem_closedBall, dist_eq_norm] using hx)
    exact (continuous_const.continuousAt.mul ((continuous_id.sub continuous_const).norm.continuousAt.inv₀
      (hxz_pos x hge).ne')).continuousWithinAt
  have hu_lsc : LowerSemicontinuousOn u U := by
    intro x hx y hy
    have hux : u x = rpot μ x - coeff * ‖x - zstar‖⁻¹ := rfl
    have h1 : ∀ᶠ z in 𝓝[U] x, rpot μ x - (u x - y) / 2 < rpot μ z :=
      (lowerSemicontinuous_rpot_of_finite hfin x (rpot μ x - (u x - y) / 2) (by linarith)).filter_mono nhdsWithin_le_nhds
    have h2 : ∀ᶠ z in 𝓝[U] x, coeff * ‖z - zstar‖⁻¹ < coeff * ‖x - zstar‖⁻¹ + (u x - y) / 2 :=
      (hcont_k x hx).eventually (isOpen_Iio.mem_nhds
        (show coeff * ‖x - zstar‖⁻¹ < coeff * ‖x - zstar‖⁻¹ + (u x - y) / 2 by linarith))
    filter_upwards [h1, h2] with z hz1 hz2
    change y < rpot μ z - coeff * ‖z - zstar‖⁻¹
    linarith
  have hu_mean : ∀ x ∈ U, ∀ R > 0, Metric.closedBall x R ⊆ U →
      IntegrableOn u (Metric.ball x R) volume ∧
      (volume (Metric.ball x R)).toReal⁻¹ * ∫ y in Metric.ball x R, u y ≤ u x := by
    intro x hx R hR hcb
    have hxz : R ≤ ‖x - zstar‖ := by
      by_contra hlt; push Not at hlt
      have hz_mem : zstar ∈ Metric.closedBall x R := by
        rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]; linarith
      exact hcb hz_mem (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hzstar_in.le)
    have hint1 := integrableOn_rpot_ball μ x hR
    have hint2 := (integrableOn_inv_norm_ball x zstar hR).const_mul coeff
    refine ⟨hint1.sub hint2, ?_⟩
    rw [integral_sub hint1 hint2, integral_const_mul, mul_sub,
      show (volume (Metric.ball x R)).toReal⁻¹ * (coeff * ∫ y in Metric.ball x R, ‖y - zstar‖⁻¹) =
          coeff * ((volume (Metric.ball x R)).toReal⁻¹ * ∫ y in Metric.ball x R, ‖y - zstar‖⁻¹) by ring,
      ballAvg_inv_norm_eq x zstar hR hxz]
    have havg1 := ballAvg_rpot_le μ hR (hfin x)
    change ((volume (Metric.ball x R)).toReal⁻¹ * ∫ y in Metric.ball x R, rpot μ y) - coeff * ‖x - zstar‖⁻¹ ≤
      rpot μ x - coeff * ‖x - zstar‖⁻¹
    linarith
  have hu_sub : ∀ ε < 0, IsCompact {x ∈ U | u x ≤ ε} := by
    intro ε hε
    refine isCompact_sublevel_of_bdry_and_infty hU_open hu_lsc ?_ ?_
    · let R₁ : ℝ := ‖zstar‖ + (coeff + 1) / (-ε)
      refine ⟨R₁, fun x _ hxn => ?_⟩
      have hxz : (coeff + 1) / (-ε) < ‖x - zstar‖ := by
        have htri : ‖x‖ ≤ ‖x - zstar‖ + ‖zstar‖ := by simpa [sub_add_cancel] using norm_add_le (x - zstar) zstar
        change ‖zstar‖ + (coeff + 1) / (-ε) < ‖x‖ at hxn
        linarith
      have hpos_xz : 0 < ‖x - zstar‖ := lt_of_lt_of_le (div_pos (by positivity) (by linarith)) hxz.le
      have hinv : coeff * ‖x - zstar‖⁻¹ < -ε := by
        rw [← div_eq_mul_inv, div_lt_iff₀ hpos_xz]
        have hmul : coeff + 1 < (-ε) * ‖x - zstar‖ := by
          rwa [div_lt_iff₀ (by linarith : 0 < -ε), mul_comm] at hxz
        linarith
      change ε < rpot μ x - coeff * ‖x - zstar‖⁻¹
      linarith [rpot_nonneg μ x]
    · intro x₀ hx₀
      have hx₀_dist : ‖x₀ - a‖ = r' := by
        have hcl : x₀ ∈ Metric.closedBall a r' := by
          by_contra hnot; exact hx₀.2 (hU_open.interior_eq.symm ▸ hnot)
        have hge : r' ≤ ‖x₀ - a‖ := by
          by_contra hlt; push Not at hlt
          have hq_mem : x₀ ∈ Metric.ball a r' := by simpa [Metric.mem_ball, dist_eq_norm] using hlt
          rcases mem_closure_iff.mp hx₀.1 (Metric.ball a r') Metric.isOpen_ball hq_mem with ⟨y, hyB, hyU⟩
          exact hyU (Metric.ball_subset_closedBall hyB)
        exact le_antisymm (by simpa [Metric.mem_closedBall, dist_eq_norm] using hcl) hge
      have hx₀_cb : x₀ ∈ Metric.closedBall a r' := by
        rw [Metric.mem_closedBall, dist_eq_norm, hx₀_dist]
      have hrpot_x₀ : rpot μ x₀ = q * ‖x₀ - z‖⁻¹ := by
        have h1 := heq x₀ hx₀_cb
        rw [pot_eq_ofReal_rpot_of_lt_top (hfin x₀)] at h1
        exact (ENNReal.ofReal_eq_ofReal_iff (rpot_nonneg μ x₀) (by positivity)).mp h1
      have hapol : ‖x₀ - zstar‖ = (r' / ‖z - a‖) * ‖x₀ - z‖ :=
        apollonius_norm_eq hr' (fun h => by rw [h, sub_self, norm_zero] at hd_pos; exact lt_irrefl 0 hd_pos) hx₀_dist
      have hxz_ne : ‖x₀ - z‖ ≠ 0 := by
        have htri : ‖z - a‖ ≤ ‖z - x₀‖ + ‖x₀ - a‖ := by
          simpa [sub_eq_add_neg, add_assoc] using norm_add_le (z - x₀) (x₀ - a)
        rw [norm_sub_rev z x₀, hx₀_dist] at htri
        linarith
      have hk_val : coeff * ‖x₀ - zstar‖⁻¹ = q * ‖x₀ - z‖⁻¹ := by
        rw [hapol]; simp only [coeff]
        field_simp [hd_pos.ne', hr'.ne', hxz_ne]
      have hlow_pot : ∀ᶠ x in 𝓝 x₀, q * ‖x₀ - z‖⁻¹ + ε / 2 < rpot μ x :=
        lowerSemicontinuous_rpot_of_finite hfin x₀ (q * ‖x₀ - z‖⁻¹ + ε / 2) (by linarith)
      have hk_cont : ContinuousAt (fun x : Space => coeff * ‖x - zstar‖⁻¹) x₀ :=
        continuous_const.continuousAt.mul ((continuous_id.sub continuous_const).norm.continuousAt.inv₀
          (hxz_pos x₀ hx₀_dist.ge).ne')
      have hup_k : ∀ᶠ x in 𝓝 x₀, coeff * ‖x - zstar‖⁻¹ < q * ‖x₀ - z‖⁻¹ - ε / 2 :=
        hk_cont.eventually (isOpen_Iio.mem_nhds (show coeff * ‖x₀ - zstar‖⁻¹ < q * ‖x₀ - z‖⁻¹ - ε / 2 by rw [hk_val]; linarith))
      filter_upwards [hlow_pot.filter_mono nhdsWithin_le_nhds, hup_k.filter_mono nhdsWithin_le_nhds] with x hx1 hx2
      change ε < rpot μ x - coeff * ‖x - zstar‖⁻¹
      linarith
  have hmin := superharmonic_min_principle hU_open hu_lsc hu_mean hu_sub
  have hpU : p ∈ U := by
    simp only [U, Set.mem_compl_iff, Metric.mem_closedBall, dist_eq_norm, hpa, not_le]
    exact hr'r
  have hge := hmin p hpU
  change 0 ≤ rpot μ p - coeff * ‖p - zstar‖⁻¹ at hge
  linarith

/-- Taking `r' ↑ r` in `kelvin_point_lower_bound` yields exact boundary equality `pot μ p = ofReal (q / ‖p - z‖)`. -/
theorem boundary_squeeze_point {μ : Measure Space} [IsFiniteMeasure μ]
    {a p z : Space} {r q : ℝ} (hr : 0 < r) (hq : 0 < q)
    (hpa : ‖p - a‖ = r) (hz_out : r < ‖z - a‖)
    (hfin : ∀ x : Space, pot μ x < ⊤)
    (hle_p : pot μ p ≤ ENNReal.ofReal (q * ‖p - z‖⁻¹))
    (heq : ∀ x ∈ Metric.ball a r, pot μ x = ENNReal.ofReal (q * ‖x - z‖⁻¹)) :
    pot μ p = ENNReal.ofReal (q * ‖p - z‖⁻¹) := by
  apply le_antisymm hle_p
  have hd_pos : 0 < ‖z - a‖ := lt_trans hr hz_out
  let g : ℝ → ℝ := fun r' => q * (r' / ‖z - a‖) * ‖p - (a + (r' ^ 2 / ‖z - a‖ ^ 2) • (z - a))‖⁻¹
  have hpz_pos : 0 < ‖p - z‖ := by
    have htri : ‖z - a‖ ≤ ‖z - p‖ + ‖p - a‖ := by
      simpa [sub_eq_add_neg, add_assoc] using norm_add_le (z - p) (p - a)
    rw [norm_sub_rev z p, hpa] at htri
    linarith
  have hgr_eq : g r = q * ‖p - z‖⁻¹ := by
    simp only [g]
    rw [apollonius_norm_eq hr (fun h => by rw [h, sub_self, norm_zero] at hd_pos; exact lt_irrefl 0 hd_pos) hpa]
    field_simp [hr.ne', hd_pos.ne', hpz_pos.ne']
  have hdenom_pos : 0 < ‖p - (a + (r ^ 2 / ‖z - a‖ ^ 2) • (z - a))‖ := by
    rw [apollonius_norm_eq hr (fun h => by rw [h, sub_self, norm_zero] at hd_pos; exact lt_irrefl 0 hd_pos) hpa]
    positivity
  have hg_cont : ContinuousAt g r := by
    have h1 : ContinuousAt (fun r' : ℝ => q * (r' / ‖z - a‖)) r :=
      (continuous_const.mul (continuous_id.div_const _)).continuousAt
    have h2 : ContinuousAt (fun r' : ℝ => ‖p - (a + (r' ^ 2 / ‖z - a‖ ^ 2) • (z - a))‖) r :=
      (continuous_const.sub (continuous_const.add
        (((continuous_pow 2).div_const _).smul continuous_const))).norm.continuousAt
    exact h1.mul (h2.inv₀ hdenom_pos.ne')
  -- Sequence `r_n = r * (n + 1) / (n + 2) ↑ r`
  let rn : ℕ → ℝ := fun n => r * (n + 1 : ℝ) / (n + 2 : ℝ)
  have hrn_pos : ∀ n, 0 < rn n := fun n => by positivity
  have hrn_lt : ∀ n, rn n < r := fun n => by
    simp only [rn]; rw [div_lt_iff₀ (by positivity)]; nlinarith
  have hrn_lim : Tendsto rn atTop (𝓝 r) := by
    have hrew : rn = fun n : ℕ => r - r * (1 / ((n + 1 : ℕ) + 1 : ℝ)) := funext fun n => by
      simp only [rn, Nat.cast_add, Nat.cast_one]
      have hne : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hne]; ring
    rw [hrew]
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat).comp (tendsto_add_atTop_nat 1)
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul h0)
  have hgn_le : ∀ n, g (rn n) ≤ rpot μ p := fun n =>
    kelvin_point_lower_bound (hrn_pos n) (hrn_lt n) hq hpa hz_out hfin fun x hx =>
      heq x (by rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hx; linarith [hrn_lt n])
  have hrpot_ge : q * ‖p - z‖⁻¹ ≤ rpot μ p := by
    rw [← hgr_eq]
    exact le_of_tendsto (hg_cont.tendsto.comp hrn_lim) (Eventually.of_forall hgn_le)
  rw [pot_eq_ofReal_rpot_of_lt_top (hfin p)]
  exact ENNReal.ofReal_le_ofReal hrpot_ge

end KelvinBoundarySqueeze

end PoissonUniqueness

section Main

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open OMA.S_mo_335325

section Helpers

private lemma zero_toSignedMeasure : (0 : Measure Space).toSignedMeasure = 0 := by
  refine VectorMeasure.ext fun s _ => ?_
  simp

private lemma toJordanDecomposition_toSignedMeasure (μ : Measure Space) [IsFiniteMeasure μ] :
    μ.toSignedMeasure.toJordanDecomposition.posPart = μ ∧
    μ.toSignedMeasure.toJordanDecomposition.negPart = 0 ∧
    μ.toSignedMeasure.totalVariation = μ := by
  let j : JordanDecomposition Space :=
    { posPart := μ
      negPart := 0
      posPart_finite := inferInstance
      negPart_finite := inferInstance
      mutuallySingular := Measure.MutuallySingular.zero_right }
  have hj_eq : μ.toSignedMeasure = j.toSignedMeasure := by
    show μ.toSignedMeasure = μ.toSignedMeasure - (0 : Measure Space).toSignedMeasure
    rw [zero_toSignedMeasure, sub_zero]
  have hjd : μ.toSignedMeasure.toJordanDecomposition = j :=
    SignedMeasure.toJordanDecomposition_eq hj_eq
  refine ⟨by rw [hjd], by rw [hjd], ?_⟩
  change μ.toSignedMeasure.toJordanDecomposition.posPart +
    μ.toSignedMeasure.toJordanDecomposition.negPart = μ
  rw [hjd]
  simp [j]

private lemma toSignedMeasure_nonneg (μ : Measure Space) [IsFiniteMeasure μ] :
    (0 : SignedMeasure Space) ≤ μ.toSignedMeasure := by
  rw [VectorMeasure.le_iff]
  intro s hs
  change (0 : ℝ) ≤ μ.toSignedMeasure s
  rw [Measure.toSignedMeasure_apply μ s, if_pos hs]
  exact ENNReal.toReal_nonneg

private lemma closedBall_subset_closure_ball {a : Space} {r : ℝ} (hr : 0 < r) :
    Metric.closedBall a r ⊆ closure (Metric.ball a r) := by
  intro y hy
  rw [Metric.mem_closedBall, dist_eq_norm] at hy
  rw [Metric.mem_closure_iff]
  intro ε hε
  by_cases hlt : ‖y - a‖ < r
  · exact ⟨y, by simpa [Metric.mem_ball, dist_eq_norm] using hlt, by simpa using hε⟩
  · have heq : ‖y - a‖ = r := le_antisymm hy (le_of_not_gt hlt)
    let δ : ℝ := min (ε / (2 * r)) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (div_pos hε (by positivity)) (by norm_num)
    have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    let w : Space := a + (1 - δ) • (y - a)
    refine ⟨w, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have hwa : w - a = (1 - δ) • (y - a) := by simp [w]
      rw [hwa, norm_smul, Real.norm_of_nonneg (by linarith), heq]
      nlinarith
    · rw [dist_eq_norm]
      have hyw : y - w = δ • (y - a) := by
        simp only [w, sub_smul, one_smul]
        abel
      rw [hyw, norm_smul, Real.norm_of_nonneg hδ_pos.le, heq]
      have h1 : δ * r ≤ (ε / (2 * r)) * r := mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le
      have h2 : (ε / (2 * r)) * r = ε / 2 := by field_simp [hr.ne']
      linarith

private lemma frontier_compl_eq_of_isOpen {Ω : Set Space} (hΩ_open : IsOpen Ω) :
    (frontier Ω)ᶜ = (closure Ω)ᶜ ∪ Ω := by
  have hfr : frontier Ω = closure Ω \ Ω := by rw [frontier, hΩ_open.interior_eq]
  rw [hfr]
  ext x
  simp only [Set.mem_compl_iff, Set.mem_sdiff, Set.mem_union]
  tauto

/-- Reusable point-charge variational solver on any compact `K` with nonempty interior and `z ∉ K`. -/
private lemma exists_balayage_measure_on_compact {K : Set Space} (hK : IsCompact K)
    (hK_int : (interior K).Nonempty) {q : ℝ} (hq : 0 < q) {z : Space} (hz : z ∉ K) :
    ∃ μ : Measure Space,
      IsFiniteMeasure μ ∧ μ Kᶜ = 0 ∧
      (∀ x : Space, pot μ x < ⊤) ∧
      (∀ x : Space, x ≠ z → pot μ x ≤ ENNReal.ofReal (q * ‖x - z‖⁻¹)) ∧
      (∀ x ∈ interior K, pot μ x = ENNReal.ofReal (q * ‖x - z‖⁻¹)) := by
  let P : Set Space := {z}
  have hP_closed : IsClosed P := isClosed_singleton
  have hKP : Disjoint K P := Set.disjoint_singleton_right.mpr hz
  let h : Space → ℝ := fun x => q * ‖x - z‖⁻¹
  have hh_cont : ContinuousOn h Pᶜ := by
    intro x hx
    have hne : ‖x - z‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (by simpa [P] using hx))
    exact (continuous_const.continuousAt.mul
      ((continuous_id.sub continuous_const).norm.continuousAt.inv₀ hne)).continuousWithinAt
  have hh_nn : ∀ x ∈ Pᶜ, 0 ≤ h x := fun _ _ => by dsimp only [h]; positivity
  have hh_pos : ∀ x ∈ K, 0 < h x := fun x hx => by
    have hne : x ≠ z := fun he => hz (he ▸ hx)
    have hnp : 0 < ‖x - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    dsimp only [h]; positivity
  have hh_harm : ∀ a ∈ Pᶜ, ∀ R > 0, Metric.closedBall a R ⊆ Pᶜ →
      IntegrableOn h (Metric.ball a R) volume ∧
      (volume (Metric.ball a R)).toReal⁻¹ * ∫ x in Metric.ball a R, h x = h a := by
    intro a _ R hR hcb
    have hz_out : R ≤ ‖a - z‖ := by
      by_contra hlt; push Not at hlt
      have hz_mem : z ∈ Metric.closedBall a R := by
        rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]; exact hlt.le
      exact hcb hz_mem (Set.mem_singleton z)
    refine ⟨(integrableOn_inv_norm_ball a z hR).const_mul q, ?_⟩
    dsimp only [h]
    rw [integral_const_mul,
      show (volume (Metric.ball a R)).toReal⁻¹ * (q * ∫ x in Metric.ball a R, ‖x - z‖⁻¹) =
          q * ((volume (Metric.ball a R)).toReal⁻¹ * ∫ x in Metric.ball a R, ‖x - z‖⁻¹) by ring,
      ballAvg_inv_norm_eq a z hR hz_out]
  have hh_pole : ∀ p ∈ P, Tendsto h (𝓝[Pᶜ] p) atTop := by
    intro p hp
    have hpz : p = z := by simpa [P] using hp
    rw [hpz, Filter.tendsto_atTop]
    intro M
    let δ : ℝ := q / max M 1
    have hδ_pos : 0 < δ := div_pos hq (lt_of_lt_of_le zero_lt_one (le_max_right M 1))
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos))] with x hxP hxB
    have hne : x ≠ z := by simpa [P] using hxP
    have hpos : 0 < ‖x - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hlt : ‖x - z‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hxB
    have hinv : δ⁻¹ < ‖x - z‖⁻¹ := (inv_lt_inv₀ hδ_pos hpos).mpr hlt
    have hqδ : q * δ⁻¹ = max M 1 := by
      simp only [δ, inv_div]
      field_simp [hq.ne']
    have hle : max M 1 < q * ‖x - z‖⁻¹ := by
      calc max M 1 = q * δ⁻¹ := hqδ.symm
        _ < q * ‖x - z‖⁻¹ := mul_lt_mul_of_pos_left hinv hq
    exact le_trans (le_max_left M 1) hle.le
  obtain ⟨μ, hμ_fin, hμ_supp, _, _, hμ_le, hμ_eq⟩ :=
    gauss_variational_solution hK hK_int hP_closed hKP hh_cont hh_nn hh_pos hh_harm hh_pole
  have hμ_all_fin : ∀ x : Space, pot μ x < ⊤ := by
    intro x
    by_cases hx : x = z
    · rw [hx]
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hK.isClosed.isOpen_compl z hz
      exact pot_lt_top_of_ball_zero hδ_pos (measure_mono_null hδ_sub hμ_supp)
    · exact lt_of_le_of_lt (hμ_le x (by simpa [P] using hx)) ENNReal.ofReal_lt_top
  exact ⟨μ, hμ_fin, hμ_supp, hμ_all_fin, fun x hx => hμ_le x (by simpa [P] using hx), hμ_eq⟩

end Helpers

section EquilibriumAndBalayage

/-- **Piece 1:** Existence of an equilibrium probability measure `(ω, c)` for any smooth bounded domain `Ω`. -/
theorem exists_equilibrium {Ω : Set Space} (hΩ : SmoothBoundedDomain Ω) :
    ∃ (ω : Measure Space) (c : ℝ), IsEquilibrium Ω ω c := by
  have hΩ_open : IsOpen Ω := hΩ.1
  have hΩ_ne : Ω.Nonempty := hΩ.2.1.1
  have hΩ_cl_compact : IsCompact (closure Ω) := hΩ.2.2.1.isCompact_closure
  have hΩ_sub_int : Ω ⊆ interior (closure Ω) := interior_maximal subset_closure hΩ_open
  have hΩ_int_ne : (interior (closure Ω)).Nonempty := hΩ_ne.mono hΩ_sub_int
  have hh_harm : ∀ a ∈ (∅ : Set Space)ᶜ, ∀ R > 0, Metric.closedBall a R ⊆ (∅ : Set Space)ᶜ →
      IntegrableOn (fun _ : Space => (1 : ℝ)) (Metric.ball a R) volume ∧
      (volume (Metric.ball a R)).toReal⁻¹ * ∫ _ in Metric.ball a R, (1 : ℝ) = (1 : ℝ) := by
    intro a _ R hR _
    have hvol_pos : 0 < (volume (Metric.ball a R)).toReal :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume a hR).ne' measure_ball_lt_top.ne
    refine ⟨integrableOn_const (hs := measure_ball_lt_top.ne), ?_⟩
    rw [setIntegral_const, smul_eq_mul, mul_one]
    exact inv_mul_cancel₀ hvol_pos.ne'
  obtain ⟨μ, hμ_fin, hμ_supp, hμ_pos, _, hμ_le, hμ_eq⟩ :=
    gauss_variational_solution (P := (∅ : Set Space)) hΩ_cl_compact hΩ_int_ne
      isClosed_empty (Set.disjoint_empty _)
      continuousOn_const (fun _ _ => zero_le_one) (fun _ _ => zero_lt_one)
      hh_harm (fun _ hp => False.elim hp)
  have hμ_Ω : μ Ω = 0 := by
    refine measure_zero_of_rpot_eq_const_on_open hΩ_open (c := 1) fun x hx => ?_
    have hp := hμ_eq x (hΩ_sub_int hx)
    have hfin : pot μ x < ⊤ := hp ▸ ENNReal.ofReal_lt_top
    rw [← toReal_pot_eq_rpot_of_lt_top hfin, hp, ENNReal.toReal_ofReal zero_le_one]
  have hμ_fr : μ (frontier Ω)ᶜ = 0 := by
    rw [frontier_compl_eq_of_isOpen hΩ_open]
    exact measure_union_null hμ_supp hμ_Ω
  have hμ_ne_zero : μ Set.univ ≠ 0 := hμ_pos.ne'
  have hμ_ne_top : μ Set.univ ≠ ⊤ := measure_ne_top μ _
  let M : ℝ := (μ Set.univ).toReal
  have hM_pos : 0 < M := ENNReal.toReal_pos hμ_ne_zero hμ_ne_top
  let c : ℝ := M⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hM_pos
  let ω : Measure Space := (μ Set.univ)⁻¹ • μ
  have hω_prob : IsProbabilityMeasure ω :=
    ⟨by simp [ω, Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hμ_ne_zero hμ_ne_top]⟩
  have hω_fr : ω (frontier Ω)ᶜ = 0 := by
    simp [ω, Measure.smul_apply, hμ_fr]
  have hinv_eq : (μ Set.univ)⁻¹ = ENNReal.ofReal c := by
    rw [show μ Set.univ = ENNReal.ofReal M from (ENNReal.ofReal_toReal hμ_ne_top).symm,
      ← ENNReal.ofReal_inv_of_pos hM_pos]
  have hω_le : ∀ x : Space, pot ω x ≤ ENNReal.ofReal c := fun x => by
    rw [pot_smul]
    calc (μ Set.univ)⁻¹ * pot μ x
        ≤ (μ Set.univ)⁻¹ * ENNReal.ofReal 1 := mul_le_mul_right (hμ_le x (Set.notMem_empty x)) _
      _ = ENNReal.ofReal c := by rw [ENNReal.ofReal_one, mul_one, hinv_eq]
  have hω_eq_Ω : ∀ x ∈ Ω, pot ω x = ENNReal.ofReal c := fun x hx => by
    rw [pot_smul, hμ_eq x (hΩ_sub_int hx), ENNReal.ofReal_one, mul_one, hinv_eq]
  have hω_eq_cl : ∀ x ∈ closure Ω, pot ω x = ENNReal.ofReal c := by
    intro x hx
    by_cases hxΩ : x ∈ Ω
    · exact hω_eq_Ω x hxΩ
    · have hxfr : x ∈ frontier Ω := by rw [frontier, hΩ_open.interior_eq]; exact ⟨hx, hxΩ⟩
      obtain ⟨a, r, hr, hball, hxa⟩ := smoothBoundedDomain_interior_ball hΩ hxfr
      exact boundary_squeeze_const hr hc_pos hxa hω_le (fun y hy => hω_eq_Ω y (hball hy))
  refine ⟨ω, c, hω_prob, hω_fr, hc_pos, fun x hx => ?_⟩
  have hpot := hω_eq_cl x hx
  have hfin : pot ω x < ⊤ := hpot ▸ ENNReal.ofReal_lt_top
  refine ⟨integrable_inv_norm_of_pot_lt_top hfin, ?_⟩
  change rpot ω x = c
  rw [← toReal_pot_eq_rpot_of_lt_top hfin, hpot, ENNReal.toReal_ofReal hc_pos.le]

/-- **Piece 2 (Measure Level):** Existence of a positive finite balayage measure `μ_bal`
    supported on `∂Ω` whose potential equals `q / ‖x - z‖` on all of `closure Ω`. -/
private theorem exists_balayage_measure {Ω : Set Space} (hΩ : SmoothBoundedDomain Ω)
    {q : ℝ} (hq : 0 < q) {z : Space} (hz : z ∉ closure Ω) :
    ∃ μ : Measure Space,
      IsFiniteMeasure μ ∧ μ (frontier Ω)ᶜ = 0 ∧
      (∀ x : Space, pot μ x < ⊤) ∧
      (∀ x ∈ closure Ω, pot μ x = ENNReal.ofReal (q * ‖x - z‖⁻¹)) := by
  have hΩ_open : IsOpen Ω := hΩ.1
  have hΩ_ne : Ω.Nonempty := hΩ.2.1.1
  have hΩ_cl_compact : IsCompact (closure Ω) := hΩ.2.2.1.isCompact_closure
  have hΩ_sub_int : Ω ⊆ interior (closure Ω) := interior_maximal subset_closure hΩ_open
  have hΩ_int_ne : (interior (closure Ω)).Nonempty := hΩ_ne.mono hΩ_sub_int
  obtain ⟨μ, hμ_fin, hμ_supp, hμ_all_fin, hμ_le, hμ_eq⟩ :=
    exists_balayage_measure_on_compact hΩ_cl_compact hΩ_int_ne hq hz
  have hμ_Ω : μ Ω = 0 := by
    refine measure_zero_of_rpot_eq_point_on_open hΩ_open (q := q) (fun h => hz (subset_closure h)) fun x hx => ?_
    have hp := hμ_eq x (hΩ_sub_int hx)
    rw [← toReal_pot_eq_rpot_of_lt_top (hμ_all_fin x), hp, ENNReal.toReal_ofReal (by positivity)]
  have hμ_fr : μ (frontier Ω)ᶜ = 0 := by
    rw [frontier_compl_eq_of_isOpen hΩ_open]
    exact measure_union_null hμ_supp hμ_Ω
  have hμ_eq_cl : ∀ x ∈ closure Ω, pot μ x = ENNReal.ofReal (q * ‖x - z‖⁻¹) := by
    intro x hx
    by_cases hxΩ : x ∈ Ω
    · exact hμ_eq x (hΩ_sub_int hxΩ)
    · have hxfr : x ∈ frontier Ω := by rw [frontier, hΩ_open.interior_eq]; exact ⟨hx, hxΩ⟩
      have hxz : x ≠ z := fun he => hz (he ▸ hx)
      obtain ⟨a, r, hr, hball, hxa⟩ := smoothBoundedDomain_interior_ball hΩ hxfr
      have hz_out : r < ‖z - a‖ := by
        by_contra hle; push Not at hle
        have hcb : z ∈ Metric.closedBall a r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hle
        exact hz ((closure_mono hball) (closedBall_subset_closure_ball hr hcb))
      exact boundary_squeeze_point hr hq hxa hz_out hμ_all_fin (hμ_le x hxz)
        (fun y hy => hμ_eq y (hΩ_sub_int (hball hy)))
  exact ⟨μ, hμ_fin, hμ_fr, hμ_all_fin, hμ_eq_cl⟩

end EquilibriumAndBalayage

section UniquenessAndMass

/-- **Piece 3:** Every signed balayage `ν` equals the canonical positive balayage `μ_bal.toSignedMeasure`,
    so `0 ≤ ν` and `ν.totalVariation = μ_bal`. -/
private theorem balayage_unique_and_nonneg {Ω : Set Space} (hΩ : SmoothBoundedDomain Ω)
    {q : ℝ} (hq : 0 < q) {z : Space}
    {μ_bal : Measure Space} [IsFiniteMeasure μ_bal]
    (hbal_fr : μ_bal (frontier Ω)ᶜ = 0)
    (hbal_eq : ∀ x ∈ closure Ω, pot μ_bal x = ENNReal.ofReal (q * ‖x - z‖⁻¹))
    {ν : SignedMeasure Space} (hν : IsBalayage Ω q z ν) :
    0 ≤ ν ∧ ν.totalVariation = μ_bal := by
  have hΩ_open : IsOpen Ω := hΩ.1
  have hΩ_ne : Ω.Nonempty := hΩ.2.1.1
  have hΩ_bdd : Bornology.IsBounded Ω := hΩ.2.2.1
  have hΩ_cl_compact : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
  have hΩ_compl_ne : Ωᶜ.Nonempty := by
    obtain ⟨R, hR⟩ := hΩ_bdd.subset_closedBall (0 : Space)
    let w : Space := (max R 0 + 1) • stdBasis 0
    refine ⟨w, fun hw => ?_⟩
    have hnorm_w : ‖w‖ = max R 0 + 1 := by
      have hstd : ‖stdBasis 0‖ = 1 := by
        rw [EuclideanSpace.norm_eq]
        simp [stdBasis]
      rw [norm_smul, Real.norm_of_nonneg (by positivity), hstd, mul_one]
    have hle : ‖w‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hw
    linarith [le_max_left R 0]
  let νp : Measure Space := ν.toJordanDecomposition.posPart
  let νn : Measure Space := ν.toJordanDecomposition.negPart
  have hν_tv_fr : νp (frontier Ω)ᶜ + νn (frontier Ω)ᶜ = 0 := hν.1
  have hνp_fr : νp (frontier Ω)ᶜ = 0 := (add_eq_zero.mp hν_tv_fr).1
  have hνn_fr : νn (frontier Ω)ᶜ = 0 := (add_eq_zero.mp hν_tv_fr).2
  let μ₁ : Measure Space := νp
  let μ₂ : Measure Space := νn + μ_bal
  have hμ₁_fr : μ₁ (frontier Ω)ᶜ = 0 := hνp_fr
  have hμ₂_fr : μ₂ (frontier Ω)ᶜ = 0 := by simp [μ₂, hνn_fr, hbal_fr]
  -- Step 3a: On `Ω`, `pot μ₁ x = pot μ₂ x < ⊤` and `rpot μ₁ x = rpot μ₂ x`.
  have hpot_Ω : ∀ x ∈ Ω, pot μ₁ x < ⊤ ∧ pot μ₂ x < ⊤ ∧ rpot μ₁ x = rpot μ₂ x := by
    intro x hx
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hΩ_open x hx
    have hball_fr : Metric.ball x δ ⊆ (frontier Ω)ᶜ := fun y hy => by
      rw [frontier_compl_eq_of_isOpen hΩ_open]
      exact Or.inr (hδ_sub hy)
    have hfin_p : pot νp x < ⊤ := pot_lt_top_of_ball_zero hδ_pos (measure_mono_null hball_fr hνp_fr)
    have hfin_n : pot νn x < ⊤ := pot_lt_top_of_ball_zero hδ_pos (measure_mono_null hball_fr hνn_fr)
    have hfin_b : pot μ_bal x < ⊤ := pot_lt_top_of_ball_zero hδ_pos (measure_mono_null hball_fr hbal_fr)
    have hfin_2 : pot μ₂ x < ⊤ := by
      rw [pot_add]; exact ENNReal.add_lt_top.mpr ⟨hfin_n, hfin_b⟩
    have hrpot_b : rpot μ_bal x = q * ‖x - z‖⁻¹ := by
      rw [← toReal_pot_eq_rpot_of_lt_top hfin_b, hbal_eq x (subset_closure hx),
        ENNReal.toReal_ofReal (by positivity)]
    have hrpot_2 : rpot μ₂ x = rpot νn x + rpot μ_bal x :=
      integral_add_measure (integrable_inv_norm_of_pot_lt_top hfin_n)
        (integrable_inv_norm_of_pot_lt_top hfin_b)
    have hbal_diff : rpot νp x - rpot νn x = q * ‖x - z‖⁻¹ := hν.2 x hx
    exact ⟨hfin_p, hfin_2, by change rpot νp x = rpot μ₂ x; linarith⟩
  -- Step 3b: On `(closure Ω)ᶜ`, `rpot μ₁ x₀ = rpot μ₂ x₀` via compact exhaustion `K_n ↗ Ω`.
  have hrpot_out : ∀ x₀ : Space, x₀ ∉ closure Ω → rpot μ₁ x₀ = rpot μ₂ x₀ := by
    intro x₀ hx₀
    obtain ⟨d₀, hd₀_pos, hd₀_sub⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl x₀ hx₀
    have hd₀_ge : ∀ p ∈ frontier Ω, d₀ ≤ ‖p - x₀‖ := fun p hp => by
      by_contra hlt; push Not at hlt
      have hp_ball : p ∈ Metric.ball x₀ d₀ := by
        rw [Metric.mem_ball, dist_comm, dist_eq_norm]; exact norm_sub_rev p x₀ ▸ hlt
      exact hd₀_sub hp_ball hp.1
    -- Base point `x_base ∈ Ω` so that `K_n` has nonempty interior for all `n ≥ N₀`
    obtain ⟨x_base, hx_base⟩ := hΩ_ne
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hΩ_open x_base hx_base
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / ρ)
    let K : ℕ → Set Space := fun m =>
      {x ∈ closure Ω | (1 : ℝ) / ((m + N₀ : ℕ) + 1 : ℝ) ≤ Metric.infDist x Ωᶜ}
    have hK_compact : ∀ m, IsCompact (K m) := fun m =>
      hΩ_cl_compact.of_isClosed_subset
        (isClosed_closure.inter (isClosed_le continuous_const (Metric.continuous_infDist_pt Ωᶜ)))
        (fun _ hx => hx.1)
    have hK_sub_Ω : ∀ m, K m ⊆ Ω := fun m x hx => by
      by_contra hnot
      have h0 : Metric.infDist x Ωᶜ = 0 := Metric.infDist_zero_of_mem hnot
      have hpos : (0 : ℝ) < (1 : ℝ) / ((m + N₀ : ℕ) + 1 : ℝ) := by positivity
      linarith [hx.2]
    have hK_int_ne : ∀ m, (interior (K m)).Nonempty := fun m => by
      refine ⟨x_base, mem_interior.mpr ⟨Metric.ball x_base (ρ / 2), ?_, Metric.isOpen_ball,
        Metric.mem_ball_self (by linarith)⟩⟩
      intro y hy
      have hy_dist : ‖y - x_base‖ < ρ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      have hy_Ω : y ∈ Ω := hρ_sub (by rw [Metric.mem_ball, dist_eq_norm]; linarith)
      refine ⟨subset_closure hy_Ω, ?_⟩
      have hinf : ρ / 2 ≤ Metric.infDist y Ωᶜ := by
        rw [Metric.le_infDist hΩ_compl_ne]
        intro w hw
        have hwx : ρ ≤ ‖w - x_base‖ := by
          by_contra hlt; push Not at hlt
          exact hw (hρ_sub (by simpa [Metric.mem_ball, dist_eq_norm] using hlt))
        rw [dist_eq_norm]
        have htri : ‖w - x_base‖ ≤ ‖w - y‖ + ‖y - x_base‖ := by
          simpa [sub_eq_add_neg, add_assoc] using norm_add_le (w - y) (y - x_base)
        rw [norm_sub_rev w y] at htri
        linarith
      have hstep : (1 : ℝ) / ((m + N₀ : ℕ) + 1 : ℝ) ≤ ρ / 2 := by
        rw [div_le_iff₀ (by positivity)]
        have h1 : 2 / ρ < (N₀ : ℝ) := hN₀
        have h2 : (N₀ : ℝ) ≤ ((m + N₀ : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : N₀ ≤ m + N₀ + 1)
        have h3 : 2 / ρ < ((m + N₀ : ℕ) : ℝ) + 1 := lt_of_lt_of_le h1 h2
        have h4 := (div_lt_iff₀ hρ_pos).mp h3
        linarith
      exact le_trans hstep hinf
    -- Construct balayage measures `σ m` of point charge `(1, x₀)` onto `K m`
    have hσ_ex : ∀ m : ℕ, ∃ σ : Measure Space,
        IsFiniteMeasure σ ∧ σ (K m)ᶜ = 0 ∧
        (∀ x : Space, pot σ x < ⊤) ∧
        (∀ x : Space, x ≠ x₀ → pot σ x ≤ ENNReal.ofReal (1 * ‖x - x₀‖⁻¹)) ∧
        (∀ x ∈ interior (K m), pot σ x = ENNReal.ofReal (1 * ‖x - x₀‖⁻¹)) := fun m =>
      exists_balayage_measure_on_compact (hK_compact m) (hK_int_ne m) zero_lt_one
        (fun hx => hx₀ (subset_closure (hK_sub_Ω m hx)))
    choose σ hσ_fin hσ_supp hσ_all_fin hσ_le hσ_eq using hσ_ex
    -- Equal integrals `∫ p, rpot (σ m) p ∂μ₁ = ∫ p, rpot (σ m) p ∂μ₂` via `mutualEnergy_comm`
    have hint_eq : ∀ m : ℕ, ∫ p : Space, rpot (σ m) p ∂μ₁ = ∫ p : Space, rpot (σ m) p ∂μ₂ := by
      intro m
      have : IsFiniteMeasure (σ m) := hσ_fin m
      have hσ_Ω : ∀ᵐ y : Space ∂(σ m), y ∈ Ω := by
        rw [ae_iff]
        exact measure_mono_null (fun y hy => fun hKmem => hy (hK_sub_Ω m hKmem)) (hσ_supp m)
      have hme_eq : mutualEnergy (σ m) μ₁ = mutualEnergy (σ m) μ₂ := by
        rw [mutualEnergy_comm (σ m) μ₁, mutualEnergy_comm (σ m) μ₂]
        unfold mutualEnergy
        refine lintegral_congr_ae ?_
        filter_upwards [hσ_Ω] with y hy
        obtain ⟨h1, h2, h12⟩ := hpot_Ω y hy
        rw [pot_eq_ofReal_rpot_of_lt_top h1, pot_eq_ofReal_rpot_of_lt_top h2, h12]
      have hmeas_σm : Measurable (rpot (σ m)) := by
        have heq : rpot (σ m) = fun p => (pot (σ m) p).toReal :=
          funext fun p => (toReal_pot_eq_rpot_of_lt_top (hσ_all_fin m p)).symm
        rw [heq]
        exact (measurable_pot (σ m)).ennreal_toReal
      have hbd_on_fr : ∀ p ∈ frontier Ω, rpot (σ m) p ≤ d₀⁻¹ := fun p hp => by
        have hpx : p ≠ x₀ := fun he => hx₀ (he ▸ hp.1)
        have hle1 := hσ_le m p hpx
        rw [one_mul, pot_eq_ofReal_rpot_of_lt_top (hσ_all_fin m p)] at hle1
        have hle2 : rpot (σ m) p ≤ ‖p - x₀‖⁻¹ :=
          (ENNReal.ofReal_le_ofReal_iff (inv_nonneg.mpr (norm_nonneg _))).mp hle1
        exact le_trans hle2 (inv_anti₀ hd₀_pos (hd₀_ge p hp))
      have hint_μ₁ : Integrable (rpot (σ m)) μ₁ := by
        refine (integrable_const d₀⁻¹).mono' hmeas_σm.aestronglyMeasurable ?_
        have hae : ∀ᵐ p : Space ∂μ₁, p ∈ frontier Ω := by
          rw [ae_iff]; exact hμ₁_fr
        filter_upwards [hae] with p hp
        rw [Real.norm_of_nonneg (rpot_nonneg _ _)]
        exact hbd_on_fr p hp
      have hint_μ₂ : Integrable (rpot (σ m)) μ₂ := by
        refine (integrable_const d₀⁻¹).mono' hmeas_σm.aestronglyMeasurable ?_
        have hae : ∀ᵐ p : Space ∂μ₂, p ∈ frontier Ω := by
          rw [ae_iff]; exact hμ₂_fr
        filter_upwards [hae] with p hp
        rw [Real.norm_of_nonneg (rpot_nonneg _ _)]
        exact hbd_on_fr p hp
      have hl1 : ENNReal.ofReal (∫ p : Space, rpot (σ m) p ∂μ₁) = mutualEnergy (σ m) μ₁ := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_μ₁
          (Eventually.of_forall fun p => rpot_nonneg _ _)]
        unfold mutualEnergy
        exact lintegral_congr fun p => (pot_eq_ofReal_rpot_of_lt_top (hσ_all_fin m p)).symm
      have hl2 : ENNReal.ofReal (∫ p : Space, rpot (σ m) p ∂μ₂) = mutualEnergy (σ m) μ₂ := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_μ₂
          (Eventually.of_forall fun p => rpot_nonneg _ _)]
        unfold mutualEnergy
        exact lintegral_congr fun p => (pot_eq_ofReal_rpot_of_lt_top (hσ_all_fin m p)).symm
      have hof : ENNReal.ofReal (∫ p : Space, rpot (σ m) p ∂μ₁) =
          ENNReal.ofReal (∫ p : Space, rpot (σ m) p ∂μ₂) := by
        rw [hl1, hl2, hme_eq]
      exact (ENNReal.ofReal_eq_ofReal_iff
        (integral_nonneg fun _ => rpot_nonneg _ _)
        (integral_nonneg fun _ => rpot_nonneg _ _)).mp hof
    -- Pointwise convergence `rpot (σ m) p → ‖p - x₀‖⁻¹` for every `p ∈ frontier Ω`
    have hpt_lim : ∀ p ∈ frontier Ω, Tendsto (fun m => rpot (σ m) p) atTop (𝓝 ‖p - x₀‖⁻¹) := by
      intro p hp
      have hpx : p ≠ x₀ := fun he => hx₀ (he ▸ hp.1)
      obtain ⟨a, r, hr, hball, hpa⟩ := smoothBoundedDomain_interior_ball hΩ hp
      have hx0_out : r < ‖x₀ - a‖ := by
        by_contra hle; push Not at hle
        have hcb : x₀ ∈ Metric.closedBall a r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hle
        exact hx₀ ((closure_mono hball) (closedBall_subset_closure_ball hr hcb))
      have hd_pos : 0 < ‖x₀ - a‖ := lt_trans hr hx0_out
      have hpx_pos : 0 < ‖p - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpx)
      let g : ℝ → ℝ := fun r' =>
        1 * (r' / ‖x₀ - a‖) * ‖p - (a + (r' ^ 2 / ‖x₀ - a‖ ^ 2) • (x₀ - a))‖⁻¹
      have hgr_eq : g r = ‖p - x₀‖⁻¹ := by
        simp only [g, one_mul]
        rw [apollonius_norm_eq hr
          (fun h => by rw [h, sub_self, norm_zero] at hd_pos; exact lt_irrefl 0 hd_pos) hpa]
        field_simp [hr.ne', hd_pos.ne', hpx_pos.ne']
      have hdenom_pos : 0 < ‖p - (a + (r ^ 2 / ‖x₀ - a‖ ^ 2) • (x₀ - a))‖ := by
        rw [apollonius_norm_eq hr
          (fun h => by rw [h, sub_self, norm_zero] at hd_pos; exact lt_irrefl 0 hd_pos) hpa]
        positivity
      have hg_cont : ContinuousAt g r := by
        have h1 : ContinuousAt (fun r' : ℝ => 1 * (r' / ‖x₀ - a‖)) r :=
          (continuous_const.mul (continuous_id.div_const _)).continuousAt
        have h2 : ContinuousAt (fun r' : ℝ => ‖p - (a + (r' ^ 2 / ‖x₀ - a‖ ^ 2) • (x₀ - a))‖) r :=
          (continuous_const.sub (continuous_const.add
            (((continuous_pow 2).div_const _).smul continuous_const))).norm.continuousAt
        exact h1.mul (h2.inv₀ hdenom_pos.ne')
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hg_cont ε hε
      let r' : ℝ := max (r / 2) (r - δ₁ / 2)
      have hr'_pos : 0 < r' := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hr'_lt : r' < r := max_lt (by linarith) (by linarith)
      have hdist_r' : dist r' r < δ₁ := by
        rw [Real.dist_eq, abs_of_neg (by linarith)]
        have : r - δ₁ / 2 ≤ r' := le_max_right _ _
        linarith
      have hgr'_close : ‖p - x₀‖⁻¹ - ε < g r' := by
        have h1 := hδ₁ hdist_r'
        rw [hgr_eq, Real.dist_eq, abs_lt] at h1
        linarith
      -- Choose `M` so that `Metric.closedBall a r' ⊆ interior (K m)` for all `m ≥ M`
      obtain ⟨M, hM⟩ := exists_nat_gt (2 / (r - r'))
      refine ⟨M, fun m hm => ?_⟩
      have : IsFiniteMeasure (σ m) := hσ_fin m
      have hcb_int : Metric.closedBall a r' ⊆ interior (K m) := by
        have hball_mid : Metric.ball a ((r + r') / 2) ⊆ K m := by
          intro y hy
          have hya : ‖y - a‖ < (r + r') / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
          have hy_Ω : y ∈ Ω := hball (by rw [Metric.mem_ball, dist_eq_norm]; linarith)
          refine ⟨subset_closure hy_Ω, ?_⟩
          have hinf : (r - r') / 2 ≤ Metric.infDist y Ωᶜ := by
            rw [Metric.le_infDist hΩ_compl_ne]
            intro w hw
            have hwa : r ≤ ‖w - a‖ := by
              by_contra hlt; push Not at hlt
              exact hw (hball (by simpa [Metric.mem_ball, dist_eq_norm] using hlt))
            rw [dist_eq_norm]
            have htri : ‖w - a‖ ≤ ‖w - y‖ + ‖y - a‖ := by
              simpa [sub_eq_add_neg, add_assoc] using norm_add_le (w - y) (y - a)
            rw [norm_sub_rev w y] at htri
            linarith
          have hstep : (1 : ℝ) / ((m + N₀ : ℕ) + 1 : ℝ) ≤ (r - r') / 2 := by
            rw [div_le_iff₀ (by positivity)]
            have h1 : 2 / (r - r') < (M : ℝ) := hM
            have h2 : (M : ℝ) ≤ ((m + N₀ : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : M ≤ m + N₀ + 1)
            have h3 : 2 / (r - r') < ((m + N₀ : ℕ) : ℝ) + 1 := lt_of_lt_of_le h1 h2
            have h4 := (div_lt_iff₀ (by linarith : 0 < r - r')).mp h3
            linarith
          exact le_trans hstep hinf
        intro y hy
        have hy_mid : y ∈ Metric.ball a ((r + r') / 2) := by
          rw [Metric.mem_ball, dist_eq_norm]
          have : ‖y - a‖ ≤ r' := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
          linarith
        exact mem_interior.mpr ⟨Metric.ball a ((r + r') / 2), hball_mid, Metric.isOpen_ball, hy_mid⟩
      have hlow : g r' ≤ rpot (σ m) p :=
        kelvin_point_lower_bound hr'_pos hr'_lt zero_lt_one hpa hx0_out (hσ_all_fin m)
          (fun x hx => hσ_eq m x (hcb_int hx))
      have hup : rpot (σ m) p ≤ ‖p - x₀‖⁻¹ := by
        have hle := hσ_le m p hpx
        rw [one_mul, pot_eq_ofReal_rpot_of_lt_top (hσ_all_fin m p)] at hle
        exact (ENNReal.ofReal_le_ofReal_iff (inv_nonneg.mpr (norm_nonneg _))).mp hle
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    -- Dominated convergence for both `μ₁` and `μ₂`
    have hmeas_σ : ∀ m, AEStronglyMeasurable (rpot (σ m)) μ₁ := fun m => by
      have : IsFiniteMeasure (σ m) := hσ_fin m
      have heq : rpot (σ m) = fun p => (pot (σ m) p).toReal :=
        funext fun p => (toReal_pot_eq_rpot_of_lt_top (hσ_all_fin m p)).symm
      rw [heq]; exact (measurable_pot (σ m)).ennreal_toReal.aestronglyMeasurable
    have hmeas_σ2 : ∀ m, AEStronglyMeasurable (rpot (σ m)) μ₂ := fun m => by
      have : IsFiniteMeasure (σ m) := hσ_fin m
      have heq : rpot (σ m) = fun p => (pot (σ m) p).toReal :=
        funext fun p => (toReal_pot_eq_rpot_of_lt_top (hσ_all_fin m p)).symm
      rw [heq]; exact (measurable_pot (σ m)).ennreal_toReal.aestronglyMeasurable
    have hae_fr1 : ∀ᵐ p : Space ∂μ₁, p ∈ frontier Ω := by
      rw [ae_iff]; exact hμ₁_fr
    have hae_fr2 : ∀ᵐ p : Space ∂μ₂, p ∈ frontier Ω := by
      rw [ae_iff]; exact hμ₂_fr
    have hbd_ae1 : ∀ m, ∀ᵐ p : Space ∂μ₁, ‖rpot (σ m) p‖ ≤ d₀⁻¹ := fun m => by
      filter_upwards [hae_fr1] with p hp
      rw [Real.norm_of_nonneg (rpot_nonneg _ _)]
      have hpx : p ≠ x₀ := fun he => hx₀ (he ▸ hp.1)
      have hle := hσ_le m p hpx
      rw [one_mul, pot_eq_ofReal_rpot_of_lt_top (hσ_all_fin m p)] at hle
      have hle2 := (ENNReal.ofReal_le_ofReal_iff (inv_nonneg.mpr (norm_nonneg _))).mp hle
      exact le_trans hle2 (inv_anti₀ hd₀_pos (hd₀_ge p hp))
    have hbd_ae2 : ∀ m, ∀ᵐ p : Space ∂μ₂, ‖rpot (σ m) p‖ ≤ d₀⁻¹ := fun m => by
      filter_upwards [hae_fr2] with p hp
      rw [Real.norm_of_nonneg (rpot_nonneg _ _)]
      have hpx : p ≠ x₀ := fun he => hx₀ (he ▸ hp.1)
      have hle := hσ_le m p hpx
      rw [one_mul, pot_eq_ofReal_rpot_of_lt_top (hσ_all_fin m p)] at hle
      have hle2 := (ENNReal.ofReal_le_ofReal_iff (inv_nonneg.mpr (norm_nonneg _))).mp hle
      exact le_trans hle2 (inv_anti₀ hd₀_pos (hd₀_ge p hp))
    have hlim1 : Tendsto (fun m => ∫ p : Space, rpot (σ m) p ∂μ₁) atTop
        (𝓝 (∫ p : Space, ‖p - x₀‖⁻¹ ∂μ₁)) :=
      tendsto_integral_of_dominated_convergence (fun _ => d₀⁻¹) hmeas_σ (integrable_const _)
        hbd_ae1 (by filter_upwards [hae_fr1] with p hp; exact hpt_lim p hp)
    have hlim2 : Tendsto (fun m => ∫ p : Space, rpot (σ m) p ∂μ₂) atTop
        (𝓝 (∫ p : Space, ‖p - x₀‖⁻¹ ∂μ₂)) :=
      tendsto_integral_of_dominated_convergence (fun _ => d₀⁻¹) hmeas_σ2 (integrable_const _)
        hbd_ae2 (by filter_upwards [hae_fr2] with p hp; exact hpt_lim p hp)
    have hlim1' : Tendsto (fun m => ∫ p : Space, rpot (σ m) p ∂μ₂) atTop
        (𝓝 (∫ p : Space, ‖p - x₀‖⁻¹ ∂μ₁)) := by
      simpa only [hint_eq] using hlim1
    have hEq := tendsto_nhds_unique hlim1' hlim2
    change ∫ y : Space, ‖x₀ - y‖⁻¹ ∂μ₁ = ∫ y : Space, ‖x₀ - y‖⁻¹ ∂μ₂
    simp_rw [norm_sub_rev x₀]
    exact hEq
  -- Step 3c: `volume (frontier Ω) = 0` ⇒ `rpot μ₁ =ᵐ[volume] rpot μ₂` ⇒ `μ₁ = μ₂` ⇒ `ν⁻ = 0`, `ν⁺ = μ_bal`!
  have hae_rpot : rpot μ₁ =ᵐ[volume] rpot μ₂ := by
    rw [EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx => ?_) (smoothBoundedDomain_volume_frontier_zero hΩ)
    by_contra hnot_fr
    have hmem : x ∈ (frontier Ω)ᶜ := hnot_fr
    rw [frontier_compl_eq_of_isOpen hΩ_open] at hmem
    rcases hmem with hx_out | hx_in
    · exact hx (hrpot_out x hx_out)
    · exact hx (hpot_Ω x hx_in).2.2
  have hμ_eq : νp = νn + μ_bal := measure_eq_of_rpot_ae_eq hae_rpot
  have hmut : νp ⟂ₘ νn := ν.toJordanDecomposition.mutuallySingular
  rw [hμ_eq, Measure.MutuallySingular.add_left_iff] at hmut
  have hνn_zero : νn = 0 := (Measure.MutuallySingular.self_iff νn).mp hmut.1
  have hνp_eq : νp = μ_bal := by rw [hμ_eq, hνn_zero, zero_add]
  have hν_eq : ν = μ_bal.toSignedMeasure := by
    have hjd := (SignedMeasure.toSignedMeasure_toJordanDecomposition ν).symm
    change ν = νp.toSignedMeasure - νn.toSignedMeasure at hjd
    rw [hjd]
    refine VectorMeasure.ext fun s hs => ?_
    change νp.toSignedMeasure s - νn.toSignedMeasure s = μ_bal.toSignedMeasure s
    simp [Measure.toSignedMeasure_apply, hs, hνp_eq, hνn_zero]
  refine ⟨?_, ?_⟩
  · rw [hν_eq]; exact toSignedMeasure_nonneg μ_bal
  · change νp + νn = μ_bal
    rw [hνp_eq, hνn_zero, add_zero]

/-- **Piece 4:** Exact total-mass identity via `mutualEnergy_comm` for ANY `IsEquilibrium Ω ω c`. -/
private theorem balayage_total_mass {Ω : Set Space} (hΩ : SmoothBoundedDomain Ω)
    {q : ℝ} (hq : 0 < q) {z : Space} (hz : z ∉ closure Ω)
    {μ_bal : Measure Space} [IsFiniteMeasure μ_bal]
    (hbal_fr : μ_bal (frontier Ω)ᶜ = 0)
    (hbal_eq : ∀ x ∈ closure Ω, pot μ_bal x = ENNReal.ofReal (q * ‖x - z‖⁻¹))
    {ω : Measure Space} {c : ℝ} (hω : IsEquilibrium Ω ω c) :
    (μ_bal Set.univ).toReal = q * c⁻¹ * ∫ y, ‖z - y‖⁻¹ ∂ω := by
  rcases hω with ⟨hω_prob, hω_fr, hc_pos, hω_eq⟩
  have : IsProbabilityMeasure ω := hω_prob
  have hΩ_open : IsOpen Ω := hΩ.1
  -- Substep 4a: `ω {p} = 0` for every `p ∈ frontier Ω`.
  have hω_sing : ∀ p ∈ frontier Ω, ω {p} = 0 := by
    intro p hp
    have hle_all : ∀ δ > 0, (ω {p}).toReal ≤ c * δ := by
      intro δ hδ
      rcases Metric.mem_closure_iff.mp hp.1 δ hδ with ⟨x, hxΩ, hdist⟩
      have hxp_ne : x ≠ p := by
        intro he; subst he
        rw [frontier, hΩ_open.interior_eq] at hp
        exact hp.2 hxΩ
      have hxp_pos : 0 < ‖x - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxp_ne)
      have hxp_lt : ‖x - p‖ < δ := by rwa [dist_comm, dist_eq_norm] at hdist
      obtain ⟨hint_x, heq_x⟩ := hω_eq x (subset_closure hxΩ)
      have hset_le : ∫ y in ({p} : Set Space), ‖x - y‖⁻¹ ∂ω ≤ ∫ y : Space, ‖x - y‖⁻¹ ∂ω :=
        setIntegral_le_integral hint_x (Eventually.of_forall fun _ => inv_nonneg.mpr (norm_nonneg _))
      have hset_val : ∫ y in ({p} : Set Space), ‖x - y‖⁻¹ ∂ω = (ω {p}).toReal * ‖x - p‖⁻¹ := by
        have hcongr : Set.EqOn (fun y : Space => ‖x - y‖⁻¹) (fun _ => ‖x - p‖⁻¹) ({p} : Set Space) := by
          intro y hy; rw [Set.mem_singleton_iff.mp hy]
        rw [setIntegral_congr_fun (measurableSet_singleton p) hcongr, setIntegral_const, smul_eq_mul]
        rfl
      rw [hset_val, heq_x] at hset_le
      have hinv : δ⁻¹ < ‖x - p‖⁻¹ := (inv_lt_inv₀ hδ hxp_pos).mpr hxp_lt
      have hmul : (ω {p}).toReal * δ⁻¹ ≤ c :=
        le_trans (mul_le_mul_of_nonneg_left hinv.le ENNReal.toReal_nonneg) hset_le
      have hmul2 := mul_le_mul_of_nonneg_right hmul hδ.le
      rw [mul_assoc, inv_mul_cancel₀ hδ.ne', mul_one] at hmul2
      exact hmul2
    have htoReal0 : (ω {p}).toReal = 0 := by
      by_contra hne
      have hpos : 0 < (ω {p}).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)
      have h := hle_all ((ω {p}).toReal / (2 * c)) (by positivity)
      have hsimp : c * ((ω {p}).toReal / (2 * c)) = (ω {p}).toReal / 2 := by field_simp [hc_pos.ne']
      linarith
    exact (ENNReal.toReal_eq_zero_iff _).mp htoReal0 |>.resolve_right (measure_ne_top ω _)
  -- Substep 4b: `pot ω p = ENNReal.ofReal c` for every `p ∈ frontier Ω`.
  have hpot_ω_fr : ∀ p ∈ frontier Ω, pot ω p = ENNReal.ofReal c := fun p hp => by
    obtain ⟨hint_p, heq_p⟩ := hω_eq p hp.1
    rw [pot_eq_ofReal_rpot_of_integrable hint_p (hω_sing p hp)]
    exact congrArg ENNReal.ofReal heq_p
  -- Substep 4c: `mutualEnergy ω μ_bal = mutualEnergy μ_bal ω`.
  have hae_bal : ∀ᵐ p : Space ∂μ_bal, p ∈ frontier Ω := by
    rw [ae_iff]; exact hbal_fr
  have hae_ω : ∀ᵐ y : Space ∂ω, y ∈ frontier Ω := by
    rw [ae_iff]; exact hω_fr
  have hlhs : mutualEnergy ω μ_bal = ENNReal.ofReal c * μ_bal Set.univ := by
    calc mutualEnergy ω μ_bal
        = ∫⁻ p : Space, pot ω p ∂μ_bal := rfl
      _ = ∫⁻ _ : Space, ENNReal.ofReal c ∂μ_bal := by
          refine lintegral_congr_ae ?_
          filter_upwards [hae_bal] with p hp
          exact hpot_ω_fr p hp
      _ = ENNReal.ofReal c * μ_bal Set.univ := lintegral_const _
  obtain ⟨dz, hdz_pos, hdz_sub⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl z hz
  have hint_z_ω : Integrable (fun y : Space => ‖z - y‖⁻¹) ω := by
    refine (integrable_const dz⁻¹).mono'
      ((continuous_const.sub continuous_id).norm.measurable.inv).aestronglyMeasurable ?_
    filter_upwards [hae_ω] with y hy
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    have hge : dz ≤ ‖z - y‖ := by
      by_contra hlt; push Not at hlt
      exact hdz_sub (by simpa [Metric.mem_ball, dist_comm, dist_eq_norm] using hlt) hy.1
    exact inv_anti₀ hdz_pos hge
  have hrhs : mutualEnergy μ_bal ω = ENNReal.ofReal (q * ∫ y : Space, ‖z - y‖⁻¹ ∂ω) := by
    calc mutualEnergy μ_bal ω
        = ∫⁻ y : Space, pot μ_bal y ∂ω := rfl
      _ = ∫⁻ y : Space, ENNReal.ofReal (q * ‖z - y‖⁻¹) ∂ω := by
          refine lintegral_congr_ae ?_
          filter_upwards [hae_ω] with y hy
          rw [hbal_eq y hy.1, norm_sub_rev y z]
      _ = ENNReal.ofReal (∫ y : Space, q * ‖z - y‖⁻¹ ∂ω) :=
          (ofReal_integral_eq_lintegral_ofReal (hint_z_ω.const_mul q)
            (Eventually.of_forall fun _ => by positivity)).symm
      _ = ENNReal.ofReal (q * ∫ y : Space, ‖z - y‖⁻¹ ∂ω) := by rw [integral_const_mul]
  have heq_enn : ENNReal.ofReal c * μ_bal Set.univ =
      ENNReal.ofReal (q * ∫ y : Space, ‖z - y‖⁻¹ ∂ω) := by
    rw [← hlhs, mutualEnergy_comm, hrhs]
  have heq_real := congrArg ENNReal.toReal heq_enn
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_pos.le,
    ENNReal.toReal_ofReal (mul_nonneg hq.le (integral_nonneg fun _ => inv_nonneg.mpr (norm_nonneg _)))] at heq_real
  have hmul := congrArg (fun t => c⁻¹ * t) heq_real
  dsimp only at hmul
  rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul] at hmul
  rw [hmul]
  ring

/-- Complete proof of `OMA.S_mo_335325.main`. -/
theorem main_proof : ∀ (Ω : Set Space), SmoothBoundedDomain Ω →
    ∀ (q : ℝ), 0 < q → ∀ z : Space, z ∉ closure Ω →
      (∃ ν : SignedMeasure Space, IsBalayage Ω q z ν) ∧
      (∃ (ω : Measure Space) (c : ℝ), IsEquilibrium Ω ω c) ∧
      ∀ (ν : SignedMeasure Space), IsBalayage Ω q z ν →
        ∀ (ω : Measure Space) (c : ℝ), IsEquilibrium Ω ω c →
          0 ≤ ν ∧
          (ν.totalVariation Set.univ).toReal = q * c⁻¹ * ∫ y, ‖z - y‖⁻¹ ∂ω := by
  intro Ω hΩ q hq z hz
  obtain ⟨μ_bal, hbal_fin, hbal_fr, hbal_all_fin, hbal_eq⟩ := exists_balayage_measure hΩ hq hz
  have : IsFiniteMeasure μ_bal := hbal_fin
  refine ⟨?_, exists_equilibrium hΩ, ?_⟩
  · -- Existence of signed balayage `ν₀ := μ_bal.toSignedMeasure`
    refine ⟨μ_bal.toSignedMeasure, ?_, ?_⟩
    · rw [(toJordanDecomposition_toSignedMeasure μ_bal).2.2]
      exact hbal_fr
    · intro x hx
      rw [(toJordanDecomposition_toSignedMeasure μ_bal).1,
        (toJordanDecomposition_toSignedMeasure μ_bal).2.1, integral_zero_measure, sub_zero]
      change rpot μ_bal x = q * ‖x - z‖⁻¹
      rw [← toReal_pot_eq_rpot_of_lt_top (hbal_all_fin x), hbal_eq x (subset_closure hx),
        ENNReal.toReal_ofReal (by positivity)]
  · -- Positivity and exact total mass for every `IsBalayage Ω q z ν` and `IsEquilibrium Ω ω c`
    intro ν hν ω c hω
    obtain ⟨hν_nonneg, hν_tv⟩ := balayage_unique_and_nonneg hΩ hq hbal_fr hbal_eq hν
    refine ⟨hν_nonneg, ?_⟩
    rw [hν_tv]
    exact balayage_total_mass hΩ hq hz hbal_fr hbal_eq hω

end UniquenessAndMass

end Main

end MO335325

theorem OMA.solution : type_of% @OMA.S_mo_335325.main :=
  MO335325.main_proof
