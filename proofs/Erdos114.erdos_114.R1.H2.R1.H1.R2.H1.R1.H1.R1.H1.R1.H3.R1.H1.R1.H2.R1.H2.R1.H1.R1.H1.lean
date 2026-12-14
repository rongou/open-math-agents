import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib
-- Adapted from the merged proof proofs/Erdos114.erdos_114.R1.H2.R1.H1.R2.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.lean; see that file for its original credits.

/-!
Crofton arc-length identity and integrability on Ib = [-3, 3] and Mb '' Ib.
-/

namespace Erdos114B1Crofton

open Polynomial MeasureTheory Set Metric Topology Real Filter
open scoped ENNReal

/- Section 2: 1D Area Formula and 1D Crofton Formula -/

private lemma integral_abs_sin_sub (α : ℝ) :
    ∫ θ in Set.Ioo (0 : ℝ) Real.pi, |Real.sin (α - θ)| = 2 := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le]
  rw [intervalIntegral.integral_comp_sub_left (fun u => |Real.sin u|) α]
  simp only [sub_zero]
  have hper : Function.Periodic (fun u : ℝ => |Real.sin u|) Real.pi := by
    intro u
    simp [Real.sin_add_pi]
  have hshift := hper.intervalIntegral_add_eq (α - Real.pi) 0
  have h1 : α - Real.pi + Real.pi = α := by ring
  have h2 : (0 : ℝ) + Real.pi = Real.pi := by ring
  rw [h1, h2] at hshift
  rw [hshift]
  have hcongr : ∀ u ∈ Set.uIcc (0 : ℝ) Real.pi, |Real.sin u| = Real.sin u := by
    intro u hu
    rw [Set.uIcc_of_le Real.pi_pos.le] at hu
    exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hu.1 hu.2)
  rw [intervalIntegral.integral_congr hcongr, integral_sin]
  simp
  norm_num

private lemma im_exp_neg_mul (θ : ℝ) (w : ℂ) :
    (Complex.exp (-(θ : ℂ) * Complex.I) * w).im = ‖w‖ * Real.sin (Complex.arg w - θ) := by
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
  rw [show Complex.exp (-(θ : ℂ) * Complex.I) * (‖w‖ * Complex.exp (Complex.arg w * Complex.I)) =
      (‖w‖ : ℂ) * Complex.exp ((Complex.arg w - θ : ℝ) * Complex.I) by
    push_cast
    rw [sub_mul, Complex.exp_sub, neg_mul, Complex.exp_neg]
    ring]
  rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

private lemma lintegral_abs_im_exp_neg_mul (w : ℂ) :
    ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi,
      ENNReal.ofReal |(Complex.exp (-(θ : ℂ) * Complex.I) * w).im| =
      ENNReal.ofReal (2 * ‖w‖) := by
  have hpt : ∀ θ : ℝ, |(Complex.exp (-(θ : ℂ) * Complex.I) * w).im| =
      ‖w‖ * |Real.sin (Complex.arg w - θ)| := by
    intro θ
    rw [im_exp_neg_mul, abs_mul, abs_of_nonneg (norm_nonneg w)]
  simp_rw [hpt]
  have hcont : Continuous (fun θ : ℝ => ‖w‖ * |Real.sin (Complex.arg w - θ)|) :=
    continuous_const.mul (Real.continuous_sin.comp (continuous_const.sub continuous_id)).abs
  have hint : IntegrableOn (fun θ : ℝ => ‖w‖ * |Real.sin (Complex.arg w - θ)|) (Set.Ioo 0 Real.pi) :=
    hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun θ => by positivity)]
  rw [MeasureTheory.integral_const_mul, integral_abs_sin_sub, mul_comm]

private lemma det_smulRight_real (a : ℝ) :
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) a).det = a := by
  rw [ContinuousLinearMap.det]
  have hlm : ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) a) : ℝ →ₗ[ℝ] ℝ) =
      a • LinearMap.id := by
    ext
    simp [mul_comm]
  rw [hlm, LinearMap.det_smul, Module.finrank_self, pow_one, LinearMap.det_id, mul_one]

private lemma area_formula_real {f f' : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (hd : ∀ x ∈ s, HasDerivWithinAt f (f' x) s x)
    (hst : ∀ x ∈ s, f' x ≠ 0 → HasStrictDerivAt f (f' x) x) :
    ∃ g : ℝ → ℝ≥0∞, Measurable g ∧ (∀ᵐ y, g y = ((f ⁻¹' {y} ∩ s).encard : ℝ≥0∞)) ∧
      ∫⁻ y, g y = ∫⁻ x in s, ENNReal.ofReal |f' x| := by
  let L : ℝ → (ℝ →L[ℝ] ℝ) := fun x => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (f' x)
  have hLdet : ∀ x, (L x).det = f' x := fun x => det_smulRight_real (f' x)
  have hfd : ∀ x ∈ s, HasFDerivWithinAt f (L x) s x := fun x hx => (hd x hx).hasFDerivWithinAt
  obtain ⟨b, hbc, -, hb⟩ := TopologicalSpace.exists_countable_basis ℝ
  have hbne : b.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have := hb.sUnion_eq
    rw [h, sUnion_empty] at this
    exact empty_ne_univ this
  obtain ⟨e, rfl⟩ := hbc.exists_eq_range hbne
  classical
  let W : ℕ → Set ℝ := fun n => if InjOn f (s ∩ e n) then e n else ∅
  let D := disjointed W
  have hWm : ∀ n, MeasurableSet (W n) := by
    intro n
    simp only [W]
    split_ifs
    · exact (hb.isOpen (mem_range_self n)).measurableSet
    · exact MeasurableSet.empty
  have hDm : ∀ n, MeasurableSet (D n) := MeasurableSet.disjointed hWm
  have hDd : Pairwise (Function.onFun Disjoint D) := disjoint_disjointed W
  have inj : ∀ n, InjOn f (s ∩ D n) := by
    intro n
    have hsub : D n ⊆ W n := disjointed_subset W n
    simp only [W] at hsub
    split_ifs at hsub with h
    · exact h.mono (inter_subset_inter_right _ hsub)
    · rw [subset_empty_iff] at hsub
      rw [hsub, inter_empty]
      exact injOn_empty f
  have cover : ∀ x ∈ s, f' x ≠ 0 → x ∈ ⋃ n, D n := by
    intro x hx hne
    rw [iUnion_disjointed]
    have hdet : (L x).det ≠ 0 := by rw [hLdet]; exact hne
    let Llin := LinearMap.equivOfDetNeZero (L x : ℝ →ₗ[ℝ] ℝ) hdet
    let Lc : ℝ ≃L[ℝ] ℝ := Llin.toContinuousLinearEquiv
    have hL : (Lc : ℝ →L[ℝ] ℝ) = L x := by
      ext
      rfl
    have hst' : HasStrictFDerivAt f (Lc : ℝ →L[ℝ] ℝ) x := hL ▸ (hst x hx hne).hasStrictFDerivAt
    obtain ⟨v, ⟨n, rfl⟩, hxv, hvs⟩ := hb.exists_subset_of_mem_open
      hst'.mem_toOpenPartialHomeomorph_source
      (hst'.toOpenPartialHomeomorph f).open_source
    have hinj : InjOn f (s ∩ e n) := by
      have := (hst'.toOpenPartialHomeomorph f).injOn
      rw [HasStrictFDerivAt.toOpenPartialHomeomorph_coe] at this
      exact this.mono (inter_subset_right.trans hvs)
    refine mem_iUnion.2 ⟨n, ?_⟩
    simp only [W, if_pos hinj]
    exact hxv
  let s0 := s \ ⋃ n, D n
  have hs0 : ∀ x ∈ s0, (L x).det = 0 := by
    intro x hx
    rw [hLdet]
    by_contra h
    exact hx.2 (cover x hx.1 h)
  have hnull : volume (f '' s0) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun x hx => (hfd x hx.1).mono sdiff_subset) hs0
  have himm : ∀ n, MeasurableSet (f '' (s ∩ D n)) := fun n =>
    measurable_image_of_fderivWithin (hs.inter (hDm n))
      (fun x hx => (hfd x hx.1).mono inter_subset_left) (inj n)
  refine ⟨fun y => ∑' n, (f '' (s ∩ D n)).indicator 1 y, ?_, ?_, ?_⟩
  · exact Measurable.tsum fun n => measurable_one.indicator (himm n)
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with y hy
    have hpiece : ∀ n, ((f ⁻¹' {y} ∩ (s ∩ D n)).encard : ℝ≥0∞) =
        (f '' (s ∩ D n)).indicator 1 y := by
      intro n
      by_cases hyn : y ∈ f '' (s ∩ D n)
      · obtain ⟨x, hx, rfl⟩ := hyn
        have : f ⁻¹' {f x} ∩ (s ∩ D n) = {x} := by
          ext z
          simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
          constructor
          · rintro ⟨hz, hzs⟩
            exact inj n hzs hx hz
          · rintro rfl
            exact ⟨rfl, hx⟩
        rw [this, indicator_of_mem (mem_image_of_mem f hx)]
        simp
      · have : f ⁻¹' {y} ∩ (s ∩ D n) = ∅ := by
          ext z
          simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false,
            iff_false, not_and]
          intro hz hzs hzD
          exact hyn ⟨z, ⟨hzs, hzD⟩, hz⟩
        rw [this, indicator_of_notMem hyn]
        simp
    have hfin : ∀ n, (f ⁻¹' {y} ∩ (s ∩ D n)).Finite := by
      intro n
      refine Set.Subsingleton.finite ?_
      intro a ha c hc
      exact inj n ha.2 hc.2 (ha.1.trans hc.1.symm)
    have hU : f ⁻¹' {y} ∩ s = ⋃ n, (f ⁻¹' {y} ∩ (s ∩ D n)) := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_iUnion]
      constructor
      · rintro ⟨hxy, hxs⟩
        by_cases hx : x ∈ ⋃ n, D n
        · obtain ⟨n, hn⟩ := mem_iUnion.1 hx
          exact ⟨n, hxy, hxs, hn⟩
        · exact absurd ⟨x, ⟨hxs, hx⟩, hxy⟩ hy
      · rintro ⟨n, hxy, hxs, -⟩
        exact ⟨hxy, hxs⟩
    have hUm : MeasurableSet (⋃ n, (f ⁻¹' {y} ∩ (s ∩ D n))) :=
      MeasurableSet.iUnion fun n => (hfin n).measurableSet
    rw [hU, ← Measure.count_apply hUm, measure_iUnion _ fun n => (hfin n).measurableSet]
    · refine tsum_congr fun n => ?_
      rw [Measure.count_apply (hfin n).measurableSet, hpiece]
    · intro i j hij
      exact (hDd hij).mono (fun z hz => hz.2.2) (fun z hz => hz.2.2)
  · rw [lintegral_tsum fun n => (measurable_one.indicator (himm n)).aemeasurable]
    simp_rw [lintegral_indicator_one (himm _)]
    rw [← lintegral_inter_add_sdiff _ s (MeasurableSet.iUnion hDm)]
    have h0 : ∫⁻ x in s \ ⋃ n, D n, ENNReal.ofReal |f' x| = 0 := by
      rw [setLIntegral_congr_fun (hs.diff (MeasurableSet.iUnion hDm))
        (g := fun _ => 0) (fun x hx => by have := hs0 x hx; rw [hLdet] at this; simp [this])]
      simp
    rw [h0, add_zero, inter_iUnion, lintegral_iUnion (fun n => hs.inter (hDm n))]
    · refine tsum_congr fun n => ?_
      have hdet_eq : ∫⁻ x in s ∩ D n, ENNReal.ofReal |f' x| =
          ∫⁻ x in s ∩ D n, ENNReal.ofReal |(L x).det| :=
        setLIntegral_congr_fun (hs.inter (hDm n)) (fun x _ => by rw [hLdet])
      rw [hdet_eq, lintegral_abs_det_fderiv_eq_addHaar_image volume (hs.inter (hDm n))
        (fun x hx => (hfd x hx.1).mono inter_subset_left) (inj n)]
    · intro i j hij
      exact (hDd hij).mono inter_subset_right inter_subset_right

private lemma lintegral_encard_curve_proj {γ γ' : ℝ → ℂ} {s : Set ℝ} (hs : MeasurableSet s)
    (hγ : ∀ r ∈ s, HasStrictDerivAt γ (γ' r) r) (θ : ℝ) :
    AEMeasurable (fun h : ℝ =>
      (({r ∈ s | (Complex.exp (-(θ : ℂ) * Complex.I) * γ r).im = h}).encard : ℝ≥0∞)) volume ∧
    ∫⁻ h : ℝ, (({r ∈ s | (Complex.exp (-(θ : ℂ) * Complex.I) * γ r).im = h}).encard : ℝ≥0∞) =
      ∫⁻ r in s, ENNReal.ofReal |(Complex.exp (-(θ : ℂ) * Complex.I) * γ' r).im| := by
  let f : ℝ → ℝ := fun r => (Complex.exp (-(θ : ℂ) * Complex.I) * γ r).im
  let f' : ℝ → ℝ := fun r => (Complex.exp (-(θ : ℂ) * Complex.I) * γ' r).im
  have hst : ∀ r ∈ s, HasStrictDerivAt f (f' r) r := by
    intro r hr
    have h1 : HasStrictDerivAt (fun t : ℝ => Complex.exp (-(θ : ℂ) * Complex.I) * γ t)
        (Complex.exp (-(θ : ℂ) * Complex.I) * γ' r) r :=
      (hγ r hr).const_mul (Complex.exp (-(θ : ℂ) * Complex.I))
    exact Complex.imCLM.hasStrictFDerivAt.comp_hasStrictDerivAt r h1
  obtain ⟨g, hgm, hgae, hge⟩ := area_formula_real hs
    (fun r hr => (hst r hr).hasDerivAt.hasDerivWithinAt)
    (fun r hr _ => hst r hr)
  have hgae' : g =ᵐ[volume] fun h : ℝ =>
      (({r ∈ s | (Complex.exp (-(θ : ℂ) * Complex.I) * γ r).im = h}).encard : ℝ≥0∞) := by
    filter_upwards [hgae] with h hh
    rw [hh]
    congr 2
    ext r
    simp [f, and_comm]
  refine ⟨hgm.aemeasurable.congr hgae', ?_⟩
  rw [← hge]
  exact lintegral_congr_ae hgae'.symm

private lemma crofton_1d_curve {γ γ' : ℝ → ℂ} {s : Set ℝ} (hs : MeasurableSet s)
    (hγ : ∀ r ∈ s, HasStrictDerivAt γ (γ' r) r) (hγ'_cont : ContinuousOn γ' s) :
    ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi,
      ∫⁻ h : ℝ, (({r ∈ s | (Complex.exp (-(θ : ℂ) * Complex.I) * γ r).im = h}).encard : ℝ≥0∞) =
      2 * ∫⁻ r in s, ENNReal.ofReal ‖γ' r‖ := by
  simp_rw [fun θ => (lintegral_encard_curve_proj hs hγ θ).2]
  have hmeas : AEMeasurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal |(Complex.exp (-(p.1 : ℂ) * Complex.I) * γ' p.2).im|)
      ((volume.restrict (Set.Ioo (0 : ℝ) Real.pi)).prod (volume.restrict s)) := by
    have hcont : ContinuousOn (fun p : ℝ × ℝ =>
        ENNReal.ofReal |(Complex.exp (-(p.1 : ℂ) * Complex.I) * γ' p.2).im|)
        ((Set.Ioo (0 : ℝ) Real.pi) ×ˢ s) := by
      refine ENNReal.continuous_ofReal.comp_continuousOn ?_
      refine continuous_abs.comp_continuousOn ?_
      refine Complex.continuous_im.comp_continuousOn ?_
      refine ContinuousOn.mul ?_ (hγ'_cont.comp continuousOn_snd fun p hp => hp.2)
      exact (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp continuous_fst).neg.mul continuous_const)).continuousOn
    have hprod_meas : MeasurableSet ((Set.Ioo (0 : ℝ) Real.pi) ×ˢ s) :=
      measurableSet_Ioo.prod hs
    have hrest : (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)).prod (volume.restrict s) =
        volume.restrict ((Set.Ioo (0 : ℝ) Real.pi) ×ˢ s) := by
      rw [Measure.volume_eq_prod, Measure.prod_restrict]
    rw [hrest]
    exact hcont.aemeasurable hprod_meas
  rw [lintegral_lintegral_swap hmeas]
  simp_rw [lintegral_abs_im_exp_neg_mul]
  have h2 : ∀ r : ℝ, ENNReal.ofReal (2 * ‖γ' r‖) = 2 * ENNReal.ofReal ‖γ' r‖ := fun r => by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  simp_rw [h2]
  rw [lintegral_const_mul' 2 _ (by simp)]

/- Section 3: Polynomial root branches on regular real open intervals -/

private noncomputable def complexMulEquiv (c : ℂ) (hc : c ≠ 0) : ℂ ≃L[ℝ] ℂ :=
  (ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 c hc)).restrictScalars ℝ

private lemma hasStrictFDerivAt_of_complex_hasStrictDerivAt {f : ℂ → ℂ} {f' z : ℂ}
    (hf : HasStrictDerivAt f f' z) (hne : f' ≠ 0) :
    HasStrictFDerivAt f (complexMulEquiv f' hne : ℂ →L[ℝ] ℂ) z := by
  have h1 : HasStrictFDerivAt f ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) f').restrictScalars ℝ) z :=
    hf.hasStrictFDerivAt.restrictScalars ℝ
  convert h1 using 1
  ext v
  simp [complexMulEquiv, mul_comm]

private lemma poly_derivative_ne_zero {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) : Q.derivative ≠ 0 := by
  intro h0
  have hsub : n - 1 + 1 = n := by omega
  have hc : (derivative Q).coeff (n - 1) = (n : ℂ) := by
    have h1 : (derivative Q).coeff (n - 1) = Q.coeff n * (n : ℂ) := by
      rw [Polynomial.coeff_derivative, hsub]
      have hcast : ((n - 1 : ℕ) : ℂ) + 1 = (n : ℂ) := by exact_mod_cast hsub
      rw [hcast]
    rw [h1, ← hQd, hQm.coeff_natDegree, one_mul]
  rw [h0, Polynomial.coeff_zero] at hc
  exact Nat.cast_ne_zero.mpr (by omega) hc.symm

private lemma poly_norm_bound_of_eval_le {Q : ℂ[X]} (hQm : Q.Monic) (hQd : 1 ≤ Q.natDegree)
    (M : ℝ) (hM : 0 ≤ M) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, ‖Q.eval z‖ ≤ M → ‖z‖ ≤ R := by
  set n := Q.natDegree
  set K := ∑ k ∈ Finset.range n, ‖Q.coeff k‖
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨max 1 (M + K + 1), by positivity, fun z hz => ?_⟩
  by_contra hgt
  push Not at hgt
  have hz1 : 1 ≤ ‖z‖ := le_of_lt ((le_max_left _ _).trans_lt hgt)
  have hzMK : M + K + 1 < ‖z‖ := (le_max_right _ _).trans_lt hgt
  have hsum : Q.eval z = z ^ n + ∑ k ∈ Finset.range n, Q.coeff k * z ^ k := by
    have h := congr_arg (Polynomial.eval z) hQm.as_sum
    simpa [n, Polynomial.eval_finsetSum] using h
  have hle : ‖z ^ n‖ ≤ ‖Q.eval z‖ + ∑ k ∈ Finset.range n, ‖Q.coeff k * z ^ k‖ := by
    calc ‖z ^ n‖
        = ‖Q.eval z - ∑ k ∈ Finset.range n, Q.coeff k * z ^ k‖ := by rw [hsum, add_sub_cancel_right]
      _ ≤ ‖Q.eval z‖ + ‖∑ k ∈ Finset.range n, Q.coeff k * z ^ k‖ := norm_sub_le _ _
      _ ≤ ‖Q.eval z‖ + ∑ k ∈ Finset.range n, ‖Q.coeff k * z ^ k‖ := by
          gcongr; exact norm_sum_le _ _
  have hterm : ∑ k ∈ Finset.range n, ‖Q.coeff k * z ^ k‖ ≤ K * ‖z‖ ^ (n - 1) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 (Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)))
      (norm_nonneg _)
  have hpow1 : (1 : ℝ) ≤ ‖z‖ ^ (n - 1) := one_le_pow₀ hz1
  have hpow : ‖z‖ ^ n = ‖z‖ * ‖z‖ ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
  rw [norm_pow, hpow] at hle
  nlinarith

private lemma poly_roots_sub_C_nodup {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]}
    (hQd : Q.natDegree = n) {w : ℂ}
    (hreg : ∀ z : ℂ, Q.eval z = w → Q.derivative.eval z ≠ 0) :
    (Q - C w).roots.Nodup ∧ (Q - C w).roots.card = n := by
  have hdeg : (Q - C w).natDegree = n := by
    rw [sub_eq_add_neg, ← Polynomial.C_neg]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact hQd
    · rw [Polynomial.natDegree_C]; omega
  have hne : Q - C w ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  have hcard : (Q - C w).roots.card = n := by
    rw [← hdeg]
    exact (IsAlgClosed.splits (Q - C w)).natDegree_eq_card_roots.symm
  refine ⟨?_, hcard⟩
  rw [Multiset.nodup_iff_count_le_one]
  intro z
  rw [Polynomial.count_roots]
  by_contra hgt
  push Not at hgt
  have hmul : 2 ≤ (Q - C w).rootMultiplicity z := hgt
  have hdvd : (X - C z) ^ 2 ∣ Q - C w :=
    (Polynomial.le_rootMultiplicity_iff hne).1 hmul
  obtain ⟨q, hq⟩ := hdvd
  have hqz : Q.eval z = w := by
    have h0 := congr_arg (Polynomial.eval z) hq
    simp at h0
    exact sub_eq_zero.mp h0
  have hd := congr_arg Polynomial.derivative hq
  simp only [Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero,
    Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X,
    mul_one] at hd
  have hdz := congr_arg (Polynomial.eval z) hd
  simp at hdz
  exact hreg z hqz hdz

private lemma poly_regular_roots_equiv {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]}
    (hQd : Q.natDegree = n) {w : ℂ}
    (hreg : ∀ z : ℂ, Q.eval z = w → Q.derivative.eval z ≠ 0) :
    ∃ z : Fin n → ℂ, Function.Injective z ∧
      (∀ j, Q.eval (z j) = w) ∧
      (∀ u : ℂ, Q.eval u = w → ∃ j, z j = u) ∧
      ((Q - C w).roots.map (fun u => (‖Q.derivative.eval u‖)⁻¹)).sum =
        ∑ j : Fin n, (‖Q.derivative.eval (z j)‖)⁻¹ := by
  obtain ⟨hnodup, hcard⟩ := poly_roots_sub_C_nodup hn hQd hreg
  have hne : Q - C w ≠ 0 := by
    intro h0
    rw [h0, Polynomial.roots_zero, Multiset.card_zero] at hcard
    omega
  obtain ⟨l, hl⟩ := Quotient.exists_rep (Q - C w).roots
  have hl' : (l : Multiset ℂ) = (Q - C w).roots := hl
  have hlen : l.length = n := by
    have : (l : Multiset ℂ).card = n := by rw [hl', hcard]
    simpa using this
  have hlnodup : l.Nodup := by
    rw [← Multiset.coe_nodup, hl']
    exact hnodup
  let z : Fin n → ℂ := fun j => l[j.1]'(by omega)
  have hofFn : (List.ofFn z : Multiset ℂ) = (Q - C w).roots := by
    rw [← hl']
    congr 1
    apply List.ext_getElem
    · simp [hlen]
    · intro i h1 h2
      simp [z]
  have hinj : Function.Injective z := by
    intro i j hij
    have h1 : (⟨i.1, by omega⟩ : Fin l.length) = ⟨j.1, by omega⟩ :=
      List.nodup_iff_injective_getElem.mp hlnodup hij
    exact Fin.ext (by simpa using congr_arg Fin.val h1)
  have heval : ∀ j, Q.eval (z j) = w := by
    intro j
    have hmem : z j ∈ (Q - C w).roots := by
      rw [← hofFn]
      exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨j, rfl⟩)
    rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def, Polynomial.eval_sub,
      Polynomial.eval_C, sub_eq_zero] at hmem
    exact hmem
  have hsurj : ∀ u : ℂ, Q.eval u = w → ∃ j, z j = u := by
    intro u hu
    have hmem : u ∈ (Q - C w).roots := by
      rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_C, hu, sub_self]
    rw [← hofFn] at hmem
    exact List.mem_ofFn.mp (Multiset.mem_coe.mp hmem)
  have hsum : ((Q - C w).roots.map (fun u => (‖Q.derivative.eval u‖)⁻¹)).sum =
      ∑ j : Fin n, (‖Q.derivative.eval (z j)‖)⁻¹ := by
    rw [← hofFn]
    simp [List.map_ofFn, List.sum_ofFn]
  exact ⟨z, hinj, heval, hsurj, hsum⟩

private lemma poly_hasStrictDerivAt (Q : ℂ[X]) (z : ℂ) :
    HasStrictDerivAt (fun w : ℂ => Q.eval w) (Q.derivative.eval z) z := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    have h := hp.add hq
    have hfun : (fun w : ℂ => (p + q).eval w) = (fun w : ℂ => p.eval w + q.eval w) := by
      ext w; exact Polynomial.eval_add
    rw [hfun, Polynomial.derivative_add, Polynomial.eval_add]
    exact h
  | monomial k a =>
    have hpow : HasStrictDerivAt (fun w : ℂ => w ^ k) ((k : ℂ) * z ^ (k - 1)) z :=
      hasStrictDerivAt_pow k z
    have hmul := hpow.const_mul a
    have hfun : (fun w : ℂ => (monomial k a).eval w) = (fun w : ℂ => a * w ^ k) := by
      ext w; exact Polynomial.eval_monomial
    have hder : (derivative (monomial k a)).eval z = a * ((k : ℂ) * z ^ (k - 1)) := by
      rw [Polynomial.derivative_monomial, Polynomial.eval_monomial]
      ring
    rw [hfun, hder]
    exact hmul


private lemma local_branches_at_reg_curve {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) {curve : ℝ → ℂ} (hc_cont : Continuous curve)
    {a b r₀ : ℝ} (hr₀ : r₀ ∈ Ioo a b)
    (hreg : ∀ z : ℂ, Q.eval z = curve r₀ → Q.derivative.eval z ≠ 0) :
    ∃ (δ : ℝ) (ψ : Fin n → ℝ → ℂ), 0 < δ ∧ Ioo (r₀ - δ) (r₀ + δ) ⊆ Ioo a b ∧
      (∀ j, ContinuousOn (ψ j) (Ioo (r₀ - δ) (r₀ + δ))) ∧
      (∀ j, ∀ r ∈ Ioo (r₀ - δ) (r₀ + δ), Q.eval (ψ j r) = curve r) ∧
      (∀ r ∈ Ioo (r₀ - δ) (r₀ + δ), Function.Injective (fun j => ψ j r)) ∧
      (∀ r ∈ Ioo (r₀ - δ) (r₀ + δ), ∀ z : ℂ, Q.eval z = curve r → ∃ j, ψ j r = z) := by
  obtain ⟨z, hinj, heval, hsurj, -⟩ := poly_regular_roots_equiv hn hQd hreg
  let hf : ∀ j : Fin n, HasStrictFDerivAt (fun w => Q.eval w)
      (complexMulEquiv (Q.derivative.eval (z j)) (hreg (z j) (heval j)) : ℂ →L[ℝ] ℂ) (z j) :=
    fun j => hasStrictFDerivAt_of_complex_hasStrictDerivAt
      (poly_hasStrictDerivAt Q (z j)) (hreg (z j) (heval j))
  let e : Fin n → OpenPartialHomeomorph ℂ ℂ := fun j =>
    (hf j).toOpenPartialHomeomorph (fun w => Q.eval w)
  have he_src : ∀ j, z j ∈ (e j).source := fun j =>
    (hf j).mem_toOpenPartialHomeomorph_source
  have he_coe : ∀ j w, e j w = Q.eval w := fun j w =>
    congr_fun (hf j).toOpenPartialHomeomorph_coe w
  have he_symm_apply : ∀ j w, w ∈ (e j).target → Q.eval ((e j).symm w) = w := fun j w hw => by
    rw [← he_coe j ((e j).symm w)]
    exact (e j).right_inv hw
  have hε_exists : ∃ ε : ℝ, 0 < ε ∧
      (∀ j, ball (z j) ε ⊆ (e j).source) ∧
      (∀ i j, i ≠ j → Disjoint (ball (z i) ε) (ball (z j) ε)) := by
    have hε1 : ∀ j, ∃ ε > 0, ball (z j) ε ⊆ (e j).source := fun j =>
      Metric.isOpen_iff.mp (e j).open_source (z j) (he_src j)
    choose ε1 hε1_pos hε1_sub using hε1
    have hpair : ∀ i j : Fin n, ∃ d > 0, i ≠ j → d ≤ dist (z i) (z j) / 2 := by
      intro i j
      by_cases h : i = j
      · exact ⟨1, zero_lt_one, fun hne => absurd h hne⟩
      · refine ⟨dist (z i) (z j) / 2, by positivity [dist_pos.mpr (hinj.ne h)], fun _ => le_rfl⟩
    choose d hd_pos hd_le using hpair
    have hne_fin : (Finset.univ : Finset (Fin n)).Nonempty := by
      have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      exact Finset.univ_nonempty
    let ε_src := (Finset.univ.image ε1).min' (hne_fin.image _)
    let ε_sep := ((Finset.univ ×ˢ Finset.univ).image (fun p : Fin n × Fin n => d p.1 p.2)).min'
      ((hne_fin.product hne_fin).image _)
    have hε_src_pos : 0 < ε_src := by
      rw [Finset.lt_min'_iff]
      rintro y hy
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
      exact hε1_pos j
    have hε_sep_pos : 0 < ε_sep := by
      rw [Finset.lt_min'_iff]
      rintro y hy
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hy
      exact hd_pos p.1 p.2
    refine ⟨min ε_src ε_sep, lt_min hε_src_pos hε_sep_pos, ?_, ?_⟩
    · intro j
      refine (Metric.ball_subset_ball ?_).trans (hε1_sub j)
      exact (min_le_left _ _).trans (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    · intro i j hij
      rw [Set.disjoint_left]
      intro w hwi hwj
      have h1 : min ε_src ε_sep ≤ dist (z i) (z j) / 2 :=
        ((min_le_right _ _).trans (Finset.min'_le _ _
          (Finset.mem_image_of_mem (fun p : Fin n × Fin n => d p.1 p.2)
            (Finset.mem_univ (i, j))))).trans (hd_le i j hij)
      have htri := dist_triangle (z i) w (z j)
      rw [dist_comm w (z j)] at htri
      simp only [Metric.mem_ball, dist_comm w] at hwi hwj
      linarith
  obtain ⟨ε, hε_pos, hε_sub, hε_disj⟩ := hε_exists
  let Uj : Fin n → Set ℂ := fun j => (e j).target ∩ (e j).symm ⁻¹' ball (z j) ε
  have hUj_open : ∀ j, IsOpen (Uj j) := fun j =>
    (e j).continuousOn_symm.isOpen_inter_preimage (e j).open_target Metric.isOpen_ball
  have hUj_mem : ∀ j, curve r₀ ∈ Uj j := fun j => by
    have ht : curve r₀ ∈ (e j).target := by
      rw [← heval j, ← he_coe j]
      exact (e j).map_source (he_src j)
    refine ⟨ht, ?_⟩
    show (e j).symm (curve r₀) ∈ ball (z j) ε
    rw [← heval j, ← he_coe j, (e j).left_inv (he_src j)]
    exact Metric.mem_ball_self hε_pos
  have hU_open : IsOpen (⋂ j : Fin n, Uj j) := isOpen_iInter_of_finite hUj_open
  have hU_mem : curve r₀ ∈ ⋂ j : Fin n, Uj j := Set.mem_iInter.mpr hUj_mem
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.isOpen_iff.mp hU_open (curve r₀) hU_mem
  obtain ⟨R, hR_pos, hR_bound⟩ := poly_norm_bound_of_eval_le hQm (by omega) (‖curve r₀‖ + 1) (by positivity)
  let K : Set ℂ := closedBall 0 R \ ⋃ j : Fin n, ball (z j) ε
  have hK_comp : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) R).diff (isOpen_iUnion fun j => Metric.isOpen_ball)
  have hδ₂_exists : ∃ δ₂ > 0, ∀ w ∈ K, δ₂ ≤ ‖Q.eval w - curve r₀‖ := by
    by_cases hKne : K.Nonempty
    · obtain ⟨w₀, hw₀K, hw₀min⟩ := hK_comp.exists_isMinOn hKne
        ((Q.continuous.sub continuous_const).norm.continuousOn)
      have hw₀_pos : 0 < ‖Q.eval w₀ - curve r₀‖ := by
        rw [norm_pos_iff, sub_ne_zero]
        intro heq
        obtain ⟨j, hj⟩ := hsurj w₀ heq
        exact hw₀K.2 (Set.mem_iUnion.mpr ⟨j, by rw [← hj]; exact Metric.mem_ball_self hε_pos⟩)
      exact ⟨‖Q.eval w₀ - curve r₀‖, hw₀_pos, fun w hw => hw₀min hw⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      exact ⟨1, zero_lt_one, fun w hw => by rw [hKne] at hw; exact hw.elim⟩
  obtain ⟨δ₂, hδ₂_pos, hδ₂_le⟩ := hδ₂_exists
  obtain ⟨δc, hδc_pos, hδc⟩ :=
    Metric.continuousAt_iff.mp hc_cont.continuousAt (min δ₁ (min δ₂ 1)) (by positivity)
  let δ := min (min (r₀ - a) (b - r₀)) δc
  have hδ_pos : 0 < δ := by
    have ha : 0 < r₀ - a := sub_pos.mpr hr₀.1
    have hb : 0 < b - r₀ := sub_pos.mpr hr₀.2
    positivity
  have hcdist : ∀ r ∈ Ioo (r₀ - δ) (r₀ + δ), ‖curve r - curve r₀‖ < min δ₁ (min δ₂ 1) := by
    intro r hr
    have h1 : dist r r₀ < δc := by
      rw [Real.dist_eq]
      have hlt : |r - r₀| < δ := abs_sub_lt_iff.mpr ⟨by linarith [hr.2], by linarith [hr.1]⟩
      exact lt_of_lt_of_le hlt (min_le_right _ _)
    simpa [Complex.dist_eq] using hδc h1
  let ψ : Fin n → ℝ → ℂ := fun j r => (e j).symm (curve r)
  have hmemU : ∀ r ∈ Ioo (r₀ - δ) (r₀ + δ), curve r ∈ ⋂ j : Fin n, Uj j := by
    intro r hr
    apply hδ₁_sub
    rw [Metric.mem_ball, Complex.dist_eq]
    exact lt_of_lt_of_le (hcdist r hr) (min_le_left _ _)
  refine ⟨δ, ψ, hδ_pos, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    have h1 : δ ≤ r₀ - a := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : δ ≤ b - r₀ := (min_le_left _ _).trans (min_le_right _ _)
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  · intro j
    have hmap : MapsTo curve (Ioo (r₀ - δ) (r₀ + δ)) (e j).target :=
      fun r hr => (Set.mem_iInter.mp (hmemU r hr) j).1
    exact (e j).continuousOn_symm.comp hc_cont.continuousOn hmap
  · intro j r hr
    exact he_symm_apply j (curve r) (Set.mem_iInter.mp (hmemU r hr) j).1
  · intro r hr i j hij
    by_contra hne
    have hi : ψ i r ∈ ball (z i) ε := (Set.mem_iInter.mp (hmemU r hr) i).2
    have hj : ψ j r ∈ ball (z j) ε := (Set.mem_iInter.mp (hmemU r hr) j).2
    dsimp only at hij
    rw [hij] at hi
    exact Set.disjoint_left.mp (hε_disj i j hne) hi hj
  · intro r hr w hw
    have hdist : ‖Q.eval w - curve r₀‖ < min δ₂ 1 := by
      rw [hw]
      exact lt_of_lt_of_le (hcdist r hr) (min_le_right _ _)
    have hwR : w ∈ closedBall (0 : ℂ) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      apply hR_bound
      rw [hw]
      have hlt1 : ‖curve r - curve r₀‖ < 1 := by
        have := lt_of_lt_of_le hdist (min_le_right _ _)
        rwa [hw] at this
      have htri := norm_sub_norm_le (curve r) (curve r₀)
      linarith
    have hw_union : w ∈ ⋃ j : Fin n, ball (z j) ε := by
      by_contra hnot
      have := hδ₂_le w ⟨hwR, hnot⟩
      linarith [lt_of_lt_of_le hdist (min_le_left _ _)]
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hw_union
    refine ⟨j, ?_⟩
    have hw_src : w ∈ (e j).source := hε_sub j hj
    dsimp [ψ]
    rw [← hw, ← he_coe j w, (e j).left_inv hw_src]

private lemma clopen_subset_eq_univ_of_isPreconnected {X : Type*} [TopologicalSpace X]
    {S : Set X} (hS : IsPreconnected S) {A : Set S} (hA : IsClopen A) (hne : A.Nonempty) :
    A = Set.univ := by
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS
  exact hA.eq_univ hne


private lemma unique_lift_on_uIcc_curve {Q : ℂ[X]} {curve : ℝ → ℂ} {a b r₀ c : ℝ}
    (hr₀ : r₀ ∈ Ioo a b) (hc : c ∈ Ioo a b)
    (hreg : ∀ r ∈ Ioo a b, ∀ z : ℂ, Q.eval z = curve r → Q.derivative.eval z ≠ 0)
    {u v : ℝ → ℂ} (hu : ContinuousOn u (uIcc r₀ c)) (hv : ContinuousOn v (uIcc r₀ c))
    (hQu : ∀ r ∈ uIcc r₀ c, Q.eval (u r) = curve r)
    (hQv : ∀ r ∈ uIcc r₀ c, Q.eval (v r) = curve r)
    (heq₀ : u r₀ = v r₀) :
    ∀ r ∈ uIcc r₀ c, u r = v r := by
  let S : Set ℝ := uIcc r₀ c
  have hS_sub : S ⊆ Ioo a b := by
    intro r hr
    rw [Set.mem_uIcc] at hr
    rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨lt_of_lt_of_le hr₀.1 h1, lt_of_le_of_lt h2 hc.2⟩
    · exact ⟨lt_of_lt_of_le hc.1 h1, lt_of_le_of_lt h2 hr₀.2⟩
  have hA_closed : IsClosed {r : S | u r.1 = v r.1} := by
    have hcu : Continuous (fun r : S => u r.1) := continuousOn_iff_continuous_domRestrict.mp hu
    have hcv : Continuous (fun r : S => v r.1) := continuousOn_iff_continuous_domRestrict.mp hv
    exact isClosed_eq hcu hcv
  have hA_open : IsOpen {r : S | u r.1 = v r.1} := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨r, hrS⟩ heq
    have hne : Q.derivative.eval (u r) ≠ 0 := hreg r (hS_sub hrS) (u r) (hQu r hrS)
    let hf := hasStrictFDerivAt_of_complex_hasStrictDerivAt (poly_hasStrictDerivAt Q (u r)) hne
    let e := hf.toOpenPartialHomeomorph (fun w => Q.eval w)
    have hsrc : u r ∈ e.source := hf.mem_toOpenPartialHomeomorph_source
    have hcu : Continuous (fun t : S => u t.1) := continuousOn_iff_continuous_domRestrict.mp hu
    have hcv : Continuous (fun t : S => v t.1) := continuousOn_iff_continuous_domRestrict.mp hv
    have hnbhd : {t : S | u t.1 ∈ e.source ∧ v t.1 ∈ e.source} ∈ 𝓝 (⟨r, hrS⟩ : S) := by
      refine Filter.inter_mem ?_ ?_
      · exact hcu.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hsrc)
      · exact hcv.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds (by rw [← heq]; exact hsrc))
    refine Filter.mem_of_superset hnbhd ?_
    rintro ⟨t, htS⟩ ⟨htu, htv⟩
    have hcoe : ∀ w, e w = Q.eval w := fun w => congr_fun hf.toOpenPartialHomeomorph_coe w
    exact e.injOn htu htv (by rw [hcoe, hcoe, hQu t htS, hQv t htS])
  have huniv : {r : S | u r.1 = v r.1} = Set.univ :=
    clopen_subset_eq_univ_of_isPreconnected isPreconnected_uIcc ⟨hA_closed, hA_open⟩
      ⟨⟨r₀, left_mem_uIcc⟩, heq₀⟩
  intro r hr
  have : (⟨r, hr⟩ : S) ∈ ({t : S | u t.1 = v t.1} : Set S) := by rw [huniv]; trivial
  exact this


private lemma exists_branches_on_Ioo_curve {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) {curve curve' : ℝ → ℂ}
    (hc_deriv : ∀ r : ℝ, HasStrictDerivAt curve (curve' r) r)
    {a b : ℝ} (hab : a < b)
    (hreg : ∀ r ∈ Ioo a b, ∀ z : ℂ, Q.eval z = curve r → Q.derivative.eval z ≠ 0) :
    ∃ γ : Fin n → ℝ → ℂ,
      (∀ j, ∀ r ∈ Ioo a b, Q.eval (γ j r) = curve r) ∧
      (∀ j, ∀ r ∈ Ioo a b, HasStrictDerivAt (γ j) ((Q.derivative.eval (γ j r))⁻¹ * curve' r) r) ∧
      (∀ r ∈ Ioo a b, Function.Injective (fun j => γ j r)) ∧
      (∀ r ∈ Ioo a b, ∀ z : ℂ, Q.eval z = curve r → ∃ j, γ j r = z) := by
  have hc_cont : Continuous curve := continuous_iff_continuousAt.mpr fun r => (hc_deriv r).hasDerivAt.continuousAt
  set r₀ : ℝ := (a + b) / 2 with hr₀_def
  have hr₀ : r₀ ∈ Ioo a b := ⟨by linarith [hr₀_def], by linarith [hr₀_def]⟩
  obtain ⟨z₀, hz₀_inj, hz₀_eval, -, -⟩ := poly_regular_roots_equiv (by omega) hQd (hreg r₀ hr₀)
  let Good : ℝ → Prop := fun c =>
    ∃ γ : Fin n → ℝ → ℂ, (∀ j, γ j r₀ = z₀ j) ∧
      (∀ j, ContinuousOn (γ j) (uIcc r₀ c)) ∧
      (∀ j, ∀ r ∈ uIcc r₀ c, Q.eval (γ j r) = curve r)
  have hGood_r₀ : Good r₀ :=
    ⟨fun j _ => z₀ j, fun _ => rfl, fun _ => continuousOn_const, fun j r hr => by
      rw [uIcc_self, Set.mem_singleton_iff] at hr; rw [hr]; exact hz₀_eval j⟩
  have hstep : ∀ c ∈ Ioo a b, ∀ c' ∈ Ioo a b, Good c →
      (∃ ψ : Fin n → ℝ → ℂ,
        (∀ j, ContinuousOn (ψ j) (uIcc c c')) ∧
        (∀ j, ∀ r ∈ uIcc c c', Q.eval (ψ j r) = curve r) ∧
        (∀ z : ℂ, Q.eval z = curve c → ∃ k, ψ k c = z)) →
      Good c' := by
    intro c hc c' hc' ⟨γ, hγ0, hγc, hγQ⟩ ⟨ψ, hψc, hψQ, hψsurj⟩
    have hmatch : ∀ j : Fin n, ∃ k : Fin n, ψ k c = γ j c := fun j =>
      hψsurj (γ j c) (hγQ j c right_mem_uIcc)
    choose perm hperm using hmatch
    classical
    let γ' : Fin n → ℝ → ℂ := fun j r => if r ∈ uIcc r₀ c then γ j r else ψ (perm j) r
    have hsub : uIcc r₀ c' ⊆ uIcc r₀ c ∪ uIcc c c' := by
      intro r hr
      rw [Set.mem_uIcc] at hr
      by_cases hrc : r ∈ uIcc r₀ c
      · exact Or.inl hrc
      · refine Or.inr ?_
        rw [Set.mem_uIcc] at hrc ⊢
        push Not at hrc
        rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨(hrc.1 h1).le, h2⟩
        · have hrc_lt : r < c := by
            by_contra hge; push Not at hge
            exact not_lt.mpr h2 (hrc.2 hge)
          exact Or.inr ⟨h1, hrc_lt.le⟩
    refine ⟨γ', ?_, ?_, ?_⟩
    · intro j
      simp [γ', left_mem_uIcc, hγ0 j]
    · intro j
      have hcont_u : ContinuousOn (γ' j) (uIcc r₀ c ∪ uIcc c c') := by
        have h1 : ContinuousOn (γ' j) (uIcc r₀ c) :=
          (hγc j).congr fun r hr => by simp [γ', hr]
        have h2 : ContinuousOn (γ' j) (uIcc c c') := by
          refine (hψc (perm j)).congr fun r hr => ?_
          dsimp [γ']
          split_ifs with hrc
          · have hsub_inter : uIcc c r ⊆ uIcc r₀ c ∧ uIcc c r ⊆ uIcc c c' := by
              constructor
              · intro t ht
                rw [Set.mem_uIcc] at ht hrc ⊢
                rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · rcases hrc with ⟨h3, h4⟩ | ⟨h3, h4⟩
                  · exact Or.inl ⟨by linarith, by linarith⟩
                  · exact Or.inr ⟨by linarith, by linarith⟩
                · rcases hrc with ⟨h3, h4⟩ | ⟨h3, h4⟩
                  · exact Or.inl ⟨by linarith, by linarith⟩
                  · exact Or.inr ⟨by linarith, by linarith⟩
              · intro t ht
                rw [Set.mem_uIcc] at ht hr ⊢
                rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · rcases hr with ⟨h3, h4⟩ | ⟨h3, h4⟩
                  · exact Or.inl ⟨by linarith, by linarith⟩
                  · exact Or.inr ⟨by linarith, by linarith⟩
                · rcases hr with ⟨h3, h4⟩ | ⟨h3, h4⟩
                  · exact Or.inl ⟨by linarith, by linarith⟩
                  · exact Or.inr ⟨by linarith, by linarith⟩
            have hr_Ioo : r ∈ Ioo a b := by
              rw [Set.mem_uIcc] at hr
              rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact ⟨lt_of_lt_of_le hc.1 h1, lt_of_le_of_lt h2 hc'.2⟩
              · exact ⟨lt_of_lt_of_le hc'.1 h1, lt_of_le_of_lt h2 hc.2⟩
            exact (unique_lift_on_uIcc_curve hc hr_Ioo hreg
              ((hγc j).mono hsub_inter.1) ((hψc (perm j)).mono hsub_inter.2)
              (fun t ht => hγQ j t (hsub_inter.1 ht))
              (fun t ht => hψQ (perm j) t (hsub_inter.2 ht))
              (hperm j).symm) r right_mem_uIcc
          · rfl
        exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
      exact hcont_u.mono hsub
    · intro j r hr
      dsimp [γ']
      split_ifs with hrc
      · exact hγQ j r hrc
      · exact hψQ (perm j) r ((hsub hr).resolve_left hrc)
  have hGood_clopen : IsClopen {c : Ioo a b | Good c.1} := by
    have hnbhd_equiv : ∀ s : Ioo a b, ∃ δ > 0,
        Ioo (s.1 - δ) (s.1 + δ) ⊆ Ioo a b ∧
        (∀ c ∈ Ioo (s.1 - δ) (s.1 + δ), ∀ c' ∈ Ioo (s.1 - δ) (s.1 + δ), Good c → Good c') := by
      intro s
      obtain ⟨δ, ψ, hδ_pos, hδ_sub, hψc, hψQ, -, hψsurj⟩ :=
        local_branches_at_reg_curve (by omega) hQm hQd hc_cont s.2 (hreg s.1 s.2)
      refine ⟨δ, hδ_pos, hδ_sub, fun c hc c' hc' hGc => ?_⟩
      have hu_sub : uIcc c c' ⊆ Ioo (s.1 - δ) (s.1 + δ) := by
        intro r hr
        rw [Set.mem_uIcc] at hr
        rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨lt_of_lt_of_le hc.1 h1, lt_of_le_of_lt h2 hc'.2⟩
        · exact ⟨lt_of_lt_of_le hc'.1 h1, lt_of_le_of_lt h2 hc.2⟩
      exact hstep c (hδ_sub hc) c' (hδ_sub hc') hGc
        ⟨ψ, fun j => (hψc j).mono hu_sub, fun j r hr => hψQ j r (hu_sub hr), hψsurj c hc⟩
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro s hs
      obtain ⟨δ, hδ_pos, -, htrans⟩ := hnbhd_equiv s
      have hmem : {t : Ioo a b | t.1 ∈ Ioo (s.1 - δ) (s.1 + δ)} ∈ 𝓝 s :=
        continuous_subtype_val.continuousAt.preimage_mem_nhds
          (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
      refine Filter.mem_of_superset hmem ?_
      intro t ht hGt
      exact hs (htrans t.1 ht s.1 ⟨by linarith, by linarith⟩ hGt)
    · rw [isOpen_iff_mem_nhds]
      intro s hs
      obtain ⟨δ, hδ_pos, -, htrans⟩ := hnbhd_equiv s
      have hmem : {t : Ioo a b | t.1 ∈ Ioo (s.1 - δ) (s.1 + δ)} ∈ 𝓝 s :=
        continuous_subtype_val.continuousAt.preimage_mem_nhds
          (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
      refine Filter.mem_of_superset hmem ?_
      intro t ht
      exact htrans s.1 ⟨by linarith, by linarith⟩ t.1 ht hs
  have hGood_all : ∀ c ∈ Ioo a b, Good c := by
    have huniv : {c : Ioo a b | Good c.1} = Set.univ :=
      clopen_subset_eq_univ_of_isPreconnected isPreconnected_Ioo hGood_clopen ⟨⟨r₀, hr₀⟩, hGood_r₀⟩
    intro c hc
    have : (⟨c, hc⟩ : Ioo a b) ∈ ({t : Ioo a b | Good t.1} : Set (Ioo a b)) := by
      rw [huniv]; trivial
    exact this
  classical
  let γ : Fin n → ℝ → ℂ := fun j r =>
    if hr : r ∈ Ioo a b then (Classical.choose (hGood_all r hr)) j r else 0
  have hγ_eq_choose : ∀ c (hc : c ∈ Ioo a b) (γc : Fin n → ℝ → ℂ),
      (∀ j, γc j r₀ = z₀ j) → (∀ j, ContinuousOn (γc j) (uIcc r₀ c)) →
      (∀ j, ∀ r ∈ uIcc r₀ c, Q.eval (γc j r) = curve r) →
      ∀ j, ∀ r ∈ uIcc r₀ c, γ j r = γc j r := by
    intro c hc γc h0 hc_cont hc_Q j r hr
    have hr_Ioo : r ∈ Ioo a b := by
      rw [Set.mem_uIcc] at hr
      rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨lt_of_lt_of_le hr₀.1 h1, lt_of_le_of_lt h2 hc.2⟩
      · exact ⟨lt_of_lt_of_le hc.1 h1, lt_of_le_of_lt h2 hr₀.2⟩
    have hsub : uIcc r₀ r ⊆ uIcc r₀ c := by
      intro t ht
      rw [Set.mem_uIcc] at ht hr ⊢
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases hr with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · exact Or.inl ⟨h1, by linarith⟩
        · exact Or.inr ⟨by linarith, by linarith⟩
      · rcases hr with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · exact Or.inl ⟨by linarith, by linarith⟩
        · exact Or.inr ⟨by linarith, h2⟩
    have hspec := Classical.choose_spec (hGood_all r hr_Ioo)
    simp only [γ, dif_pos hr_Ioo]
    exact unique_lift_on_uIcc_curve hr₀ hr_Ioo hreg
      (hspec.2.1 j) ((hc_cont j).mono hsub)
      (hspec.2.2 j) (fun t ht => hc_Q j t (hsub ht))
      ((hspec.1 j).trans (h0 j).symm) r right_mem_uIcc
  have hγQ : ∀ j, ∀ r ∈ Ioo a b, Q.eval (γ j r) = curve r := by
    intro j r hr
    simp only [γ, dif_pos hr]
    exact (Classical.choose_spec (hGood_all r hr)).2.2 j r right_mem_uIcc
  have hγ_cont : ∀ j, ContinuousOn (γ j) (Ioo a b) := by
    intro j
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
    rintro ⟨r, hr⟩
    obtain ⟨c, hc, hrc⟩ : ∃ c ∈ Ioo a b, r ∈ interior (uIcc r₀ c) ∨ r = r₀ := by
      by_cases h : r = r₀
      · exact ⟨r₀, hr₀, Or.inr h⟩
      · rcases lt_or_gt_of_ne h with hlt | hgt
        · refine ⟨(a + r) / 2, ⟨by linarith [hr.1], by linarith [hr.2]⟩, Or.inl ?_⟩
          rw [Set.uIcc_of_ge (by linarith [hr.1] : (a + r) / 2 ≤ r₀), interior_Icc]
          exact ⟨by linarith [hr.1], hlt⟩
        · refine ⟨(r + b) / 2, ⟨by linarith [hr.1], by linarith [hr.2]⟩, Or.inl ?_⟩
          rw [Set.uIcc_of_le (by linarith [hr.2] : r₀ ≤ (r + b) / 2), interior_Icc]
          exact ⟨hgt, by linarith [hr.2]⟩
    rcases hrc with hint | rfl
    · obtain ⟨γc, h0, hcc, hcQ⟩ := hGood_all c hc
      have heq_on : ∀ t ∈ uIcc r₀ c, γ j t = γc j t := hγ_eq_choose c hc γc h0 hcc hcQ j
      have hca : ContinuousAt (γ j) r := by
        have hca' : ContinuousAt (γc j) r := (hcc j).continuousAt (mem_interior_iff_mem_nhds.mp hint)
        refine hca'.congr ?_
        filter_upwards [mem_interior_iff_mem_nhds.mp hint] with t ht
        exact (heq_on t ht).symm
      exact hca.comp continuous_subtype_val.continuousAt
    · set cL := (a + r₀) / 2 with hcL_def
      set cR := (r₀ + b) / 2 with hcR_def
      have hcL : cL ∈ Ioo a b := ⟨by linarith [hr₀.1, hcL_def], by linarith [hr₀.2, hcL_def]⟩
      have hcR : cR ∈ Ioo a b := ⟨by linarith [hr₀.1, hcR_def], by linarith [hr₀.2, hcR_def]⟩
      obtain ⟨γL, h0L, hcL_cont, hQL⟩ := hGood_all cL hcL
      obtain ⟨γR, h0R, hcR_cont, hQR⟩ := hGood_all cR hcR
      have h1 : ContinuousOn (γ j) (Icc cL r₀) := by
        have : Icc cL r₀ = uIcc r₀ cL := (Set.uIcc_of_ge (by linarith [hr₀.1, hcL_def])).symm
        rw [this]
        exact (hcL_cont j).congr fun t ht => hγ_eq_choose cL hcL γL h0L hcL_cont hQL j t ht
      have h2 : ContinuousOn (γ j) (Icc r₀ cR) := by
        have : Icc r₀ cR = uIcc r₀ cR := (Set.uIcc_of_le (by linarith [hr₀.2, hcR_def])).symm
        rw [this]
        exact (hcR_cont j).congr fun t ht => hγ_eq_choose cR hcR γR h0R hcR_cont hQR j t ht
      have hU : ContinuousOn (γ j) (Icc cL cR) := by
        have : Icc cL cR = Icc cL r₀ ∪ Icc r₀ cR :=
          (Set.Icc_union_Icc_eq_Icc (by linarith [hr₀.1, hcL_def]) (by linarith [hr₀.2, hcR_def])).symm
        rw [this]
        exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
      have hca : ContinuousAt (γ j) r₀ :=
        hU.continuousAt (Icc_mem_nhds (by linarith [hr₀.1, hcL_def]) (by linarith [hr₀.2, hcR_def]))
      exact ContinuousAt.comp (f := Subtype.val) (g := γ j) hca continuous_subtype_val.continuousAt
  have hγ_deriv : ∀ j, ∀ r ∈ Ioo a b,
      HasStrictDerivAt (γ j) ((Q.derivative.eval (γ j r))⁻¹ * curve' r) r := by
    intro j r hr
    have hne : Q.derivative.eval (γ j r) ≠ 0 := hreg r hr (γ j r) (hγQ j r hr)
    let hf := hasStrictFDerivAt_of_complex_hasStrictDerivAt (poly_hasStrictDerivAt Q (γ j r)) hne
    let e := hf.toOpenPartialHomeomorph (fun w => Q.eval w)
    have hsrc : γ j r ∈ e.source := hf.mem_toOpenPartialHomeomorph_source
    have hinv_f := hf.to_localInverse
    rw [hγQ j r hr] at hinv_f
    have hcomp_f := hinv_f.comp r (hc_deriv r).hasStrictFDerivAt
    have hlin : (((complexMulEquiv (Q.derivative.eval (γ j r)) hne).symm : ℂ →L[ℝ] ℂ).comp
        (ContinuousLinearMap.toSpanSingleton ℝ (curve' r))) =
        ContinuousLinearMap.toSpanSingleton ℝ ((Q.derivative.eval (γ j r))⁻¹ * curve' r) := by
      ext
      simp [complexMulEquiv, mul_comm]
    have hcomp : HasStrictDerivAt (fun t : ℝ => e.symm (curve t))
        ((Q.derivative.eval (γ j r))⁻¹ * curve' r) r := by
      rw [hlin] at hcomp_f
      exact hcomp_f
    have hca : ContinuousAt (γ j) r := (hγ_cont j).continuousAt (isOpen_Ioo.mem_nhds hr)
    have hcoe : ∀ w, e w = Q.eval w := fun w => congr_fun hf.toOpenPartialHomeomorph_coe w
    have hmem : ∀ᶠ t in 𝓝 r, γ j t = e.symm (curve t) := by
      filter_upwards [isOpen_Ioo.mem_nhds hr,
        hca.preimage_mem_nhds (e.open_source.mem_nhds hsrc)] with t ht htsrc
      have hQt : Q.eval (γ j t) = curve t := hγQ j t ht
      have hli := e.left_inv htsrc
      rw [hcoe, hQt] at hli
      exact hli.symm
    exact hcomp.congr_of_eventuallyEq (Filter.EventuallyEq.symm hmem)
  have hγ_inj : ∀ r ∈ Ioo a b, Function.Injective (fun j => γ j r) := by
    intro r hr i j hij
    have hspec := Classical.choose_spec (hGood_all r hr)
    have hi_eq : ∀ t ∈ uIcc r₀ r, γ i t = (Classical.choose (hGood_all r hr)) i t :=
      hγ_eq_choose r hr _ hspec.1 hspec.2.1 hspec.2.2 i
    have hj_eq : ∀ t ∈ uIcc r₀ r, γ j t = (Classical.choose (hGood_all r hr)) j t :=
      hγ_eq_choose r hr _ hspec.1 hspec.2.1 hspec.2.2 j
    have heq_all := unique_lift_on_uIcc_curve hr hr₀ hreg
      ((hspec.2.1 i).mono (by rw [uIcc_comm])) ((hspec.2.1 j).mono (by rw [uIcc_comm]))
      (fun t ht => hspec.2.2 i t (by rwa [uIcc_comm] at ht))
      (fun t ht => hspec.2.2 j t (by rwa [uIcc_comm] at ht))
      (by rw [← hi_eq r right_mem_uIcc, ← hj_eq r right_mem_uIcc]; exact hij)
    have h0 := heq_all r₀ right_mem_uIcc
    rw [hspec.1 i, hspec.1 j] at h0
    exact hz₀_inj h0
  have hγ_surj : ∀ r ∈ Ioo a b, ∀ z : ℂ, Q.eval z = curve r → ∃ j, γ j r = z := by
    intro r hr z hz
    obtain ⟨w, hwinj, hweval, hwsurj, -⟩ := poly_regular_roots_equiv (by omega) hQd (hreg r hr)
    have himg_sub : Finset.univ.image (fun j : Fin n => γ j r) ⊆
        Finset.univ.image (fun j : Fin n => w j) := by
      intro u hu
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨k, hk⟩ := hwsurj (γ j r) (hγQ j r hr)
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩
    have hcard_eq : (Finset.univ.image (fun j : Fin n => γ j r)).card =
        (Finset.univ.image (fun j : Fin n => w j)).card := by
      rw [Finset.card_image_of_injective _ (hγ_inj r hr),
        Finset.card_image_of_injective _ hwinj]
    have heq_set := Finset.eq_of_subset_of_card_le himg_sub hcard_eq.ge
    obtain ⟨k, hk⟩ := hwsurj z hz
    have hz_mem : z ∈ Finset.univ.image (fun j : Fin n => γ j r) := by
      rw [heq_set]
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hz_mem
    exact ⟨j, hj⟩
  exact ⟨γ, hγQ, hγ_deriv, hγ_inj, hγ_surj⟩

/- Section 4: Bounded Crofton on real intervals and J_M -/


/- Section 4: Bounded Crofton along a C1 injective curve -/

noncomputable def invSpeedAt (Q : ℂ[X]) (w : ℂ) : ℝ :=
  ((Q - C w).roots.map (fun z => (‖Q.derivative.eval z‖)⁻¹)).sum

private lemma encard_biUnion_finset {α ι : Type*} [DecidableEq ι] (t : Finset ι) (f : ι → Set α)
    (hdisj : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → Disjoint (f i) (f j)) :
    ((⋃ i ∈ t, f i).encard : ℝ≥0∞) = ∑ i ∈ t, ((f i).encard : ℝ≥0∞) := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hbi : (⋃ i ∈ insert a s, f i) = f a ∪ ⋃ i ∈ s, f i := by
      ext x; simp
    rw [hbi, Finset.sum_insert ha, Set.encard_union_eq
      (Set.disjoint_iUnion₂_right.mpr fun i hi =>
        hdisj a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi))),
      ENat.toENNReal_add, ih (fun i hi j hj hij =>
        hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)]


private lemma line_inter_eq_biUnion_branches_curve {n : ℕ} {Q : ℂ[X]} {s : Set ℝ}
    {curve : ℝ → ℂ} (hc_inj : Function.Injective curve)
    {γ : Fin n → ℝ → ℂ}
    (hγQ : ∀ j, ∀ r ∈ s, Q.eval (γ j r) = curve r)
    (hγinj : ∀ r ∈ s, Function.Injective (fun j => γ j r))
    (hγsurj : ∀ r ∈ s, ∀ z : ℂ, Q.eval z = curve r → ∃ j, γ j r = z)
    (θ h : ℝ) :
    (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
      curve '' s}).encard : ℝ≥0∞) =
      ∑ j : Fin n, (({r ∈ s | (Complex.exp (-(θ : ℂ) * Complex.I) * γ j r).im = h}).encard : ℝ≥0∞) := by
  let A : Set ℝ := {x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
    curve '' s}
  let B : Fin n → Set ℝ := fun j => {r ∈ s | (Complex.exp (-(θ : ℂ) * Complex.I) * γ j r).im = h}
  let φ : Fin n → ℝ → ℝ := fun j r => (Complex.exp (-(θ : ℂ) * Complex.I) * γ j r).re
  have hA_eq : A = ⋃ j ∈ (Finset.univ : Finset (Fin n)), φ j '' B j := by
    ext x
    simp only [A, B, φ, Set.mem_ofPred_eq, Set.mem_image, Set.mem_iUnion, Finset.mem_univ]
    constructor
    · rintro ⟨r, hrs, hrQ⟩
      obtain ⟨j, hj⟩ := hγsurj r hrs _ hrQ.symm
      have hrot : Complex.exp (-(θ : ℂ) * Complex.I) * γ j r = (x : ℂ) + (h : ℂ) * Complex.I := by
        rw [hj, ← mul_assoc, ← Complex.exp_add]
        have : -(θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 := by ring
        rw [this, Complex.exp_zero, one_mul]
      refine ⟨j, trivial, r, ⟨hrs, ?_⟩, ?_⟩
      · rw [hrot]; simp
      · rw [hrot]; simp
    · rintro ⟨j, -, r, ⟨hrs, him⟩, rfl⟩
      refine ⟨r, hrs, ?_⟩
      have hcomb : ((((Complex.exp (-(θ : ℂ) * Complex.I) * γ j r).re : ℂ)) +
          ((h : ℂ) * Complex.I)) = Complex.exp (-(θ : ℂ) * Complex.I) * γ j r := by
        rw [← him, Complex.re_add_im]
      rw [hcomb, ← mul_assoc, ← Complex.exp_add]
      have : (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0 := by ring
      rw [this, Complex.exp_zero, one_mul, hγQ j r hrs]
  have hdisj : Pairwise (fun i j => Disjoint (φ i '' B i) (φ j '' B j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro x ⟨r1, ⟨hr1s, hr1h⟩, hx1⟩ ⟨r2, ⟨hr2s, hr2h⟩, hx2⟩
    have heq1 : Complex.exp (-(θ : ℂ) * Complex.I) * γ i r1 = (x : ℂ) + (h : ℂ) * Complex.I := by
      rw [← hx1, ← hr1h]; exact (Complex.re_add_im _).symm
    have heq2 : Complex.exp (-(θ : ℂ) * Complex.I) * γ j r2 = (x : ℂ) + (h : ℂ) * Complex.I := by
      rw [← hx2, ← hr2h]; exact (Complex.re_add_im _).symm
    have hγeq : γ i r1 = γ j r2 := mul_left_cancel₀ (Complex.exp_ne_zero _) (heq1.trans heq2.symm)
    have hr12 : r1 = r2 := by
      have := congr_arg Q.eval hγeq
      rw [hγQ i r1 hr1s, hγQ j r2 hr2s] at this
      exact hc_inj this
    subst hr12
    exact hij (hγinj r1 hr1s hγeq)
  have hinj : ∀ j, InjOn (φ j) (B j) := by
    intro j r1 hr1 r2 hr2 hEq
    have heq1 : Complex.exp (-(θ : ℂ) * Complex.I) * γ j r1 =
        (φ j r1 : ℂ) + (h : ℂ) * Complex.I := by
      rw [← hr1.2]; exact (Complex.re_add_im _).symm
    have heq2 : Complex.exp (-(θ : ℂ) * Complex.I) * γ j r2 =
        (φ j r2 : ℂ) + (h : ℂ) * Complex.I := by
      rw [← hr2.2]; exact (Complex.re_add_im _).symm
    rw [hEq] at heq1
    have hγeq : γ j r1 = γ j r2 := mul_left_cancel₀ (Complex.exp_ne_zero _) (heq1.trans heq2.symm)
    have := congr_arg Q.eval hγeq
    rw [hγQ j r1 hr1.1, hγQ j r2 hr2.1] at this
    exact hc_inj this
  change (A.encard : ℝ≥0∞) = ∑ j : Fin n, ((B j).encard : ℝ≥0∞)
  rw [hA_eq, encard_biUnion_finset _ _ (fun i _ j _ hij => hdisj hij)]
  exact Finset.sum_congr rfl fun j _ => by rw [(hinj j).encard_image]


private lemma encard_singleton_ae_zero {Q : ℂ[X]} (hQd : 1 ≤ Q.natDegree)
    (w : ℂ) (θ : ℝ) :
    (fun h : ℝ => (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
      ((x : ℂ) + (h : ℂ) * Complex.I)) = w}).encard : ℝ≥0∞)) =ᵐ[volume] (fun _ => 0) := by
  have hne : Q - C w ≠ 0 := by
    intro h0
    have hdeg : (Q - C w).natDegree = Q.natDegree := by
      rw [sub_eq_add_neg, ← Polynomial.C_neg,
        Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [Polynomial.natDegree_C]; omega)]
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  let Z : Finset ℂ := (Q - C w).roots.toFinset
  let H : Finset ℝ := Z.image (fun z => (Complex.exp (-(θ : ℂ) * Complex.I) * z).im)
  filter_upwards [compl_mem_ae_iff.mpr (H.finite_toSet.measure_zero volume)] with h hh
  have hemp : {x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
      ((x : ℂ) + (h : ℂ) * Complex.I)) = w} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hx
    set z := Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)
    have hzZ : z ∈ Z := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def,
        Polynomial.eval_sub, Polynomial.eval_C, hx, sub_self]
    have hrot : (Complex.exp (-(θ : ℂ) * Complex.I) * z).im = h := by
      dsimp [z]
      rw [← mul_assoc, ← Complex.exp_add]
      have : -(θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 := by ring
      rw [this, Complex.exp_zero, one_mul]
      simp
    exact hh (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨z, hzZ, hrot⟩))
  simp [hemp]


private lemma crofton_on_Ioo_regular_curve {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n)
    {curve curve' : ℝ → ℂ} (hc_inj : Function.Injective curve)
    (hc_deriv : ∀ r : ℝ, HasStrictDerivAt curve (curve' r) r)
    (hc'_cont : Continuous curve')
    {a b : ℝ} (hab : a < b)
    (hreg : ∀ r ∈ Ioo a b, ∀ z : ℂ, Q.eval z = curve r → Q.derivative.eval z ≠ 0) :
    (∀ θ : ℝ, AEMeasurable (fun h : ℝ =>
      (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
        curve '' Ioo a b}).encard : ℝ≥0∞)) volume) ∧
    AEMeasurable (fun θ : ℝ => ∫⁻ h : ℝ,
      (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
        curve '' Ioo a b}).encard : ℝ≥0∞)) (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) ∧
    ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi,
      ∫⁻ h : ℝ, (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
        curve '' Ioo a b}).encard : ℝ≥0∞) =
      2 * ∫⁻ r in Ioo a b, ENNReal.ofReal (invSpeedAt Q (curve r) * ‖curve' r‖) := by
  obtain ⟨γ, hγQ, hγsderiv, hγinj, hγsurj⟩ :=
    exists_branches_on_Ioo_curve hn hQm hQd hc_deriv hab hreg
  have hγderiv : ∀ j, ∀ r ∈ Ioo a b,
      HasDerivAt (γ j) ((Q.derivative.eval (γ j r))⁻¹ * curve' r) r :=
    fun j r hr => (hγsderiv j r hr).hasDerivAt
  have hγcont : ∀ j, ContinuousOn (γ j) (Ioo a b) := fun j =>
    fun r hr => (hγderiv j r hr).continuousAt.continuousWithinAt
  have hγ'_cont : ∀ j, ContinuousOn (fun r => (Q.derivative.eval (γ j r))⁻¹ * curve' r) (Ioo a b) := by
    intro j
    refine ContinuousOn.mul ?_ hc'_cont.continuousOn
    refine ContinuousOn.inv₀ (Q.derivative.continuous.comp_continuousOn (hγcont j)) ?_
    intro r hr
    exact hreg r hr (γ j r) (hγQ j r hr)
  have hpt : ∀ (θ h : ℝ),
      (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
        curve '' Ioo a b}).encard : ℝ≥0∞) =
      ∑ j : Fin n, (({r ∈ Ioo a b | (Complex.exp (-(θ : ℂ) * Complex.I) * γ j r).im = h}).encard : ℝ≥0∞) :=
    fun θ h => line_inter_eq_biUnion_branches_curve hc_inj hγQ hγinj hγsurj θ h
  have hmeas_h : ∀ θ : ℝ, AEMeasurable (fun h : ℝ =>
      (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
        curve '' Ioo a b}).encard : ℝ≥0∞)) volume := by
    intro θ
    simp_rw [hpt θ]
    exact Finset.aemeasurable_fun_sum _ fun j _ =>
      (lintegral_encard_curve_proj measurableSet_Ioo (hγsderiv j) θ).1
  have hinner : ∀ θ : ℝ, ∫⁻ h : ℝ, (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
        curve '' Ioo a b}).encard : ℝ≥0∞) =
      ∑ j : Fin n, ∫⁻ r in Ioo a b,
        ENNReal.ofReal |(Complex.exp (-(θ : ℂ) * Complex.I) *
          ((Q.derivative.eval (γ j r))⁻¹ * curve' r)).im| := by
    intro θ
    simp_rw [hpt θ]
    rw [lintegral_finsetSum' _ fun j _ => (lintegral_encard_curve_proj measurableSet_Ioo (hγsderiv j) θ).1]
    exact Finset.sum_congr rfl fun j _ => (lintegral_encard_curve_proj measurableSet_Ioo (hγsderiv j) θ).2
  have hmeas_j : ∀ j : Fin n, AEMeasurable (fun θ : ℝ => ∫⁻ r in Ioo a b,
      ENNReal.ofReal |(Complex.exp (-(θ : ℂ) * Complex.I) *
        ((Q.derivative.eval (γ j r))⁻¹ * curve' r)).im|)
      (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) := by
    intro j
    have hcont : ContinuousOn (fun p : ℝ × ℝ =>
        ENNReal.ofReal |(Complex.exp (-(p.1 : ℂ) * Complex.I) *
          ((Q.derivative.eval (γ j p.2))⁻¹ * curve' p.2)).im|)
        ((Set.Ioo (0 : ℝ) Real.pi) ×ˢ Ioo a b) := by
      refine ENNReal.continuous_ofReal.comp_continuousOn ?_
      refine continuous_abs.comp_continuousOn ?_
      refine Complex.continuous_im.comp_continuousOn ?_
      refine ContinuousOn.mul ?_ ((hγ'_cont j).comp continuousOn_snd fun p hp => hp.2)
      exact (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp continuous_fst).neg.mul continuous_const)).continuousOn
    have hrest : (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)).prod (volume.restrict (Ioo a b)) =
        volume.restrict ((Set.Ioo (0 : ℝ) Real.pi) ×ˢ Ioo a b) := by
      rw [Measure.volume_eq_prod, Measure.prod_restrict]
    exact ((hcont.aemeasurable (measurableSet_Ioo.prod measurableSet_Ioo)).mono_measure
      (by rw [hrest])).lintegral_prod_right'
  have hmeas_θ : AEMeasurable (fun θ : ℝ => ∫⁻ h : ℝ,
      (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
        curve '' Ioo a b}).encard : ℝ≥0∞)) (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) := by
    simp_rw [hinner]
    exact Finset.aemeasurable_fun_sum _ fun j _ => hmeas_j j
  refine ⟨hmeas_h, hmeas_θ, ?_⟩
  have hS_eq : ∀ r ∈ Ioo a b, invSpeedAt Q (curve r) * ‖curve' r‖ =
      ∑ j : Fin n, ‖(Q.derivative.eval (γ j r))⁻¹ * curve' r‖ := by
    intro r hr
    obtain ⟨w, hwinj, hweval, hwsurj, hwsum⟩ :=
      poly_regular_roots_equiv (by omega) hQd (hreg r hr)
    dsimp [invSpeedAt]
    rw [hwsum, Finset.sum_mul]
    have hperm : ∃ e : Fin n ≃ Fin n, ∀ j, w (e j) = γ j r := by
      have hf : ∀ j : Fin n, ∃ k : Fin n, w k = γ j r := fun j => hwsurj (γ j r) (hγQ j r hr)
      choose f hf using hf
      have hfinj : Function.Injective f := fun i j hij =>
        hγinj r hr (show γ i r = γ j r by rw [← hf i, ← hf j, hij])
      exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj), hf⟩
    obtain ⟨e, he⟩ := hperm
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [he j, norm_mul, norm_inv]
  have hsum_lintegral : ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi,
      ∫⁻ h : ℝ, (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
        curve '' Ioo a b}).encard : ℝ≥0∞) =
      ∑ j : Fin n, 2 * ∫⁻ r in Ioo a b, ENNReal.ofReal ‖(Q.derivative.eval (γ j r))⁻¹ * curve' r‖ := by
    simp_rw [hinner]
    rw [lintegral_finsetSum' _ fun j _ => hmeas_j j]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hc := crofton_1d_curve measurableSet_Ioo (hγsderiv j) (hγ'_cont j)
    simp_rw [(lintegral_encard_curve_proj measurableSet_Ioo (hγsderiv j) _).2] at hc
    exact hc
  rw [hsum_lintegral, ← Finset.mul_sum]
  congr 1
  have hsum_r : ∑ j : Fin n, ∫⁻ r in Ioo a b, ENNReal.ofReal ‖(Q.derivative.eval (γ j r))⁻¹ * curve' r‖ =
      ∫⁻ r in Ioo a b, ∑ j : Fin n, ENNReal.ofReal ‖(Q.derivative.eval (γ j r))⁻¹ * curve' r‖ :=
    (lintegral_finsetSum' _ fun j _ =>
      (ENNReal.continuous_ofReal.comp_continuousOn (hγ'_cont j).norm).aemeasurable measurableSet_Ioo).symm
  rw [hsum_r]
  refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  rw [hS_eq r hr, ENNReal.ofReal_sum_of_nonneg fun j _ => norm_nonneg _]

private lemma crofton_on_Ioc_aux_curve {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n)
    {curve curve' : ℝ → ℂ} (hc_inj : Function.Injective curve)
    (hc_deriv : ∀ r : ℝ, HasStrictDerivAt curve (curve' r) r)
    (hc'_cont : Continuous curve') :
    ∀ (k : ℕ) (a b : ℝ), a ≤ b → ∀ (s : Finset ℝ),
      (s.filter (fun r => r ∈ Ioo a b)).card = k →
      (∀ r ∈ Ioo a b, r ∉ s → ∀ z : ℂ, Q.eval z = curve r → Q.derivative.eval z ≠ 0) →
      (∀ θ : ℝ, AEMeasurable (fun h : ℝ =>
        (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
          curve '' Ioc a b}).encard : ℝ≥0∞)) volume) ∧
      AEMeasurable (fun θ : ℝ => ∫⁻ h : ℝ,
        (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
          curve '' Ioc a b}).encard : ℝ≥0∞)) (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) ∧
      ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi,
        ∫⁻ h : ℝ, (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
          curve '' Ioc a b}).encard : ℝ≥0∞) =
        2 * ∫⁻ r in Ioc a b, ENNReal.ofReal (invSpeedAt Q (curve r) * ‖curve' r‖) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro a b hab s hcard hreg
    rcases eq_or_lt_of_le hab with rfl | hlt
    · refine ⟨fun _ => by simp, by simp, by simp⟩
    · by_cases hk : k = 0
      · subst hk
        have hreg_all : ∀ r ∈ Ioo a b, ∀ z : ℂ, Q.eval z = curve r → Q.derivative.eval z ≠ 0 := by
          intro r hr z hz
          apply hreg r hr _ z hz
          intro hrs
          have hmem : r ∈ s.filter (fun t => t ∈ Ioo a b) := Finset.mem_filter.mpr ⟨hrs, hr⟩
          rw [Finset.card_eq_zero] at hcard
          rw [hcard] at hmem
          exact Finset.notMem_empty _ hmem
        obtain ⟨hm_h, hm_θ, heq⟩ := crofton_on_Ioo_regular_curve hn hQm hQd hc_inj hc_deriv hc'_cont hlt hreg_all
        have hsplit : ∀ (θ h : ℝ), (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
            ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ curve '' Ioc a b}).encard : ℝ≥0∞) =
            (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
              ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ curve '' Ioo a b}).encard : ℝ≥0∞) +
            (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
              ((x : ℂ) + (h : ℂ) * Complex.I)) = curve b}).encard : ℝ≥0∞) := by
          intro θ h
          have hset : {x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
              ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ curve '' Ioc a b} =
              {x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
                ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ curve '' Ioo a b} ∪
              {x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
                ((x : ℂ) + (h : ℂ) * Complex.I)) = curve b} := by
            ext x
            simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image]
            constructor
            · rintro ⟨r, ⟨hr1, hr2⟩, hrQ⟩
              rcases eq_or_lt_of_le hr2 with rfl | hrlt
              · exact Or.inr hrQ.symm
              · exact Or.inl ⟨r, ⟨hr1, hrlt⟩, hrQ⟩
            · rintro (⟨r, ⟨hr1, hr2⟩, hrQ⟩ | hbQ)
              · exact ⟨r, ⟨hr1, hr2.le⟩, hrQ⟩
              · exact ⟨b, ⟨hlt, le_rfl⟩, hbQ.symm⟩
          have hdisj : Disjoint
              {x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
                ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ curve '' Ioo a b}
              {x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
                ((x : ℂ) + (h : ℂ) * Complex.I)) = curve b} := by
            rw [Set.disjoint_left]
            rintro x ⟨r, hr, hrQ⟩ hbQ
            have : curve r = curve b := hrQ.trans hbQ
            linarith [hc_inj this, hr.2]
          rw [hset, Set.encard_union_eq hdisj, ENat.toENNReal_add]
        have hae_eq : ∀ θ : ℝ, (fun h : ℝ => (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
            ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ curve '' Ioc a b}).encard : ℝ≥0∞)) =ᵐ[volume]
            (fun h : ℝ => (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
            ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ curve '' Ioo a b}).encard : ℝ≥0∞)) := by
          intro θ
          filter_upwards [encard_singleton_ae_zero (Q := Q) (by omega) (curve b) θ] with h hh
          rw [hsplit θ h, hh, add_zero]
        have hinner_eq : ∀ θ : ℝ, ∫⁻ h : ℝ, (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
            ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ curve '' Ioc a b}).encard : ℝ≥0∞) =
            ∫⁻ h : ℝ, (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
            ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ curve '' Ioo a b}).encard : ℝ≥0∞) :=
          fun θ => lintegral_congr_ae (hae_eq θ)
        refine ⟨fun θ => (hm_h θ).congr (hae_eq θ).symm, by simp_rw [hinner_eq]; exact hm_θ, ?_⟩
        simp_rw [hinner_eq]
        rw [heq]
        congr 1
        exact MeasureTheory.setLIntegral_congr Ioo_ae_eq_Ioc
      · have hpos : 0 < (s.filter (fun r => r ∈ Ioo a b)).card := by omega
        obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
        obtain ⟨hcs, hcab⟩ := Finset.mem_filter.mp hc
        have hlt1 : (s.filter (fun r => r ∈ Ioo a c)).card < k := by
          rw [← hcard]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨c, hc, fun h => by have := (Finset.mem_filter.mp h).2.2; linarith⟩
          · intro r hr
            obtain ⟨hrs, hra, hrc⟩ := Finset.mem_filter.mp hr
            exact Finset.mem_filter.mpr ⟨hrs, hra, hrc.trans hcab.2⟩
        have hlt2 : (s.filter (fun r => r ∈ Ioo c b)).card < k := by
          rw [← hcard]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨c, hc, fun h => by have := (Finset.mem_filter.mp h).2.1; linarith⟩
          · intro r hr
            obtain ⟨hrs, hrc, hrb⟩ := Finset.mem_filter.mp hr
            exact Finset.mem_filter.mpr ⟨hrs, hcab.1.trans hrc, hrb⟩
        obtain ⟨hm1_h, hm1_θ, heq1⟩ := ih _ hlt1 a c hcab.1.le s rfl
          (fun r hr hrs => hreg r ⟨hr.1, hr.2.trans hcab.2⟩ hrs)
        obtain ⟨hm2_h, hm2_θ, heq2⟩ := ih _ hlt2 c b hcab.2.le s rfl
          (fun r hr hrs => hreg r ⟨hcab.1.trans hr.1, hr.2⟩ hrs)
        have hsplit : ∀ (θ h : ℝ), (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
            ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ curve '' Ioc a b}).encard : ℝ≥0∞) =
            (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
              ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ curve '' Ioc a c}).encard : ℝ≥0∞) +
            (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
              ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ curve '' Ioc c b}).encard : ℝ≥0∞) := by
          intro θ h
          have hIoc : Ioc a b = Ioc a c ∪ Ioc c b :=
            (Set.Ioc_union_Ioc_eq_Ioc hcab.1.le hcab.2.le).symm
          have hset : {x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
              ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ curve '' Ioc a b} =
              {x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
                ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ curve '' Ioc a c} ∪
              {x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
                ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ curve '' Ioc c b} := by
            rw [hIoc, Set.image_union]; rfl
          have hdisj : Disjoint
              {x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
                ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ curve '' Ioc a c}
              {x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
                ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ curve '' Ioc c b} := by
            rw [Set.disjoint_left]
            rintro x ⟨r1, hr1, hr1Q⟩ ⟨r2, hr2, hr2Q⟩
            have : r1 = r2 := hc_inj (hr1Q.trans hr2Q.symm)
            linarith [hr1.2, hr2.1]
          rw [hset, Set.encard_union_eq hdisj, ENat.toENNReal_add]
        have hinner : ∀ θ : ℝ, ∫⁻ h : ℝ, (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
            ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ curve '' Ioc a b}).encard : ℝ≥0∞) =
            (∫⁻ h : ℝ, (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
              ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ curve '' Ioc a c}).encard : ℝ≥0∞)) +
            (∫⁻ h : ℝ, (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
              ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ curve '' Ioc c b}).encard : ℝ≥0∞)) := by
          intro θ
          simp_rw [hsplit θ]
          exact lintegral_add_left' (hm1_h θ) _
        refine ⟨fun θ => by simp_rw [hsplit θ]; exact (hm1_h θ).add (hm2_h θ),
          by simp_rw [hinner]; exact hm1_θ.add hm2_θ, ?_⟩
        simp_rw [hinner]
        rw [lintegral_add_left' hm1_θ _, heq1, heq2, ← mul_add]
        congr 1
        have hdisj_Ioc : Disjoint (Ioc a c) (Ioc c b) := by
          rw [Set.disjoint_left]; intro r h1 h2; linarith [h1.2, h2.1]
        rw [← Set.Ioc_union_Ioc_eq_Ioc hcab.1.le hcab.2.le,
          lintegral_union measurableSet_Ioc hdisj_Ioc]

/- Section 5: Bounded Crofton on J_M in Bochner integral -/


noncomputable def Ncount (Q : ℂ[X]) (S : Set ℂ) (θ h : ℝ) : ℝ :=
  (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ S}).ncard : ℝ)

private lemma slice_im_roots_finite_le {n : ℕ} {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) (θ h : ℝ) (hsin : Real.sin ((n : ℝ) * θ) ≠ 0) :
    let S := {x : ℝ | (Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}
    S.Finite ∧ S.ncard ≤ n := by
  intro S
  let u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  let L : ℂ[X] := C u * (X + C ((h : ℂ) * Complex.I))
  let P : ℂ[X] := Q.comp L
  let p : ℝ[X] := ∑ k ∈ Finset.range (n + 1), Polynomial.monomial k (P.coeff k).im
  have hL_deg : L.natDegree = 1 := by
    have hu : u ≠ 0 := Complex.exp_ne_zero _
    dsimp [L]
    rw [Polynomial.natDegree_C_mul hu]
    exact Polynomial.natDegree_X_add_C _
  have hL_lead : L.leadingCoeff = u := by
    dsimp [L]
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_X_add_C, mul_one]
  have hP_deg : P.natDegree = n := by
    dsimp [P]
    rw [Polynomial.natDegree_comp, hQd, hL_deg, mul_one]
  have hP_lead : P.coeff n = u ^ n := by
    calc P.coeff n = P.leadingCoeff := by rw [← hP_deg, Polynomial.leadingCoeff]
      _ = u ^ n := by
        dsimp [P]
        rw [Polynomial.leadingCoeff_comp (by rw [hL_deg]; omega), hQm.leadingCoeff, one_mul, hL_lead, hQd]
  have hp_coeff_n : p.coeff n = Real.sin ((n : ℝ) * θ) := by
    dsimp [p]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single n]
    · rw [Polynomial.coeff_monomial_same, hP_lead]
      dsimp [u]
      rw [← Complex.exp_nat_mul]
      have : (n : ℂ) * ((θ : ℂ) * Complex.I) = (((n : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.exp_ofReal_mul_I_im]
    · intro k _ hkn
      rw [Polynomial.coeff_monomial, if_neg hkn]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hnot
  have hp_ne : p ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero] at hp_coeff_n
    exact hsin hp_coeff_n.symm
  have hp_deg_le : p.natDegree ≤ n := by
    dsimp [p]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le n, fun k hk => ?_⟩
    exact (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hp_eval : ∀ x : ℝ, p.eval x =
      (Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im := by
    intro x
    have hP_eval : P.eval (x : ℂ) =
        Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) := by
      dsimp [P, L, u]
      rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C]
    rw [← hP_eval, Polynomial.eval_eq_sum_range' (by omega : P.natDegree < n + 1)]
    dsimp [p]
    rw [Polynomial.eval_finsetSum, Complex.im_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.eval_monomial]
    have hpow : ((x : ℂ) ^ k) = ((x ^ k : ℝ) : ℂ) := by push_cast; rfl
    rw [hpow, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, mul_comm]
  have hS_sub : S ⊆ (p.roots.toFinset : Set ℝ) := by
    intro x hx
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot.def,
      hp_eval x]
    exact hx
  have hfin : S.Finite := p.roots.toFinset.finite_toSet.subset hS_sub
  refine ⟨hfin, ?_⟩
  calc S.ncard ≤ (p.roots.toFinset : Set ℝ).ncard := Set.ncard_le_ncard hS_sub p.roots.toFinset.finite_toSet
    _ = p.roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ p.roots.card := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := Polynomial.card_roots' p
    _ ≤ n := hp_deg_le

private lemma sin_mul_ne_zero_ae {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ θ ∂(volume.restrict (Set.Ioo (0 : ℝ) Real.pi)), Real.sin ((n : ℝ) * θ) ≠ 0 := by
  have hcnt : ({θ : ℝ | Real.sin ((n : ℝ) * θ) = 0}).Countable := by
    have hsub : {θ : ℝ | Real.sin ((n : ℝ) * θ) = 0} ⊆
        Set.range (fun k : ℤ => (k : ℝ) * Real.pi / (n : ℝ)) := by
      intro θ hθ
      obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hθ
      refine ⟨k, ?_⟩
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hn0]
      linarith
    exact (Set.countable_range _).mono hsub
  have hzero : volume {θ : ℝ | Real.sin ((n : ℝ) * θ) = 0} = 0 := hcnt.measure_zero volume
  have hzero_rest : (volume.restrict (Set.Ioo (0 : ℝ) Real.pi))
      {θ : ℝ | Real.sin ((n : ℝ) * θ) = 0} = 0 :=
    le_antisymm ((Measure.restrict_apply_le _ _).trans hzero.le) bot_le
  exact compl_mem_ae_iff.mpr hzero_rest


private lemma slice_circ_roots_finite_le {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) {τ : ℝ} (hτ : 0 < τ) (θ h : ℝ) :
    let S := {x : ℝ | (Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im =
      τ * ‖Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))‖ ^ 2}
    S.Finite ∧ S.ncard ≤ 2 * n := by
  intro S
  let u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  let L : ℂ[X] := C u * (X + C ((h : ℂ) * Complex.I))
  let P : ℂ[X] := Q.comp L
  let pre : ℝ[X] := ∑ k ∈ Finset.range (n + 1), Polynomial.monomial k (P.coeff k).re
  let pim : ℝ[X] := ∑ k ∈ Finset.range (n + 1), Polynomial.monomial k (P.coeff k).im
  let q : ℝ[X] := C τ * (pre ^ 2 + pim ^ 2) - pim
  have hL_deg : L.natDegree = 1 := by
    have hu : u ≠ 0 := Complex.exp_ne_zero _
    dsimp [L]
    rw [Polynomial.natDegree_C_mul hu]
    exact Polynomial.natDegree_X_add_C _
  have hL_lead : L.leadingCoeff = u := by
    dsimp [L]
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_X_add_C, mul_one]
  have hP_deg : P.natDegree = n := by
    dsimp [P]
    rw [Polynomial.natDegree_comp, hQd, hL_deg, mul_one]
  have hP_lead : P.coeff n = u ^ n := by
    calc P.coeff n = P.leadingCoeff := by rw [← hP_deg, Polynomial.leadingCoeff]
      _ = u ^ n := by
        dsimp [P]
        rw [Polynomial.leadingCoeff_comp (by rw [hL_deg]; omega), hQm.leadingCoeff, one_mul, hL_lead, hQd]
  have hpre_deg : pre.natDegree ≤ n := by
    dsimp [pre]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le n, fun k hk => ?_⟩
    exact (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hpim_deg : pim.natDegree ≤ n := by
    dsimp [pim]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le n, fun k hk => ?_⟩
    exact (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hpre_cn : pre.coeff n = (u ^ n).re := by
    dsimp [pre]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single n]
    · rw [Polynomial.coeff_monomial_same, hP_lead]
    · intro k _ hkn; rw [Polynomial.coeff_monomial, if_neg hkn]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hnot
  have hpim_cn : pim.coeff n = (u ^ n).im := by
    dsimp [pim]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single n]
    · rw [Polynomial.coeff_monomial_same, hP_lead]
    · intro k _ hkn; rw [Polynomial.coeff_monomial, if_neg hkn]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hnot
  have hsq_coeff : ∀ f : ℝ[X], f.natDegree ≤ n → (f ^ 2).coeff (2 * n) = (f.coeff n) ^ 2 := by
    intro f hf
    rw [sq, Polynomial.coeff_mul, Finset.sum_eq_single (n, n)]
    · ring
    · rintro ⟨a, b⟩ hab hne
      have hab_eq : a + b = 2 * n := by simpa using hab
      have hgt : n < a ∨ n < b := by
        by_contra hnot
        push Not at hnot
        have ha : a = n := by omega
        have hb : b = n := by omega
        exact hne (Prod.ext ha hb)
      rcases hgt with ha | hb
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hf ha), zero_mul]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hf hb), mul_zero]
    · intro hnot
      exact absurd (by simp [two_mul]) hnot
  have hq_coeff : q.coeff (2 * n) = τ := by
    dsimp [q]
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_add,
      hsq_coeff pre hpre_deg, hsq_coeff pim hpim_deg, hpre_cn, hpim_cn,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : pim.natDegree < 2 * n), sub_zero]
    have hnorm : ‖u ^ n‖ = 1 := by
      rw [norm_pow]
      dsimp [u]
      rw [Complex.norm_exp_ofReal_mul_I, one_pow]
    have hsq : (u ^ n).re ^ 2 + (u ^ n).im ^ 2 = 1 := by
      have := Complex.normSq_apply (u ^ n)
      rw [Complex.normSq_eq_norm_sq, hnorm] at this
      linarith [sq (u ^ n).re, sq (u ^ n).im]
    rw [hsq, mul_one]
  have hq_ne : q ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero] at hq_coeff
    linarith
  have hq_deg : q.natDegree ≤ 2 * n := by
    dsimp [q]
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by omega))
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_pow_le).trans (by omega)
    · exact (Polynomial.natDegree_pow_le).trans (by omega)
  have hq_eval : ∀ x : ℝ, q.eval x =
      τ * ‖Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))‖ ^ 2 -
      (Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im := by
    intro x
    have hP_eval : P.eval (x : ℂ) =
        Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) := by
      dsimp [P, L, u]
      rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C]
    have hpre_ev : pre.eval x = (P.eval (x : ℂ)).re := by
      rw [Polynomial.eval_eq_sum_range' (by omega : P.natDegree < n + 1)]
      dsimp [pre]
      rw [Polynomial.eval_finsetSum, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Polynomial.eval_monomial]
      have hpow : ((x : ℂ) ^ k) = ((x ^ k : ℝ) : ℂ) := by push_cast; rfl
      rw [hpow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, mul_comm]
    have hpim_ev : pim.eval x = (P.eval (x : ℂ)).im := by
      rw [Polynomial.eval_eq_sum_range' (by omega : P.natDegree < n + 1)]
      dsimp [pim]
      rw [Polynomial.eval_finsetSum, Complex.im_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Polynomial.eval_monomial]
      have hpow : ((x : ℂ) ^ k) = ((x ^ k : ℝ) : ℂ) := by push_cast; rfl
      rw [hpow, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, mul_comm]
    dsimp [q]
    rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
      Polynomial.eval_pow, Polynomial.eval_pow, hpre_ev, hpim_ev, hP_eval]
    have hns : (Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).re ^ 2 +
        (Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im ^ 2 =
        ‖Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    rw [hns]
  have hS_sub : S ⊆ (q.roots.toFinset : Set ℝ) := by
    intro x hx
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq_ne, Polynomial.IsRoot.def,
      hq_eval x]
    dsimp [S] at hx
    linarith
  have hfin : S.Finite := q.roots.toFinset.finite_toSet.subset hS_sub
  refine ⟨hfin, ?_⟩
  calc S.ncard ≤ (q.roots.toFinset : Set ℝ).ncard := Set.ncard_le_ncard hS_sub q.roots.toFinset.finite_toSet
    _ = q.roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ q.roots.card := Multiset.toFinset_card_le _
    _ ≤ q.natDegree := Polynomial.card_roots' q
    _ ≤ 2 * n := hq_deg

private lemma invSpeedCurve_aemeasurable {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n)
    {curve curve' : ℝ → ℂ} (hc_cont : Continuous curve) (hc'_cont : Continuous curve')
    (crit : Finset ℝ)
    (hreg_crit : ∀ r : ℝ, r ∉ crit → ∀ z : ℂ, Q.eval z = curve r → Q.derivative.eval z ≠ 0)
    {a b : ℝ} :
    AEMeasurable (fun r : ℝ => invSpeedAt Q (curve r) * ‖curve' r‖) (volume.restrict (Icc a b)) := by
  have hcont : ContinuousOn (fun r : ℝ => invSpeedAt Q (curve r) * ‖curve' r‖) (Ioo a b \ (crit : Set ℝ)) := by
    refine ContinuousOn.mul ?_ hc'_cont.norm.continuousOn
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
    rintro ⟨r₀, hr₀_Ioo, hr₀_nc⟩
    have hreg : ∀ z : ℂ, Q.eval z = curve r₀ → Q.derivative.eval z ≠ 0 :=
      hreg_crit r₀ (by simpa using hr₀_nc)
    obtain ⟨δ, ψ, hδ_pos, hδ_sub, hψc, hψQ, hψinj, hψsurj⟩ :=
      local_branches_at_reg_curve (by omega) hQm hQd hc_cont hr₀_Ioo hreg
    have hopen : IsOpen (Ioo (r₀ - δ) (r₀ + δ) \ (crit : Set ℝ)) :=
      isOpen_Ioo.sdiff crit.finite_toSet.isClosed
    have hmem : r₀ ∈ Ioo (r₀ - δ) (r₀ + δ) \ (crit : Set ℝ) := ⟨⟨by linarith, by linarith⟩, hr₀_nc⟩
    have heq_on : ∀ r ∈ Ioo (r₀ - δ) (r₀ + δ) \ (crit : Set ℝ),
        invSpeedAt Q (curve r) = ∑ j : Fin n, (‖Q.derivative.eval (ψ j r)‖)⁻¹ := by
      intro r hr
      have hreg_r : ∀ z : ℂ, Q.eval z = curve r → Q.derivative.eval z ≠ 0 :=
        hreg_crit r (by simpa using hr.2)
      obtain ⟨w, hwinj, -, hwsurj, hwsum⟩ := poly_regular_roots_equiv (by omega) hQd hreg_r
      dsimp [invSpeedAt]
      rw [hwsum]
      have hf : ∀ j : Fin n, ∃ k : Fin n, w k = ψ j r := fun j => hwsurj (ψ j r) (hψQ j r hr.1)
      choose f hf using hf
      have hfinj : Function.Injective f := fun i j hij =>
        hψinj r hr.1 (show ψ i r = ψ j r by rw [← hf i, ← hf j, hij])
      let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
      rw [← Equiv.sum_comp e]
      exact Finset.sum_congr rfl fun j _ => by rw [show w (e j) = ψ j r from hf j]
    have hsum_cont : ContinuousAt (fun r => ∑ j : Fin n, (‖Q.derivative.eval (ψ j r)‖)⁻¹) r₀ := by
      refine tendsto_finsetSum _ fun j _ => ?_
      refine ((Q.derivative.continuous.continuousAt.comp
        ((hψc j).continuousAt (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩))).norm).inv₀ ?_
      exact norm_ne_zero_iff.mpr (hreg (ψ j r₀) (hψQ j r₀ ⟨by linarith, by linarith⟩))
    have hca : ContinuousAt (fun r => invSpeedAt Q (curve r)) r₀ := by
      refine hsum_cont.congr ?_
      filter_upwards [hopen.mem_nhds hmem] with r hr
      exact (heq_on r hr).symm
    exact ContinuousAt.comp (g := fun r => invSpeedAt Q (curve r)) hca continuous_subtype_val.continuousAt
  have hmeas_s : MeasurableSet (Ioo a b \ (crit : Set ℝ)) :=
    measurableSet_Ioo.diff crit.finite_toSet.measurableSet
  have hae_set : (Ioo a b \ (crit : Set ℝ) : Set ℝ) =ᵐ[volume] Icc a b := by
    have hdiff : (Ioo a b \ (crit : Set ℝ) : Set ℝ) =ᵐ[volume] Ioo a b :=
      sdiff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right (crit.finite_toSet.measure_zero volume))
    exact hdiff.trans Ioo_ae_eq_Icc
  rw [← Measure.restrict_congr_set hae_set]
  exact hcont.aemeasurable hmeas_s

private lemma crofton_Icc_bochner_curve {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n)
    {curve curve' : ℝ → ℂ} (hc_inj : Function.Injective curve)
    (hc_deriv : ∀ r : ℝ, HasStrictDerivAt curve (curve' r) r)
    (hc'_cont : Continuous curve')
    (crit : Finset ℝ)
    (hreg_crit : ∀ r : ℝ, r ∉ crit → ∀ z : ℂ, Q.eval z = curve r → Q.derivative.eval z ≠ 0)
    {a b M_bound : ℝ} (hab : a < b) (hM_nonneg : 0 ≤ M_bound)
    (hcurve_bound : ∀ r ∈ Icc a b, ‖curve r‖ ≤ M_bound)
    {K : ℕ}
    (hslice_ae : ∀ᵐ (θ : ℝ) ∂(volume.restrict (Set.Ioo (0 : ℝ) Real.pi)), ∀ h : ℝ,
      ({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
        curve '' Icc a b}).Finite ∧
      ({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
        curve '' Icc a b}).ncard ≤ K) :
    (∀ᵐ θ ∂(volume.restrict (Set.Ioo (0 : ℝ) Real.pi)),
      Integrable (fun h : ℝ => Ncount Q (curve '' Icc a b) θ h)) ∧
    IntegrableOn (fun θ : ℝ => ∫ h : ℝ, Ncount Q (curve '' Icc a b) θ h)
      (Set.Ioo (0 : ℝ) Real.pi) ∧
    (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, Ncount Q (curve '' Icc a b) θ h =
      ∫ r in Set.Icc a b, invSpeedAt Q (curve r) * ‖curve' r‖ := by
  have hc_cont : Continuous curve := continuous_iff_continuousAt.mpr fun r => (hc_deriv r).hasDerivAt.continuousAt
  obtain ⟨hm_h, hm_θ, heq_ioc⟩ := crofton_on_Ioc_aux_curve hn hQm hQd hc_inj hc_deriv hc'_cont
    (crit.filter (fun r => r ∈ Ioo a b)).card a b hab.le crit rfl (fun r _ hr => hreg_crit r hr)
  have hIcc_ae_h : ∀ θ : ℝ,
      (fun h : ℝ => (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ curve '' Icc a b}).encard : ℝ≥0∞)) =ᵐ[volume]
      (fun h : ℝ => (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ curve '' Ioc a b}).encard : ℝ≥0∞)) := by
    intro θ
    filter_upwards [encard_singleton_ae_zero (Q := Q) (by omega) (curve a) θ] with h ha0
    have hnoa : ∀ x : ℝ, Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I)) ≠ curve a := by
      intro x hx
      have hne : {x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I)) = curve a}.Nonempty := ⟨x, hx⟩
      have h0 : ({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I)) = curve a}).encard = 0 :=
        ENat.toENNReal_eq_zero.mp ha0
      exact (Set.encard_pos.mpr hne).ne' h0
    have hset : {x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ curve '' Icc a b} =
        {x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ curve '' Ioc a b} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Icc, Set.mem_Ioc]
      constructor
      · rintro ⟨r, ⟨hr1, hr2⟩, hrQ⟩
        rcases eq_or_lt_of_le hr1 with rfl | hrlt
        · exact absurd hrQ.symm (hnoa x)
        · exact ⟨r, ⟨hrlt, hr2⟩, hrQ⟩
      · rintro ⟨r, ⟨hr1, hr2⟩, hrQ⟩
        exact ⟨r, ⟨hr1.le, hr2⟩, hrQ⟩
    rw [hset]
  have hmeas_Icc_h : ∀ θ : ℝ, AEMeasurable (fun h : ℝ =>
      (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ curve '' Icc a b}).encard : ℝ≥0∞)) volume :=
    fun θ => (hm_h θ).congr (hIcc_ae_h θ).symm
  have hinner_Icc : ∀ θ : ℝ,
      ∫⁻ h : ℝ, (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ curve '' Icc a b}).encard : ℝ≥0∞) =
      ∫⁻ h : ℝ, (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ curve '' Ioc a b}).encard : ℝ≥0∞) :=
    fun θ => lintegral_congr_ae (hIcc_ae_h θ)
  have hmeas_Icc_θ : AEMeasurable (fun θ : ℝ =>
      ∫⁻ h : ℝ, (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ curve '' Icc a b}).encard : ℝ≥0∞))
      (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) := by
    simp_rw [hinner_Icc]
    exact hm_θ
  have hlintegral_Icc :
      ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi,
        ∫⁻ h : ℝ, (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ curve '' Icc a b}).encard : ℝ≥0∞) =
      2 * ∫⁻ r in Icc a b, ENNReal.ofReal (invSpeedAt Q (curve r) * ‖curve' r‖) := by
    simp_rw [hinner_Icc]
    rw [heq_ioc]
    congr 1
    exact MeasureTheory.setLIntegral_congr Ioc_ae_eq_Icc
  obtain ⟨R, hR_pos, hR_bound⟩ := poly_norm_bound_of_eval_le hQm (by omega) M_bound hM_nonneg
  have hzero_outside : ∀ (θ h : ℝ), R < |h| → Ncount Q (curve '' Icc a b) θ h = 0 := by
    intro θ h hh
    have hemp : {x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ curve '' Icc a b} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨r, hr, hrQ⟩
      set z := Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)
      have hnormQ : ‖Q.eval z‖ ≤ M_bound := by
        rw [← hrQ]; exact hcurve_bound r hr
      have hzR : ‖z‖ ≤ R := hR_bound z hnormQ
      have hhle : |h| ≤ ‖z‖ := by
        dsimp [z]
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
        have := Complex.abs_im_le_norm ((x : ℂ) + (h : ℂ) * Complex.I)
        simpa using this
      linarith
    dsimp [Ncount]
    rw [hemp]
    simp
  have hgood_θ : ∀ θ : ℝ,
      (∀ h : ℝ,
        ({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
          curve '' Icc a b}).Finite ∧
        ({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
          curve '' Icc a b}).ncard ≤ K) →
      (∀ h : ℝ, (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ curve '' Icc a b}).encard : ℝ≥0∞) =
        ENNReal.ofReal (Ncount Q (curve '' Icc a b) θ h)) ∧
      Integrable (fun h : ℝ => Ncount Q (curve '' Icc a b) θ h) ∧
      ∫ h : ℝ, Ncount Q (curve '' Icc a b) θ h =
        (∫⁻ h : ℝ, (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ curve '' Icc a b}).encard : ℝ≥0∞)).toReal ∧
      ∫ h : ℝ, Ncount Q (curve '' Icc a b) θ h ≤ 2 * R * (K : ℝ) := by
    intro θ hfin_le
    have henc : ∀ h : ℝ, (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ curve '' Icc a b}).encard : ℝ≥0∞) =
        ENNReal.ofReal (Ncount Q (curve '' Icc a b) θ h) := by
      intro h
      dsimp [Ncount]
      rw [← (hfin_le h).1.cast_ncard_eq, ENNReal.ofReal_natCast]
      simp
    have hle_K : ∀ h : ℝ, Ncount Q (curve '' Icc a b) θ h ≤ (K : ℝ) := fun h => by
      dsimp [Ncount]; exact_mod_cast (hfin_le h).2
    have hnn_N : ∀ h : ℝ, 0 ≤ Ncount Q (curve '' Icc a b) θ h := fun _ => Nat.cast_nonneg _
    have hmeas_N : AEStronglyMeasurable (fun h : ℝ => Ncount Q (curve '' Icc a b) θ h) volume := by
      have hm := ENNReal.measurable_toReal.comp_aemeasurable (hmeas_Icc_h θ)
      refine hm.aestronglyMeasurable.congr (ae_of_all _ fun h => ?_)
      dsimp only [Function.comp_apply]
      rw [henc h, ENNReal.toReal_ofReal (hnn_N h)]
    have hdom_int : Integrable ((Icc (-R) R).indicator (fun _ : ℝ => (K : ℝ))) volume :=
      (integrableOn_const (C := (K : ℝ)) (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
    have hint_N : Integrable (fun h : ℝ => Ncount Q (curve '' Icc a b) θ h) := by
      refine hdom_int.mono' hmeas_N (ae_of_all _ fun h => ?_)
      rw [Real.norm_of_nonneg (hnn_N h)]
      by_cases hh : h ∈ Icc (-R) R
      · rw [Set.indicator_of_mem hh]; exact hle_K h
      · rw [Set.indicator_of_notMem hh]
        have hgt : R < |h| := by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hh
          rcases hh with h1 | h2
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; exact h2
        rw [hzero_outside θ h hgt]
    have hint_eq : ∫ h : ℝ, Ncount Q (curve '' Icc a b) θ h =
        (∫⁻ h : ℝ, (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ curve '' Icc a b}).encard : ℝ≥0∞)).toReal := by
      simp_rw [henc]
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn_N) hmeas_N]
    have hint_le : ∫ h : ℝ, Ncount Q (curve '' Icc a b) θ h ≤ 2 * R * (K : ℝ) := by
      calc ∫ h : ℝ, Ncount Q (curve '' Icc a b) θ h
          ≤ ∫ h : ℝ, (Icc (-R) R).indicator (fun _ : ℝ => (K : ℝ)) h := by
            refine integral_mono hint_N hdom_int fun h => ?_
            by_cases hh : h ∈ Icc (-R) R
            · rw [Set.indicator_of_mem hh]; exact hle_K h
            · rw [Set.indicator_of_notMem hh]
              have hgt : R < |h| := by
                rw [Set.mem_Icc, not_and_or, not_le, not_le] at hh
                rcases hh with h1 | h2
                · rw [abs_of_neg (by linarith)]; linarith
                · rw [abs_of_pos (by linarith)]; exact h2
              rw [hzero_outside θ h hgt]
        _ = 2 * R * (K : ℝ) := by
            rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
              Real.volume_real_Icc_of_le (by linarith)]
            ring
    exact ⟨henc, hint_N, hint_eq, hint_le⟩
  have hae_int_h : ∀ᵐ θ ∂(volume.restrict (Set.Ioo (0 : ℝ) Real.pi)),
      Integrable (fun h : ℝ => Ncount Q (curve '' Icc a b) θ h) := by
    filter_upwards [hslice_ae] with θ hθ
    exact (hgood_θ θ hθ).2.1
  have hmeas_out : AEStronglyMeasurable (fun θ : ℝ => ∫ h : ℝ, Ncount Q (curve '' Icc a b) θ h)
      (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) := by
    have hm := ENNReal.measurable_toReal.comp_aemeasurable hmeas_Icc_θ
    refine hm.aestronglyMeasurable.congr ?_
    filter_upwards [hslice_ae] with θ hθ
    exact (hgood_θ θ hθ).2.2.1.symm
  have hint_out : IntegrableOn (fun θ : ℝ => ∫ h : ℝ, Ncount Q (curve '' Icc a b) θ h)
      (Set.Ioo (0 : ℝ) Real.pi) := by
    refine (integrableOn_const (C := 2 * R * (K : ℝ)) (hs := measure_Ioo_lt_top.ne)).mono' hmeas_out ?_
    filter_upwards [hslice_ae] with θ hθ
    have hnn : 0 ≤ ∫ h : ℝ, Ncount Q (curve '' Icc a b) θ h := integral_nonneg fun _ => Nat.cast_nonneg _
    rw [Real.norm_of_nonneg hnn]
    exact (hgood_θ θ hθ).2.2.2
  have hlhs_eq : ENNReal.ofReal (∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, Ncount Q (curve '' Icc a b) θ h) =
      ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
        (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ curve '' Icc a b}).encard : ℝ≥0∞) := by
    rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_out
      (ae_of_all _ fun _ => integral_nonneg fun _ => Nat.cast_nonneg _)]
    refine lintegral_congr_ae ?_
    filter_upwards [hslice_ae] with θ hθ
    obtain ⟨henc, hint_N, -, -⟩ := hgood_θ θ hθ
    rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_N (ae_of_all _ fun _ => Nat.cast_nonneg _)]
    exact lintegral_congr fun h => (henc h).symm
  have hrhs_lt_top : ∫⁻ r in Icc a b, ENNReal.ofReal (invSpeedAt Q (curve r) * ‖curve' r‖) < ⊤ := by
    have h2lt : 2 * ∫⁻ r in Icc a b, ENNReal.ofReal (invSpeedAt Q (curve r) * ‖curve' r‖) < ⊤ := by
      rw [← hlintegral_Icc, ← hlhs_eq]
      exact ENNReal.ofReal_lt_top
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop] at h2lt
    simp at h2lt
  have hS_meas : AEStronglyMeasurable (fun r : ℝ => invSpeedAt Q (curve r) * ‖curve' r‖)
      (volume.restrict (Icc a b)) :=
    (invSpeedCurve_aemeasurable hn hQm hQd hc_cont hc'_cont crit hreg_crit).aestronglyMeasurable
  have hS_nonneg : ∀ r : ℝ, 0 ≤ invSpeedAt Q (curve r) * ‖curve' r‖ := fun r => by
    have h1 : 0 ≤ invSpeedAt Q (curve r) := Multiset.sum_nonneg fun y hy => by
      obtain ⟨z, -, rfl⟩ := Multiset.mem_map.mp hy; positivity
    exact mul_nonneg h1 (norm_nonneg _)
  have hint_rhs : IntegrableOn (fun r : ℝ => invSpeedAt Q (curve r) * ‖curve' r‖) (Set.Icc a b) := by
    refine ⟨hS_meas, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (∫⁻ r in Icc a b, ‖invSpeedAt Q (curve r) * ‖curve' r‖‖ₑ) =
        ∫⁻ r in Icc a b, ENNReal.ofReal (invSpeedAt Q (curve r) * ‖curve' r‖) := by
      refine setLIntegral_congr_fun measurableSet_Icc fun r _ => ?_
      rw [Real.enorm_eq_ofReal (hS_nonneg r)]
    rw [heq]
    exact hrhs_lt_top
  refine ⟨hae_int_h, hint_out, ?_⟩
  have heq_ofReal : ENNReal.ofReal (∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, Ncount Q (curve '' Icc a b) θ h) =
      ENNReal.ofReal (2 * ∫ r in Set.Icc a b, invSpeedAt Q (curve r) * ‖curve' r‖) := by
    rw [hlhs_eq, hlintegral_Icc,
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
      MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_rhs (ae_of_all _ hS_nonneg)]
  have h2eq : ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, Ncount Q (curve '' Icc a b) θ h =
      2 * ∫ r in Set.Icc a b, invSpeedAt Q (curve r) * ‖curve' r‖ :=
    (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg fun _ => integral_nonneg fun _ => Nat.cast_nonneg _)
      (mul_nonneg (by norm_num) (integral_nonneg hS_nonneg))).mp heq_ofReal
  linarith

/- Section 5: Mobius curve properties and Main Theorem H1 -/

private noncomputable def MbCurve (τ : ℝ) (r : ℝ) : ℂ :=
  (r : ℂ) / (1 - Complex.I * (τ : ℂ) * (r : ℂ))

private noncomputable def MbCurve' (τ : ℝ) (r : ℝ) : ℂ :=
  ((1 - Complex.I * (τ : ℂ) * (r : ℂ)) ^ 2)⁻¹

private lemma MbCurve_denom_ne_zero (τ r : ℝ) :
    1 - Complex.I * (τ : ℂ) * (r : ℂ) ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  simp at hre

private lemma MbCurve_inj (τ : ℝ) : Function.Injective (MbCurve τ) := by
  intro r₁ r₂ heq
  dsimp [MbCurve] at heq
  have hd1 := MbCurve_denom_ne_zero τ r₁
  have hd2 := MbCurve_denom_ne_zero τ r₂
  have hcross : (r₁ : ℂ) * (1 - Complex.I * (τ : ℂ) * (r₂ : ℂ)) =
      (r₂ : ℂ) * (1 - Complex.I * (τ : ℂ) * (r₁ : ℂ)) :=
    (div_eq_div_iff hd1 hd2).mp heq
  have hdiff : (r₁ : ℂ) = (r₂ : ℂ) := by linear_combination hcross
  exact Complex.ofReal_injective hdiff

private lemma ofReal_hasStrictDerivAt (r : ℝ) :
    HasStrictDerivAt (fun t : ℝ => (t : ℂ)) 1 r := by
  have h := Complex.ofRealCLM.hasStrictFDerivAt (x := r)
  have hlin : Complex.ofRealCLM = ContinuousLinearMap.toSpanSingleton ℝ (1 : ℂ) := by
    ext
    simp
  show HasStrictFDerivAt (fun t : ℝ => (t : ℂ))
    (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℂ)) r
  rw [← hlin]
  exact h

private lemma MbCurve_hasStrictDerivAt (τ r : ℝ) :
    HasStrictDerivAt (MbCurve τ) (MbCurve' τ r) r := by
  have hnum : HasStrictDerivAt (fun t : ℝ => (t : ℂ)) 1 r := ofReal_hasStrictDerivAt r
  have hden : HasStrictDerivAt (fun t : ℝ => 1 - Complex.I * (τ : ℂ) * (t : ℂ))
      (-(Complex.I * (τ : ℂ))) r := by
    have h1 := (hasStrictDerivAt_const r (1 : ℂ)).sub (hnum.const_mul (Complex.I * (τ : ℂ)))
    have hfun : ((fun _ : ℝ => (1 : ℂ)) - fun t : ℝ => Complex.I * (τ : ℂ) * (t : ℂ)) =
        (fun t : ℝ => 1 - Complex.I * (τ : ℂ) * (t : ℂ)) := rfl
    have hval0 : (0 : ℂ) - Complex.I * (τ : ℂ) * 1 = -(Complex.I * (τ : ℂ)) := by ring
    rwa [hfun, hval0] at h1
  have hdiv := hnum.div hden (MbCurve_denom_ne_zero τ r)
  have hval : (1 * (1 - Complex.I * (τ : ℂ) * (r : ℂ)) - (r : ℂ) * -(Complex.I * (τ : ℂ))) /
      (1 - Complex.I * (τ : ℂ) * (r : ℂ)) ^ 2 = MbCurve' τ r := by
    dsimp [MbCurve']
    have htop : 1 * (1 - Complex.I * (τ : ℂ) * (r : ℂ)) - (r : ℂ) * -(Complex.I * (τ : ℂ)) = 1 := by
      ring
    rw [htop, one_div]
  rw [hval] at hdiv
  exact hdiv

private lemma MbCurve'_continuous (τ : ℝ) : Continuous (MbCurve' τ) := by
  unfold MbCurve'
  refine Continuous.inv₀ ?_ fun r => pow_ne_zero 2 (MbCurve_denom_ne_zero τ r)
  exact ((continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)).pow 2)

private lemma MbCurve'_norm (τ r : ℝ) :
    ‖MbCurve' τ r‖ = (1 + τ ^ 2 * r ^ 2)⁻¹ := by
  dsimp [MbCurve']
  rw [norm_inv, norm_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re,
    Complex.I_im, Complex.ofReal_im, Complex.sub_im, Complex.one_im, Complex.mul_im]
  ring_nf

private lemma MbCurve_norm_le (τ r : ℝ) : ‖MbCurve τ r‖ ≤ |r| := by
  dsimp [MbCurve]
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
  have h1 : (1 : ℝ) ≤ ‖1 - Complex.I * (τ : ℂ) * (r : ℂ)‖ := by
    have hre := Complex.abs_re_le_norm (1 - Complex.I * (τ : ℂ) * (r : ℂ))
    simpa using hre
  exact div_le_self (abs_nonneg r) h1

private lemma MbCurve_im_eq (τ r : ℝ) :
    (MbCurve τ r).im = τ * ‖MbCurve τ r‖ ^ 2 := by
  dsimp [MbCurve]
  rw [Complex.div_im, norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    ← Complex.normSq_eq_norm_sq]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.one_re,
    Complex.mul_re, Complex.I_re, Complex.I_im, Complex.sub_im, Complex.one_im, Complex.mul_im]
  ring

private lemma MbCurve_inv_re (τ r : ℝ) :
    (MbCurve τ r / (1 + Complex.I * (τ : ℂ) * MbCurve τ r)).re = r := by
  dsimp [MbCurve]
  have hd : 1 - Complex.I * (τ : ℂ) * (r : ℂ) ≠ 0 := MbCurve_denom_ne_zero τ r
  have hden : 1 + Complex.I * (τ : ℂ) * ((r : ℂ) / (1 - Complex.I * (τ : ℂ) * (r : ℂ))) =
      1 / (1 - Complex.I * (τ : ℂ) * (r : ℂ)) := by
    field_simp [hd]
    ring
  rw [hden, div_div_div_cancel_right₀ hd, div_one, Complex.ofReal_re]

theorem main_H1 :
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro n hn τ F P hτ _hτ0 hFm hFd _hFc _hFre _hP0 hflow
  obtain ⟨hGm, hGd, -⟩ := hflow 1 ⟨zero_le_one, le_rfl⟩
  dsimp only
  let Ib : Set ℂ := {w | w.im = 0 ∧ |w.re| ≤ 3}
  let Mb : ℂ → ℂ := fun w => w / (1 - Complex.I * (τ : ℂ) * w)
  let S : ℂ[X] → ℂ → ℝ := fun Q w =>
    ((Q - C w).roots.map (fun z => (‖Q.derivative.eval z‖)⁻¹)).sum
  have hIb_eq : Ib = ((↑) : ℝ → ℂ) '' Icc (-3 : ℝ) 3 := by
    ext w
    simp only [Ib, Set.mem_ofPred_eq, Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨him, hre⟩
      refine ⟨w.re, abs_le.mp hre, Complex.ext (by simp) (by simp [him])⟩
    · rintro ⟨r, ⟨hr1, hr2⟩, rfl⟩
      exact ⟨by simp, by simpa using abs_le.mpr ⟨hr1, hr2⟩⟩
  have hMbIb_eq : Mb '' Ib = MbCurve τ '' Icc (-3 : ℝ) 3 := by
    rw [hIb_eq, ← Set.image_comp]
    rfl
  -- Part 1: Crofton for F on Ib
  have hF_crit_reg : ∀ r : ℝ,
      r ∉ F.derivative.roots.toFinset.image (fun z => (F.eval z).re) →
      ∀ z : ℂ, F.eval z = (r : ℂ) → F.derivative.eval z ≠ 0 := by
    intro r hr z hz hdz
    have hF'_ne : F.derivative ≠ 0 := poly_derivative_ne_zero (by omega) hFm hFd
    have hz_mem : z ∈ F.derivative.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hF'_ne, Polynomial.IsRoot.def]; exact hdz
    exact hr (Finset.mem_image.mpr ⟨z, hz_mem, by rw [hz]; simp⟩)
  have hF_slice_ae : ∀ᵐ (θ : ℝ) ∂(volume.restrict (Set.Ioo (0 : ℝ) Real.pi)), ∀ h : ℝ,
      ({x : ℝ | F.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
        ((↑) : ℝ → ℂ) '' Icc (-3 : ℝ) 3}).Finite ∧
      ({x : ℝ | F.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
        ((↑) : ℝ → ℂ) '' Icc (-3 : ℝ) 3}).ncard ≤ n := by
    filter_upwards [sin_mul_ne_zero_ae (by omega : 1 ≤ n)] with θ hsin h
    obtain ⟨hfin, hle⟩ := slice_im_roots_finite_le hFm hFd θ h hsin
    have hsub : {x : ℝ | F.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
        ((↑) : ℝ → ℂ) '' Icc (-3 : ℝ) 3} ⊆
        {x : ℝ | (F.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0} := by
      rintro x ⟨r, -, hrQ⟩
      simp only [Set.mem_ofPred_eq]
      rw [← hrQ]; simp
    exact ⟨hfin.subset hsub, (Set.ncard_le_ncard hsub hfin).trans hle⟩
  obtain ⟨hF_ae_int, hF_int_out, hF_eq⟩ := crofton_Icc_bochner_curve (by omega : 2 ≤ n) hFm hFd
    (curve := ((↑) : ℝ → ℂ)) (curve' := fun _ => (1 : ℂ))
    Complex.ofReal_injective ofReal_hasStrictDerivAt continuous_const
    (F.derivative.roots.toFinset.image (fun z => (F.eval z).re)) hF_crit_reg
    (a := -3) (b := 3) (M_bound := 3) (by norm_num) (by norm_num)
    (fun r hr => by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr hr)
    hF_slice_ae
  -- Part 2: Crofton for P 1 on Mb '' Ib
  let critG : Finset ℝ :=
    (P 1).derivative.roots.toFinset.image (fun z => ((P 1).eval z / (1 + Complex.I * (τ : ℂ) * (P 1).eval z)).re)
  have hG_crit_reg : ∀ r : ℝ, r ∉ critG → ∀ z : ℂ, (P 1).eval z = MbCurve τ r → (P 1).derivative.eval z ≠ 0 := by
    intro r hr z hz hdz
    have hG'_ne : (P 1).derivative ≠ 0 := poly_derivative_ne_zero (by omega) hGm hGd
    have hz_mem : z ∈ (P 1).derivative.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hG'_ne, Polynomial.IsRoot.def]; exact hdz
    exact hr (Finset.mem_image.mpr ⟨z, hz_mem, by rw [hz]; exact MbCurve_inv_re τ r⟩)
  have hG_slice_ae : ∀ᵐ (θ : ℝ) ∂(volume.restrict (Set.Ioo (0 : ℝ) Real.pi)), ∀ h : ℝ,
      ({x : ℝ | (P 1).eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
        MbCurve τ '' Icc (-3 : ℝ) 3}).Finite ∧
      ({x : ℝ | (P 1).eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
        MbCurve τ '' Icc (-3 : ℝ) 3}).ncard ≤ 2 * n := by
    refine ae_of_all _ fun θ h => ?_
    obtain ⟨hfin, hle⟩ := slice_circ_roots_finite_le (by omega : 1 ≤ n) hGm hGd hτ θ h
    have hsub : {x : ℝ | (P 1).eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
        MbCurve τ '' Icc (-3 : ℝ) 3} ⊆
        {x : ℝ | ((P 1).eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im =
          τ * ‖(P 1).eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))‖ ^ 2} := by
      rintro x ⟨r, -, hrQ⟩
      simp only [Set.mem_ofPred_eq]
      rw [← hrQ]
      exact MbCurve_im_eq τ r
    exact ⟨hfin.subset hsub, (Set.ncard_le_ncard hsub hfin).trans hle⟩
  obtain ⟨hG_ae_int, hG_int_out, hG_eq⟩ := crofton_Icc_bochner_curve (by omega : 2 ≤ n) hGm hGd
    (curve := MbCurve τ) (curve' := MbCurve' τ)
    (MbCurve_inj τ) (MbCurve_hasStrictDerivAt τ) (MbCurve'_continuous τ)
    critG hG_crit_reg
    (a := -3) (b := 3) (M_bound := 3) (by norm_num) (by norm_num)
    (fun r hr => (MbCurve_norm_le τ r).trans (abs_le.mpr hr))
    hG_slice_ae
  -- Rewrite in terms of Ib and Mb '' Ib
  rw [← hIb_eq] at hF_ae_int hF_int_out hF_eq
  rw [← hMbIb_eq] at hG_ae_int hG_int_out hG_eq
  have hdiff_ae_int : ∀ᵐ θ ∂(volume.restrict (Set.Ioo (0 : ℝ) Real.pi)),
      Integrable (fun h : ℝ => Ncount (P 1) (Mb '' Ib) θ h - Ncount F Ib θ h) := by
    filter_upwards [hG_ae_int, hF_ae_int] with θ hG hF
    exact hG.sub hF
  have hinner_diff : (fun θ : ℝ => ∫ h : ℝ, (Ncount (P 1) (Mb '' Ib) θ h - Ncount F Ib θ h)) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) Real.pi)]
      (fun θ : ℝ => (∫ h : ℝ, Ncount (P 1) (Mb '' Ib) θ h) - ∫ h : ℝ, Ncount F Ib θ h) := by
    filter_upwards [hG_ae_int, hF_ae_int] with θ hG hF
    exact integral_sub hG hF
  have hdiff_int_out : IntegrableOn (fun θ : ℝ => ∫ h : ℝ, (Ncount (P 1) (Mb '' Ib) θ h - Ncount F Ib θ h))
      (Set.Ioo (0 : ℝ) Real.pi) :=
    (hG_int_out.sub hF_int_out).congr_fun_ae hinner_diff.symm
  have hD_eq : (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi,
      ∫ h : ℝ, (Ncount (P 1) (Mb '' Ib) θ h - Ncount F Ib θ h) =
      (∫ r in Set.Icc (-3 : ℝ) 3, S (P 1) (Mb (r : ℂ)) / (1 + τ ^ 2 * r ^ 2)) -
      (∫ r in Set.Icc (-3 : ℝ) 3, S F (r : ℂ)) := by
    rw [integral_congr_ae hinner_diff, integral_sub hG_int_out hF_int_out, mul_sub, hG_eq, hF_eq]
    congr 1
    · refine setIntegral_congr_fun measurableSet_Icc fun r _ => ?_
      rw [MbCurve'_norm τ r, div_eq_mul_inv]
      rfl
    · refine setIntegral_congr_fun measurableSet_Icc fun r _ => ?_
      rw [norm_one, mul_one]
      rfl
  exact ⟨hdiff_ae_int, hdiff_int_out, hD_eq⟩

end Erdos114B1Crofton

theorem OMA.solution :
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 :=
  Erdos114B1Crofton.main_H1
