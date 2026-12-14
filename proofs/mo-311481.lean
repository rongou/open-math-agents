import OMAStatements.S_mo_311481
import Mathlib

open MeasureTheory Filter Topology
open scoped ENNReal NNReal


noncomputable section

namespace LiebOpen

section Def
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasureSpace V]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `g` is the weak derivative of `f` in the direction `e`. -/
def IsWeakDeriv (f g : V → F) (e : V) : Prop :=
  ∀ φ : V → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
    ∫ x, fderiv ℝ φ x e • f x = - ∫ x, φ x • g x

/-- The `L²` size of the increment of `f` in the direction `e`, at step `t`. -/
def dq (f : V → F) (e : V) (t : ℝ) : ℝ≥0∞ :=
  eLpNorm (fun x => f (x + t • e) - f x) 2 volume
end Def

section Bridge
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasureSpace V] [BorelSpace V] [(volume : Measure V).IsAddHaarMeasure]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

instance fact2top : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩

/-- Translation on `L²`. -/
def tr (a : V) (f : Lp F 2 (volume : Measure V)) : Lp F 2 (volume : Measure V) :=
  DomAddAct.mk a +ᵥ f

lemma tr_ae (a : V) (f : Lp F 2 (volume : Measure V)) :
    tr a f =ᵐ[volume] fun x => f (x + a) := by
  have h := DomAddAct.vadd_Lp_ae_eq (DomAddAct.mk a) f
  refine h.trans (Eventually.of_forall fun x => ?_)
  simp [add_comm]

lemma norm_tr (a : V) (f : Lp F 2 (volume : Measure V)) : ‖tr a f‖ = ‖f‖ :=
  DomAddAct.norm_vadd_Lp _ _

lemma continuous_tr (e : V) (f : Lp F 2 (volume : Measure V)) :
    Continuous fun s : ℝ => tr (s • e) f := by
  have : ProperSpace V := FiniteDimensional.proper_real V
  have h1 : Continuous fun s : ℝ => DomAddAct.mk (s • e) :=
    DomAddAct.continuous_mk.comp (by fun_prop)
  exact h1.vadd continuous_const

lemma tr_zero (f : Lp F 2 (volume : Measure V)) : tr (0 : V) f = f := by
  simp [tr]

lemma integrable_smul22 {f : V → F} {φ : V → ℝ} (hf : MemLp f 2 (volume : Measure V))
    (hφ : MemLp φ 2 (volume : Measure V)) : Integrable (fun x => φ x • f x) volume := by
  have : MemLp (φ • f) 1 (volume : Measure V) := MemLp.smul hf hφ
  exact memLp_one_iff_integrable.1 this

/-- Pairing with a fixed `L²` function. -/
def pair (φ : V → ℝ) (hφ : MemLp φ 2 (volume : Measure V)) :
    Lp F 2 (volume : Measure V) →L[ℝ] F :=
  LinearMap.mkContinuous
    { toFun := fun h => ∫ x, φ x • h x
      map_add' := by
        intro a b
        have ha : Integrable (fun x => φ x • a x) volume := integrable_smul22 (Lp.memLp a) hφ
        have hb : Integrable (fun x => φ x • b x) volume := integrable_smul22 (Lp.memLp b) hφ
        rw [← integral_add ha hb]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add a b] with x hx
        rw [hx, Pi.add_apply, smul_add]
      map_smul' := by
        intro c a
        rw [RingHom.id_apply, ← integral_smul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c a] with x hx
        rw [hx, Pi.smul_apply, smul_comm] }
    (eLpNorm φ 2 volume).toReal
    (by
      intro h
      have hi : Integrable (fun x => φ x • h x) volume := integrable_smul22 (Lp.memLp h) hφ
      have h1 : ‖∫ x, φ x • h x‖ ≤ (eLpNorm (fun x => φ x • h x) 1 volume).toReal := by
        rw [eLpNorm_one_eq_lintegral_enorm, ← integral_norm_eq_lintegral_enorm hi.1]
        exact norm_integral_le_integral_norm _
      have h2 : eLpNorm (fun x => φ x • h x) 1 volume ≤ eLpNorm φ 2 volume * eLpNorm h 2 volume :=
        eLpNorm_smul_le_mul_eLpNorm (Lp.memLp h).1 hφ.1
      refine h1.trans ?_
      rw [Lp.norm_def, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top hφ.2.ne (Lp.eLpNorm_ne_top h)) h2)

lemma pair_apply (φ : V → ℝ) (hφ : MemLp φ 2 (volume : Measure V))
    (h : Lp F 2 (volume : Measure V)) : pair φ hφ h = ∫ x, φ x • h x := rfl

lemma pair_tr (φ : V → ℝ) (hφ : MemLp φ 2 (volume : Measure V)) (a : V)
    (f : V → F) (hf : MemLp f 2 (volume : Measure V)) :
    pair φ hφ (tr a (hf.toLp f)) = ∫ x, φ (x - a) • f x := by
  rw [pair_apply, ← integral_sub_right_eq_self (fun x => φ x • (tr a (hf.toLp f)) x) a]
  refine integral_congr_ae ?_
  have h1 := tr_ae a (hf.toLp f)
  have h2 := hf.coeFn_toLp
  have h3 := (measurePreserving_sub_right (volume : Measure V) a).quasiMeasurePreserving.ae h1
  filter_upwards [h3, h2] with x hx hx2
  simp only [hx, sub_add_cancel, hx2]

lemma memLp_test {φ : V → ℝ} (hc : Continuous φ) (hs : HasCompactSupport φ) :
    MemLp φ 2 (volume : Measure V) := hc.memLp_of_hasCompactSupport hs

lemma hasDerivAt_pair0 {f : V → F} {e : V} (hf : MemLp f 2 (volume : Measure V))
    {φ : V → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hs : HasCompactSupport φ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ x, φ (x - s • e) • f x)
      (-∫ x, fderiv ℝ φ (x - s • e) e • f x) s := by
  have hpv : ProperSpace V := FiniteDimensional.proper_real V
  -- the weak derivative tested against a translate
  have hφ' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => φ (x - s • e)) :=
    hφ.comp (contDiff_id.sub contDiff_const)
  have hs' : HasCompactSupport (fun x => φ (x - s • e)) :=
    hs.comp_homeomorph (Homeomorph.subRight (s • e))
  have hdiff : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hcf : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  -- compact set containing all the supports for `r ∈ ball s 1`
  let K : Set V := (fun p : V × ℝ => p.1 + p.2 • e) '' (tsupport φ ×ˢ Metric.closedBall s 1)
  have hK : IsCompact K :=
    (hs.isCompact.prod (isCompact_closedBall s 1)).image (by fun_prop)
  obtain ⟨C, hC⟩ : ∃ C, ∀ x, ‖fderiv ℝ φ x e‖ ≤ C := by
    have hc2 : HasCompactSupport (fun x => fderiv ℝ φ x e) := hs.fderiv_apply (𝕜 := ℝ) e
    exact hc2.exists_bound_of_continuous (hcf.clm_apply continuous_const)
  have hfl : LocallyIntegrable f (volume : Measure V) := hf.locallyIntegrable (by norm_num)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (μ := (volume : Measure V))
    (F := fun (r : ℝ) x => φ (x - r • e) • f x)
    (F' := fun (r : ℝ) x => (-(fderiv ℝ φ (x - r • e) e)) • f x)
    (x₀ := s) (s := Metric.ball s 1) (bound := fun x => K.indicator (fun x => C * ‖f x‖) x)
    (Metric.ball_mem_nhds s one_pos) ?_ ?_ ?_ ?_ ?_ ?_
  · convert key.2 using 1
    simp only [neg_smul, integral_neg]
  · filter_upwards with r
    exact ((hφ.continuous.comp (by fun_prop)).aestronglyMeasurable).smul hf.1
  · exact integrable_smul22 hf (memLp_test hφ'.continuous hs')
  · exact (((hcf.comp (by fun_prop : Continuous fun x : V => x - s • e)).clm_apply
      continuous_const).neg.aestronglyMeasurable).smul hf.1
  · filter_upwards with x r hr
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx, norm_smul, norm_neg]
      exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
    · rw [Set.indicator_of_notMem hx]
      have : fderiv ℝ φ (x - r • e) = 0 := by
        by_contra hne
        apply hx
        refine ⟨(x - r • e, r), ⟨?_, Metric.ball_subset_closedBall hr⟩, by simp⟩
        exact support_fderiv_subset ℝ (Function.mem_support.2 hne)
      simp [this]
  · refine (integrable_indicator_iff hK.measurableSet).2 ?_
    exact ((hfl.integrableOn_isCompact hK).norm).const_mul C
  · filter_upwards with x r hr
    have h2 : HasDerivAt (fun r : ℝ => x - r • e) (-e) r := by
      simpa using ((hasDerivAt_id r).smul_const e).const_sub x
    have h3 := ((hdiff (x - r • e)).hasFDerivAt.comp_hasDerivAt r h2)
    simp only [map_neg] at h3
    exact h3.smul_const (f x)

lemma hasDerivAt_pair {f g : V → F} {e : V} (hf : MemLp f 2 (volume : Measure V))
    (hw : IsWeakDeriv f g e)
    {φ : V → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hs : HasCompactSupport φ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ x, φ (x - s • e) • f x) (∫ x, φ (x - s • e) • g x) s := by
  have hφ' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => φ (x - s • e)) :=
    hφ.comp (contDiff_id.sub contDiff_const)
  have hs' : HasCompactSupport (fun x => φ (x - s • e)) :=
    hs.comp_homeomorph (Homeomorph.subRight (s • e))
  have hfd : ∀ x : V, fderiv ℝ (fun x => φ (x - s • e)) x e = fderiv ℝ φ (x - s • e) e := by
    intro x
    simp only [sub_eq_add_neg]; rw [fderiv_comp_add_right]
  have h1 := hw _ hφ' hs'
  simp only [hfd] at h1
  have h2 := hasDerivAt_pair0 (e := e) hf hφ hs s
  rwa [h1, neg_neg] at h2

lemma tr_sub_eq_integral {f g : V → F} {e : V} (hf : MemLp f 2 (volume : Measure V))
    (hg : MemLp g 2 (volume : Measure V)) (hw : IsWeakDeriv f g e) (t : ℝ) :
    tr (t • e) (hf.toLp f) - hf.toLp f = ∫ s in (0 : ℝ)..t, tr (s • e) (hg.toLp g) := by
  rw [← sub_eq_zero]
  set A := tr (t • e) (hf.toLp f) - hf.toLp f - ∫ s in (0 : ℝ)..t, tr (s • e) (hg.toLp g) with hA
  rw [Lp.eq_zero_iff_ae_eq_zero]
  have hAl : LocallyIntegrable A (volume : Measure V) := (Lp.memLp A).locallyIntegrable (by norm_num)
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hAl ?_
  intro φ hφ hs
  have hm := memLp_test hφ.continuous hs
  have hint : IntervalIntegrable (fun s : ℝ => tr (s • e) (hg.toLp g)) volume 0 t :=
    (continuous_tr e _).intervalIntegrable _ _
  have h1 : pair φ hm A = pair φ hm (tr (t • e) (hf.toLp f)) - pair φ hm (hf.toLp f)
      - ∫ s in (0 : ℝ)..t, pair φ hm (tr (s • e) (hg.toLp g)) := by
    rw [hA, map_sub, map_sub, ContinuousLinearMap.intervalIntegral_comp_comm _ hint]
  have h2 : ∫ s in (0 : ℝ)..t, pair φ hm (tr (s • e) (hg.toLp g))
      = pair φ hm (tr (t • e) (hf.toLp f)) - pair φ hm (hf.toLp f) := by
    have h3 : ∀ s ∈ Set.uIcc 0 t, HasDerivAt (fun s : ℝ => pair φ hm (tr (s • e) (hf.toLp f)))
        (pair φ hm (tr (s • e) (hg.toLp g))) s := by
      intro s _
      simp only [pair_tr]
      exact hasDerivAt_pair hf hw hφ hs s
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h3
      (((pair φ hm).continuous.comp (continuous_tr e _)).intervalIntegrable _ _)]
    simp only [zero_smul, tr_zero]
  rw [← pair_apply φ hm, h1, h2, sub_self]

lemma eLpNorm_tr_sub (f : V → F) (hf : MemLp f 2 (volume : Measure V)) (a : V) :
    tr a (hf.toLp f) - hf.toLp f =ᵐ[volume] fun x => f (x + a) - f x := by
  have h1 := tr_ae a (hf.toLp f)
  have h2 := hf.coeFn_toLp
  have h3 := (measurePreserving_add_right (volume : Measure V) a).quasiMeasurePreserving.ae h2
  filter_upwards [Lp.coeFn_sub (tr a (hf.toLp f)) (hf.toLp f), h1, h2, h3] with x ha hb hc hd
  rw [ha, Pi.sub_apply, hb, hc, hd]

/-- `L²` increments are controlled by the weak derivative. -/
lemma dq_le {f g : V → F} {e : V} (hf : MemLp f 2 (volume : Measure V))
    (hg : MemLp g 2 (volume : Measure V)) (hw : IsWeakDeriv f g e) {t : ℝ} (ht : 0 ≤ t) :
    dq f e t ≤ ENNReal.ofReal t * eLpNorm g 2 volume := by
  have h0 : dq f e t = ENNReal.ofReal ‖tr (t • e) (hf.toLp f) - hf.toLp f‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), dq]
    exact (eLpNorm_congr_ae (eLpNorm_tr_sub f hf (t • e))).symm
  rw [h0, tr_sub_eq_integral hf hg hw t]
  have h1 : ‖∫ s in (0 : ℝ)..t, tr (s • e) (hg.toLp g)‖ ≤ ‖hg.toLp g‖ * |t - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun s _ => (norm_tr _ _).le
  rw [sub_zero, abs_of_nonneg ht] at h1
  refine (ENNReal.ofReal_le_ofReal h1).trans ?_
  rw [ENNReal.ofReal_mul (norm_nonneg _), mul_comm, Lp.norm_toLp,
    ENNReal.ofReal_toReal hg.2.ne]

/-- Difference quotients converge in `L²` to the weak derivative. -/
lemma tendsto_quot {f g : V → F} {e : V} (hf : MemLp f 2 (volume : Measure V))
    (hg : MemLp g 2 (volume : Measure V)) (hw : IsWeakDeriv f g e) :
    Tendsto (fun t : ℝ => eLpNorm (fun x => t⁻¹ • (f (x + t • e) - f x) - g x) 2 volume)
      (𝓝[>] 0) (𝓝 0) := by
  have hd : HasDerivAt (fun t : ℝ => ∫ s in (0 : ℝ)..t, tr (s • e) (hg.toLp g))
      (tr ((0 : ℝ) • e) (hg.toLp g)) 0 :=
    intervalIntegral.integral_hasDerivAt_right
      ((continuous_tr e _).intervalIntegrable _ _)
      ((continuous_tr e _).stronglyMeasurableAtFilter _ _) (continuous_tr e _).continuousAt
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd
  simp only [zero_smul, tr_zero, zero_add, intervalIntegral.integral_same, sub_zero] at hd
  have hd2 : Tendsto (fun t : ℝ => t⁻¹ • (tr (t • e) (hf.toLp f) - hf.toLp f))
      (𝓝[>] 0) (𝓝 (hg.toLp g)) := by
    have := hd.mono_left (nhdsWithin_mono (0 : ℝ) (fun x (hx : x ∈ Set.Ioi 0) => ne_of_gt hx))
    simpa only [← tr_sub_eq_integral hf hg hw] using this
  have h3 := (tendsto_iff_edist_tendsto_0.1 hd2)
  refine h3.congr fun t => ?_
  rw [Lp.edist_def]
  refine eLpNorm_congr_ae ?_
  filter_upwards [Lp.coeFn_smul t⁻¹ (tr (t • e) (hf.toLp f) - hf.toLp f),
    eLpNorm_tr_sub f hf (t • e), hg.coeFn_toLp] with x h1 h2 h3
  simp only [Pi.sub_apply, h1, Pi.smul_apply, h3]
  rw [h2]

end Bridge
end LiebOpen
end

open MeasureTheory Filter Topology
open scoped ENNReal NNReal


noncomputable section

namespace LiebOpen

section Local
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasureSpace V] [BorelSpace V] [(volume : Measure V).IsAddHaarMeasure]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Localised increment bound. -/
lemma dq_restrict_le {f g : V → F} {e : V} (hf : MemLp f 2 (volume : Measure V))
    (hg : MemLp g 2 (volume : Measure V)) (hw : IsWeakDeriv f g e) {t : ℝ} (ht : 0 ≤ t)
    {A B : Set V} (hB : MeasurableSet B) (hAB : ∀ s ∈ Set.Icc 0 t, ∀ x ∈ A, x + s • e ∈ B) :
    eLpNorm (fun x => f (x + t • e) - f x) 2 (volume.restrict A) ≤
      ENNReal.ofReal t * eLpNorm g 2 (volume.restrict B) := by
  let R := LpToLpRestrictCLM V F ℝ (volume : Measure V) 2 A
  have hR : ∀ h : Lp F 2 (volume : Measure V),
      ‖R h‖ = (eLpNorm h 2 (volume.restrict A)).toReal := by
    intro h
    rw [Lp.norm_def]
    congr 1
    exact eLpNorm_congr_ae (LpToLpRestrictCLM_coeFn ℝ A h)
  have h0 : eLpNorm (fun x => f (x + t • e) - f x) 2 (volume.restrict A) =
      ENNReal.ofReal ‖R (tr (t • e) (hf.toLp f) - hf.toLp f)‖ := by
    rw [hR, ENNReal.ofReal_toReal]
    · exact (eLpNorm_congr_ae (ae_restrict_of_ae (eLpNorm_tr_sub f hf (t • e)))).symm
    · exact ((Lp.memLp _).restrict A).2.ne
  have hBt : eLpNorm g 2 (volume.restrict B) ≠ ⊤ := (hg.restrict B).2.ne
  have h2 : ∀ s ∈ Set.uIoc 0 t, ‖R (tr (s • e) (hg.toLp g))‖ ≤
      (eLpNorm g 2 (volume.restrict B)).toReal := by
    intro s hs
    rw [Set.uIoc_of_le ht] at hs
    rw [hR]
    refine ENNReal.toReal_mono hBt ?_
    have h3 : eLpNorm (tr (s • e) (hg.toLp g)) 2 (volume.restrict A) =
        eLpNorm (fun x => g (x + s • e)) 2 (volume.restrict A) := by
      refine eLpNorm_congr_ae (ae_restrict_of_ae ?_)
      have h4 := (measurePreserving_add_right (volume : Measure V) (s • e)).quasiMeasurePreserving.ae
        hg.coeFn_toLp
      filter_upwards [tr_ae (s • e) (hg.toLp g), h4] with x h5 h6
      rw [h5, h6]
    rw [h3]
    have hsub : A ⊆ (fun x => x + s • e) ⁻¹' B := fun x hx => hAB s ⟨hs.1.le, hs.2⟩ x hx
    refine (eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)).trans ?_
    have hmp := (measurePreserving_add_right (volume : Measure V) (s • e)).restrict_preimage hB
    exact (eLpNorm_comp_measurePreserving (hg.1.restrict (s := B)) hmp).le
  rw [h0, tr_sub_eq_integral hf hg hw t,
    ← ContinuousLinearMap.intervalIntegral_comp_comm _
      ((continuous_tr e _).intervalIntegrable _ _)]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const h2
  rw [sub_zero, abs_of_nonneg ht] at h1
  refine (ENNReal.ofReal_le_ofReal h1).trans ?_
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, mul_comm, ENNReal.ofReal_toReal hBt]

end Local

section Converse
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasureSpace V] [BorelSpace V] [(volume : Measure V).IsAddHaarMeasure]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- If the increments are `≤ C t` along a sequence `t → 0+`, there is a weak derivative in `L²`. -/
lemma exists_weakDeriv {f : V → F} {e : V} (hf : MemLp f 2 (volume : Measure V)) {C : ℝ≥0}
    (hC : ∃ᶠ t in 𝓝[>] (0 : ℝ), dq f e t ≤ C * ENNReal.ofReal t) :
    ∃ g : V → F, MemLp g 2 (volume : Measure V) ∧ IsWeakDeriv f g e ∧
      eLpNorm g 2 volume ≤ C := by
  obtain ⟨ts, hts, hb⟩ := exists_seq_forall_of_frequently hC
  let h : ℕ → Lp F 2 (volume : Measure V) :=
    fun k => (ts k)⁻¹ • (tr (ts k • e) (hf.toLp f) - hf.toLp f)
  have hpos : ∀ᶠ k in atTop, 0 < ts k := (tendsto_nhdsWithin_iff.1 hts).2
  have hnorm : ∀ᶠ k in atTop, ‖h k‖ ≤ C := by
    filter_upwards [hpos] with k hk
    have h1 : ENNReal.ofReal ‖tr (ts k • e) (hf.toLp f) - hf.toLp f‖ ≤ C * ENNReal.ofReal (ts k) := by
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
        eLpNorm_congr_ae (eLpNorm_tr_sub f hf (ts k • e))]
      exact hb k
    have h2 : ‖tr (ts k • e) (hf.toLp f) - hf.toLp f‖ ≤ C * ts k := by
      have : (C : ℝ≥0∞) * ENNReal.ofReal (ts k) = ENNReal.ofReal (C * ts k) := by
        rw [ENNReal.ofReal_mul (NNReal.coe_nonneg C), ENNReal.ofReal_coe_nnreal]
      rw [this] at h1
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
    simp only [h, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hk]
    rw [inv_mul_le_iff₀ hk]
    linarith
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hlim : ∀ v : Lp F 2 (volume : Measure V), ∃ l : ℝ,
      Tendsto (fun k => inner ℝ (h k) v) U (𝓝 l) := by
    intro v
    have hbd : ∀ᶠ k in (U : Filter ℕ), inner ℝ (h k) v ∈ Set.Icc (-(C * ‖v‖)) (C * ‖v‖) := by
      filter_upwards [hU hnorm] with k hk
      have := abs_real_inner_le_norm (h k) v
      have h3 : ‖h k‖ * ‖v‖ ≤ C * ‖v‖ := mul_le_mul_of_nonneg_right hk (norm_nonneg _)
      exact abs_le.1 (this.trans h3)
    obtain ⟨l, _, hl⟩ := (isCompact_Icc (a := -(C * ‖v‖)) (b := C * ‖v‖)).ultrafilter_le_nhds
      (U.map fun k => inner ℝ (h k) v) (by
        rw [Ultrafilter.coe_map, le_principal_iff]; exact hbd)
    exact ⟨l, hl⟩
  choose Λ hΛ using hlim
  let L : Lp F 2 (volume : Measure V) →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun := Λ
      map_add' := fun a b => tendsto_nhds_unique (hΛ (a + b))
        (by simpa only [inner_add_right] using (hΛ a).add (hΛ b))
      map_smul' := fun c a => tendsto_nhds_unique (hΛ (c • a))
        (by simpa only [RingHom.id_apply, smul_eq_mul, real_inner_smul_right]
              using (hΛ a).const_mul c) }
    C (by
      intro v
      refine le_of_tendsto ((hΛ v).norm) ?_
      filter_upwards [hU hnorm] with k hk
      exact (norm_inner_le_norm (h k) v).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _)))
  let G := (InnerProductSpace.toDual ℝ (Lp F 2 (volume : Measure V))).symm L
  have hG : ∀ v, inner ℝ G v = Λ v := fun v => by
    change inner ℝ ((InnerProductSpace.toDual ℝ _).symm L) v = _
    rw [InnerProductSpace.toDual_symm_apply]; rfl
  have hGn : ‖G‖ ≤ C := by
    change ‖(InnerProductSpace.toDual ℝ _).symm L‖ ≤ C
    rw [LinearIsometryEquiv.norm_map]
    exact LinearMap.mkContinuous_norm_le _ C.2 _
  refine ⟨G, Lp.memLp G, ?_, ?_⟩
  · intro φ hφ hs
    have hm := memLp_test hφ.continuous hs
    refine ext_inner_left ℝ fun c => ?_
    -- the test vector
    have hmc : MemLp (fun x => φ x • c) 2 (volume : Measure V) :=
      (hφ.continuous.smul continuous_const).memLp_of_hasCompactSupport hs.smul_right
    let v : Lp F 2 (volume : Measure V) := hmc.toLp _
    have hin : ∀ w : Lp F 2 (volume : Measure V), inner ℝ w v = inner ℝ c (pair φ hm w) := by
      intro w
      rw [L2.inner_def, pair_apply, ← integral_inner (integrable_smul22 (Lp.memLp w) hm)]
      refine integral_congr_ae ?_
      filter_upwards [hmc.coeFn_toLp] with x hx
      simp only [v]
      rw [hx, inner_smul_right, inner_smul_right, real_inner_comm]
    have h1 : Tendsto (fun k => inner ℝ c (pair φ hm (h k))) U (𝓝 (inner ℝ c (pair φ hm G))) := by
      have := hΛ v
      rw [← hG v, hin G] at this
      simpa only [hin] using this
    have h2 : Tendsto (fun k => inner ℝ c (pair φ hm (h k))) atTop
        (𝓝 (inner ℝ c (-∫ x, fderiv ℝ φ x e • f x))) := by
      have hd := hasDerivAt_pair0 (e := e) hf hφ hs 0
      rw [hasDerivAt_iff_tendsto_slope_zero] at hd
      simp only [zero_smul, sub_zero, zero_add] at hd
      have hd2 := (hd.mono_left (nhdsWithin_mono (0 : ℝ)
        (fun x (hx : x ∈ Set.Ioi 0) => ne_of_gt hx))).comp hts
      refine (tendsto_const_nhds.inner hd2).congr fun k => ?_
      simp only [h, Function.comp, map_smul, map_sub, pair_tr]
      rw [pair_apply]
      congr 2
      rw [sub_right_inj]
      refine integral_congr_ae ?_
      filter_upwards [hf.coeFn_toLp] with x hx
      rw [hx]
    have h3 := tendsto_nhds_unique (h2.mono_left hU) h1
    rw [← pair_apply φ hm, inner_neg_right, ← h3, inner_neg_right, neg_neg]
  · have : eLpNorm G 2 volume = ENNReal.ofReal ‖G‖ := by
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    rw [this, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hGn

end Converse
end LiebOpen
end

/-! Small tools, copied from the Lieb project. -/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal


noncomputable section

namespace LiebOpen

lemma eLpNorm_two_sq {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] (f : α → E)
    (μ : Measure α) : eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat, one_div]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

lemma ofReal_sq_eq (r : ℝ) : ENNReal.ofReal (r ^ 2) = ‖r‖ₑ ^ 2 := by
  rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg r), Real.enorm_eq_ofReal_abs]

lemma lintegral_sq_ne_top {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α}
    {f : α → E} (hf : MemLp f 2 μ) : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ ≠ ⊤ := by
  rw [← eLpNorm_two_sq]
  exact ENNReal.pow_ne_top hf.2.ne

lemma eLpNorm_eq_rpow {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] (f : α → E)
    (μ : Measure α) : eLpNorm f 2 μ = (∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  rw [← eLpNorm_two_sq, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- `L²` norms tend to zero by dominated convergence. -/
lemma tendsto_weighted {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α}
    {f : α → E} (hf : MemLp f 2 μ) {w : ℕ → α → ℝ} {C : ℝ}
    (hw : ∀ i, AEStronglyMeasurable (w i) μ) (hC : ∀ i x, |w i x| ≤ C)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun i => w i x * ‖f x‖) atTop (𝓝 0)) :
    Tendsto (fun i => eLpNorm (fun x => w i x * ‖f x‖) 2 μ) atTop (𝓝 0) := by
  have h1 : Tendsto (fun i => ∫⁻ x, ‖w i x * ‖f x‖‖ₑ ^ 2 ∂μ) atTop (𝓝 (∫⁻ _, 0 ∂μ)) := by
    refine tendsto_lintegral_of_dominated_convergence' (fun x => ENNReal.ofReal (C ^ 2) * ‖f x‖ₑ ^ 2)
      (fun i => ((hw i).mul hf.1.norm).enorm.pow_const 2) (fun i => Eventually.of_forall fun x => ?_) ?_ ?_
    · change ‖w i x * ‖f x‖‖ₑ ^ 2 ≤ ENNReal.ofReal (C ^ 2) * ‖f x‖ₑ ^ 2
      rw [enorm_mul, enorm_norm, mul_pow]
      gcongr
      rw [← ofReal_sq_eq]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hC i x) 2
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (lintegral_sq_ne_top hf)
    · filter_upwards [hlim] with x hx
      have h2 : Tendsto (fun i => ‖w i x * ‖f x‖‖ₑ ^ 2) atTop (𝓝 (‖(0 : ℝ)‖ₑ ^ 2)) :=
        ((ENNReal.continuous_pow 2).tendsto _).comp ((continuous_enorm.tendsto (0 : ℝ)).comp hx)
      simpa using h2
  rw [lintegral_zero] at h1
  simp only [eLpNorm_eq_rpow]
  have h2 := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto (0 : ℝ≥0∞)
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h2
  exact h2.comp h1

section helpers
variable {ι : Type*} {l : Filter ι}

lemma tz_add {m m' : ι → ℝ≥0∞} (h : Tendsto m l (𝓝 0)) (h' : Tendsto m' l (𝓝 0)) :
    Tendsto (fun x => m x + m' x) l (𝓝 0) := by
  have := h.add h'
  rwa [add_zero] at this

lemma tz_const_mul {m : ι → ℝ≥0∞} (h : Tendsto m l (𝓝 0)) {a : ℝ≥0∞} (ha : a ≠ ⊤) :
    Tendsto (fun x => a * m x) l (𝓝 0) := by
  have := ENNReal.Tendsto.const_mul h (Or.inr ha)
  rwa [mul_zero] at this

lemma tz_ofReal {f : ι → ℝ} (h : Tendsto f l (𝓝 0)) : Tendsto (fun x => ENNReal.ofReal (f x)) l (𝓝 0) := by
  have := (ENNReal.continuous_ofReal.tendsto 0).comp h
  rwa [ENNReal.ofReal_zero] at this

lemma tz_of_le {m m' : ι → ℝ≥0∞} (h : Tendsto m' l (𝓝 0)) (hle : ∀ x, m x ≤ m' x) :
    Tendsto m l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) hle

end helpers

section weak
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasureSpace V] [BorelSpace V] [(volume : Measure V).IsAddHaarMeasure]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

lemma memLp_fderiv {φ : V → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hs : HasCompactSupport φ)
    (e : V) : MemLp (fun x => fderiv ℝ φ x e) 2 (volume : Measure V) :=
  memLp_test ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const) (hs.fderiv_apply (𝕜 := ℝ) e)

lemma IsWeakDeriv.smul {f g : V → F} {e : V} (c : ℝ) (hw : IsWeakDeriv f g e) :
    IsWeakDeriv f (fun x => c • g x) (c • e) := by
  intro φ hφ hs
  simp only [map_smul, smul_eq_mul, mul_smul, integral_smul, hw φ hφ hs, smul_neg]
  congr 1
  rw [← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [smul_comm c (φ x)]

lemma IsWeakDeriv.congr {f f' g g' : V → F} {e : V} (h : IsWeakDeriv f g e) (hf : f =ᵐ[volume] f')
    (hg : g =ᵐ[volume] g') : IsWeakDeriv f' g' e := by
  intro φ hφ hs
  have h1 : ∫ x, fderiv ℝ φ x e • f' x = ∫ x, fderiv ℝ φ x e • f x := by
    refine integral_congr_ae ?_
    filter_upwards [hf] with x hx
    rw [hx]
  have h2 : ∫ x, φ x • g' x = ∫ x, φ x • g x := by
    refine integral_congr_ae ?_
    filter_upwards [hg] with x hx
    rw [hx]
  rw [h1, h2]
  exact h φ hφ hs

lemma IsWeakDeriv.add' {f f' g g' : V → F} {e : V} (hf : MemLp f 2 (volume : Measure V))
    (hf' : MemLp f' 2 (volume : Measure V)) (hg : MemLp g 2 (volume : Measure V))
    (hg' : MemLp g' 2 (volume : Measure V)) (h : IsWeakDeriv f g e) (h' : IsWeakDeriv f' g' e) :
    IsWeakDeriv (fun x => f x + f' x) (fun x => g x + g' x) e := by
  intro φ hφ hs
  have hm := memLp_test hφ.continuous hs
  have hd := memLp_fderiv hφ hs e
  simp only [smul_add]
  rw [integral_add (integrable_smul22 hf hd) (integrable_smul22 hf' hd),
    integral_add (integrable_smul22 hg hm) (integrable_smul22 hg' hm), h φ hφ hs, h' φ hφ hs, neg_add]

lemma IsWeakDeriv.neg' {f g : V → F} {e : V} (h : IsWeakDeriv f g e) :
    IsWeakDeriv (fun x => -f x) (fun x => -g x) e := by
  intro φ hφ hs
  simp only [smul_neg, integral_neg, h φ hφ hs]

lemma IsWeakDeriv.sub' {f f' g g' : V → F} {e : V} (hf : MemLp f 2 (volume : Measure V))
    (hf' : MemLp f' 2 (volume : Measure V)) (hg : MemLp g 2 (volume : Measure V))
    (hg' : MemLp g' 2 (volume : Measure V)) (h : IsWeakDeriv f g e) (h' : IsWeakDeriv f' g' e) :
    IsWeakDeriv (fun x => f x - f' x) (fun x => g x - g' x) e := by
  simp only [sub_eq_add_neg]
  exact IsWeakDeriv.add' hf hf'.neg hg hg'.neg h h'.neg'

lemma IsWeakDeriv.const_mul' {f g : V → ℝ} {e : V} (c : ℝ) (h : IsWeakDeriv f g e) :
    IsWeakDeriv (fun x => c * f x) (fun x => c * g x) e := by
  intro φ hφ hs
  have e1 : ∀ x, fderiv ℝ φ x e • (c * f x) = c • (fderiv ℝ φ x e • f x) := fun x => by
    simp only [smul_eq_mul]; ring
  have e2 : ∀ x, φ x • (c * g x) = c • (φ x • g x) := fun x => by simp only [smul_eq_mul]; ring
  simp only [e1, e2, integral_smul, h φ hφ hs, smul_neg]

/-- The weak derivative of a nonnegative function is nonnegative on its zero set. -/
lemma weakDeriv_nonneg_on_zero {u g : V → ℝ} {e : V} (hu : MemLp u 2 (volume : Measure V))
    (hu0 : ∀ x, 0 ≤ u x) (hg : MemLp g 2 (volume : Measure V)) (hw : IsWeakDeriv u g e) :
    ∀ᵐ x, u x = 0 → 0 ≤ g x := by
  have h1 := tendsto_quot hu hg hw
  let ts : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hts : Tendsto ts atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
    exact Eventually.of_forall fun n => by simp only [ts, Set.mem_Ioi]; positivity
  have h2 := h1.comp hts
  have hm : ∀ n, AEStronglyMeasurable (fun x => (ts n)⁻¹ • (u (x + ts n • e) - u x)) (volume : Measure V) := by
    intro n
    have h3 : AEStronglyMeasurable (fun x => u (x + ts n • e)) (volume : Measure V) :=
      hu.1.comp_measurePreserving (measurePreserving_add_right volume (ts n • e))
    exact (h3.sub hu.1).const_smul ((ts n)⁻¹ : ℝ)
  have h3 : TendstoInMeasure (volume : Measure V) (fun n x => (ts n)⁻¹ • (u (x + ts n • e) - u x)) atTop g :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) hm hg.1 h2
  obtain ⟨ns, _, hns⟩ := h3.exists_seq_tendsto_ae
  filter_upwards [hns] with x hx hx0
  refine ge_of_tendsto hx (Eventually.of_forall fun n => ?_)
  rw [hx0, sub_zero, smul_eq_mul]
  have : 0 ≤ (ts (ns n))⁻¹ := by simp only [ts]; positivity
  exact mul_nonneg this (hu0 _)

/-- The weak derivative of a nonnegative function vanishes on its zero set. -/
lemma weakDeriv_zero {u g : V → ℝ} {e : V} (hu : MemLp u 2 (volume : Measure V))
    (hu0 : ∀ x, 0 ≤ u x) (hg : MemLp g 2 (volume : Measure V)) (hw : IsWeakDeriv u g e) :
    ∀ᵐ x, u x = 0 → g x = 0 := by
  have h1 := weakDeriv_nonneg_on_zero hu hu0 hg hw
  have h2 := weakDeriv_nonneg_on_zero hu hu0 (hg.const_smul (-1 : ℝ)) (hw.smul (-1))
  filter_upwards [h1, h2] with x hx1 hx2 hx0
  have a := hx1 hx0
  have b := hx2 hx0
  simp only [Pi.smul_apply, smul_eq_mul] at b
  linarith

end weak

end LiebOpen
end

/-! A chain rule for weak derivatives, proved with difference quotients, and the positive part. -/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal


noncomputable section

namespace LiebOpen

/-- The steps `1/(n+1)`. -/
def tseq (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

lemma tseq_pos (n : ℕ) : 0 < tseq n := by unfold tseq; positivity

lemma tendsto_tseq : Tendsto tseq atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Eventually.of_forall fun n => tseq_pos n⟩

/-- If `s → 0⁺` and `s⁻¹ • (y - a) → v`, then `y → a`. -/
lemma tendsto_of_quot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : ℕ → ℝ} {y : ℕ → E}
    {a v : E} (hs : Tendsto s atTop (𝓝[>] 0))
    (hq : Tendsto (fun j => (s j)⁻¹ • (y j - a)) atTop (𝓝 v)) : Tendsto y atTop (𝓝 a) := by
  have hs0 : Tendsto s atTop (𝓝 0) := (tendsto_nhdsWithin_iff.1 hs).1
  have hpos : ∀ᶠ j in atTop, 0 < s j := (tendsto_nhdsWithin_iff.1 hs).2
  have h1 : Tendsto (fun j => s j • ((s j)⁻¹ • (y j - a))) atTop (𝓝 ((0 : ℝ) • v)) := hs0.smul hq
  rw [zero_smul] at h1
  have h2 : Tendsto (fun j => y j - a) atTop (𝓝 0) := by
    refine h1.congr' ?_
    filter_upwards [hpos] with j hj
    rw [smul_smul, mul_inv_cancel₀ hj.ne', one_smul]
  have := h2.add_const a
  simpa using this

section chain
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasureSpace V] [BorelSpace V] [(volume : Measure V).IsAddHaarMeasure]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Along a subsequence, difference quotients converge a.e. to the weak derivative. -/
lemma ae_quot {f g : V → E} {e : V} (hf : MemLp f 2 (volume : Measure V))
    (hg : MemLp g 2 (volume : Measure V)) (hw : IsWeakDeriv f g e) {ns : ℕ → ℕ}
    (hns : Tendsto ns atTop atTop) :
    ∃ ms : ℕ → ℕ, StrictMono ms ∧ ∀ᵐ x, Tendsto (fun j => (tseq (ns (ms j)))⁻¹ •
      (f (x + tseq (ns (ms j)) • e) - f x)) atTop (𝓝 (g x)) := by
  have h1 := (tendsto_quot hf hg hw).comp (tendsto_tseq.comp hns)
  have hm : ∀ n, AEStronglyMeasurable (fun x => (tseq (ns n))⁻¹ • (f (x + tseq (ns n) • e) - f x))
      (volume : Measure V) := fun n =>
    ((hf.1.comp_measurePreserving (measurePreserving_add_right volume _)).sub hf.1).const_smul _
  have h3 : TendstoInMeasure (volume : Measure V)
      (fun n x => (tseq (ns n))⁻¹ • (f (x + tseq (ns n) • e) - f x)) atTop g :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) hm hg.1 h1
  exact h3.exists_seq_tendsto_ae

/-- **Chain rule.** `Φ` is Lipschitz on a set `S` containing the values of `P`, and at almost every
point the difference quotients of `Φ ∘ P` converge to `D` whenever those of `P` converge to `g`. -/
theorem chain {P g : V → E} {e : V} (hP : MemLp P 2 (volume : Measure V))
    (hg : MemLp g 2 (volume : Measure V)) (hw : IsWeakDeriv P g e) {Φ : E → ℝ} (hΦ : Continuous Φ)
    {S : Set E} (hS : ∀ x, P x ∈ S) {L : ℝ≥0}
    (hL : ∀ a ∈ S, ∀ b ∈ S, |Φ a - Φ b| ≤ L * ‖a - b‖) (h0 : ∀ a ∈ S, |Φ a| ≤ L * ‖a‖)
    {D : V → ℝ}
    (hdir : ∀ᵐ x, ∀ (s : ℕ → ℝ) (y : ℕ → E), Tendsto s atTop (𝓝[>] 0) → (∀ j, y j ∈ S) →
      Tendsto (fun j => (s j)⁻¹ • (y j - P x)) atTop (𝓝 (g x)) →
      Tendsto (fun j => (s j)⁻¹ * (Φ (y j) - Φ (P x))) atTop (𝓝 (D x))) :
    MemLp (fun x => Φ (P x)) 2 (volume : Measure V) ∧ MemLp D 2 (volume : Measure V) ∧
      IsWeakDeriv (fun x => Φ (P x)) D e := by
  have hm : MemLp (fun x => Φ (P x)) 2 (volume : Measure V) := by
    refine MemLp.of_le (hP.norm.const_mul (L : ℝ)) (hΦ.comp_aestronglyMeasurable hP.1) ?_
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (a := (L : ℝ) * ‖P x‖) (by positivity)]
    exact h0 _ (hS x)
  have hdq : ∀ t, 0 ≤ t → dq (fun x => Φ (P x)) e t ≤
      ((L : ℝ≥0∞) * eLpNorm g 2 volume) * ENNReal.ofReal t := by
    intro t ht
    have h1 : dq (fun x => Φ (P x)) e t ≤ (L : ℝ≥0∞) * dq P e t := by
      unfold dq
      have e1 : (fun x => (L : ℝ) • (P (x + t • e) - P x)) = (L : ℝ) • fun x => P (x + t • e) - P x := by
        funext x; simp
      calc eLpNorm (fun x => Φ (P (x + t • e)) - Φ (P x)) 2 volume
          ≤ eLpNorm (fun x => (L : ℝ) • (P (x + t • e) - P x)) 2 volume := by
            refine eLpNorm_mono fun x => ?_
            rw [Real.norm_eq_abs, norm_smul, Real.norm_of_nonneg (NNReal.coe_nonneg L)]
            exact hL _ (hS _) _ (hS _)
        _ = (L : ℝ≥0∞) * eLpNorm (fun x => P (x + t • e) - P x) 2 volume := by
            rw [e1, eLpNorm_const_smul, Real.enorm_eq_ofReal (NNReal.coe_nonneg L), ENNReal.ofReal_coe_nnreal]
    calc dq (fun x => Φ (P x)) e t ≤ (L : ℝ≥0∞) * dq P e t := h1
      _ ≤ (L : ℝ≥0∞) * (ENNReal.ofReal t * eLpNorm g 2 volume) := by
          gcongr; exact dq_le hP hg hw ht
      _ = _ := by ring
  have hfin : eLpNorm g 2 volume ≠ ⊤ := hg.2.ne
  obtain ⟨w, hw2, hww, -⟩ := exists_weakDeriv (f := fun x => Φ (P x)) (e := e) hm
    (C := L * (eLpNorm g 2 volume).toNNReal) (by
      refine Eventually.frequently ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have := hdq t (le_of_lt ht)
      rwa [ENNReal.coe_mul, ENNReal.coe_toNNReal hfin])
  obtain ⟨m1, hm1, hae1⟩ := ae_quot hP hg hw (ns := id) tendsto_id
  obtain ⟨m2, hm2, hae2⟩ := ae_quot hm hw2 hww (ns := m1) hm1.tendsto_atTop
  have hwD : w =ᵐ[volume] D := by
    filter_upwards [hae1, hae2, hdir] with x h1 h2 h3
    have hs0 : Tendsto (fun j => tseq (m1 (m2 j))) atTop (𝓝[>] 0) :=
      tendsto_tseq.comp (hm1.tendsto_atTop.comp hm2.tendsto_atTop)
    have h1' : Tendsto (fun j => (tseq (m1 (m2 j)))⁻¹ • (P (x + tseq (m1 (m2 j)) • e) - P x)) atTop
        (𝓝 (g x)) := h1.comp hm2.tendsto_atTop
    have h4 := h3 (fun j => tseq (m1 (m2 j))) (fun j => P (x + tseq (m1 (m2 j)) • e)) hs0
      (fun j => hS _) h1'
    refine tendsto_nhds_unique h2 ?_
    simpa only [smul_eq_mul] using h4
  exact ⟨hm, hw2.ae_eq hwD, hww.congr (ae_eq_refl _) hwD⟩

end chain

section pos
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasureSpace V] [BorelSpace V] [(volume : Measure V).IsAddHaarMeasure]

/-- One-sided derivative of the positive part. -/
def dpos (u g : ℝ) : ℝ := if 0 < u then g else if u < 0 then 0 else max g 0

lemma dir_pos {u g : ℝ} (s : ℕ → ℝ) (y : ℕ → ℝ) (hs : Tendsto s atTop (𝓝[>] 0))
    (hq : Tendsto (fun j => (s j)⁻¹ • (y j - u)) atTop (𝓝 g)) :
    Tendsto (fun j => (s j)⁻¹ * (max (y j) 0 - max u 0)) atTop (𝓝 (dpos u g)) := by
  have hy := tendsto_of_quot hs hq
  have hpos : ∀ᶠ j in atTop, 0 < s j := (tendsto_nhdsWithin_iff.1 hs).2
  simp only [smul_eq_mul] at hq
  unfold dpos
  rcases lt_trichotomy u 0 with h | h | h
  · rw [if_neg (not_lt.2 h.le), if_pos h]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hy.eventually (gt_mem_nhds h)] with j hj
    rw [max_eq_right hj.le, max_eq_right h.le]; simp
  · subst h
    rw [if_neg (lt_irrefl _), if_neg (lt_irrefl _)]
    have h2 : Tendsto (fun j => max ((s j)⁻¹ * (y j - 0)) 0) atTop (𝓝 (max g 0)) :=
      hq.max tendsto_const_nhds
    refine h2.congr' ?_
    filter_upwards [hpos] with j hj
    simp only [sub_zero, max_self]
    rw [mul_max_of_nonneg _ _ (inv_nonneg.2 hj.le), mul_zero]
  · rw [if_pos h]
    refine hq.congr' ?_
    filter_upwards [hy.eventually (lt_mem_nhds h)] with j hj
    rw [max_eq_left hj.le, max_eq_left h.le]

lemma chain_pos0 {u g : V → ℝ} {e : V} (hu : MemLp u 2 (volume : Measure V))
    (hg : MemLp g 2 (volume : Measure V)) (hw : IsWeakDeriv u g e) :
    MemLp (fun x => max (u x) 0) 2 (volume : Measure V) ∧
      MemLp (fun x => dpos (u x) (g x)) 2 (volume : Measure V) ∧
      IsWeakDeriv (fun x => max (u x) 0) (fun x => dpos (u x) (g x)) e := by
  refine chain (Φ := fun r : ℝ => max r 0) (S := Set.univ) (L := 1)
    (D := fun x => dpos (u x) (g x)) hu hg hw (continuous_id.max continuous_const)
    (fun _ => trivial) (fun a _ b _ => ?_) (fun a _ => ?_)
    (Eventually.of_forall fun x s y hs _ hq => dir_pos s y hs hq)
  · simpa using abs_max_sub_max_le_abs a b 0
  · simpa using abs_max_sub_max_le_abs a 0 0

/-- **Stampacchia.** A weak derivative vanishes a.e. on the zero set. -/
lemma weakDeriv_zero' {u g : V → ℝ} {e : V} (hu : MemLp u 2 (volume : Measure V))
    (hg : MemLp g 2 (volume : Measure V)) (hw : IsWeakDeriv u g e) : ∀ᵐ x, u x = 0 → g x = 0 := by
  have key : ∀ {u g : V → ℝ}, MemLp u 2 (volume : Measure V) → MemLp g 2 (volume : Measure V) →
      IsWeakDeriv u g e → ∀ᵐ x, u x = 0 → g x ≤ 0 := by
    intro u g hu hg hw
    obtain ⟨h1, h2, h3⟩ := chain_pos0 hu hg hw
    have h4 := weakDeriv_zero h1 (fun x => le_max_right _ _) h2 h3
    filter_upwards [h4] with x hx hx0
    have h5 := hx (by rw [hx0, max_self])
    simp only [dpos, hx0, lt_irrefl, if_false] at h5
    have := le_max_left (g x) 0
    linarith
  filter_upwards [key hu hg hw, key hu.neg hg.neg hw.neg'] with x h1 h2 hx
  have a := h1 hx
  have b : -g x ≤ 0 := h2 (by simp [hx])
  linarith

/-- The positive part: its weak derivative is `g` on `{u > 0}` and `0` elsewhere. -/
lemma chain_pos {u g : V → ℝ} {e : V} (hu : MemLp u 2 (volume : Measure V)) (hum : Measurable u)
    (hg : MemLp g 2 (volume : Measure V)) (hw : IsWeakDeriv u g e) :
    MemLp (fun x => max (u x) 0) 2 (volume : Measure V) ∧
      MemLp ({x | 0 < u x}.indicator g) 2 (volume : Measure V) ∧
      IsWeakDeriv (fun x => max (u x) 0) ({x | 0 < u x}.indicator g) e := by
  obtain ⟨h1, h2, h3⟩ := chain_pos0 hu hg hw
  have hs : MeasurableSet {x | 0 < u x} := measurableSet_lt measurable_const hum
  refine ⟨h1, hg.indicator hs, h3.congr (ae_eq_refl _) ?_⟩
  filter_upwards [weakDeriv_zero' hu hg hw] with x hx
  simp only [dpos, Set.indicator, Set.mem_ofPred_eq]
  split_ifs with ha hb
  · rfl
  · rfl
  · have hx0 : u x = 0 := le_antisymm (not_lt.1 ha) (not_lt.1 hb)
    rw [hx hx0, max_self]

end pos

end LiebOpen
end

/-! The map `(p, q) ↦ √(p² - q²)` on the cone `0 ≤ q ≤ κ p`, and its chain rule. -/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal


noncomputable section

namespace LiebOpen

/-- The cone `0 ≤ q ≤ κ p`. -/
def cone (κ : ℝ) : Set (ℝ × ℝ) := {a | 0 ≤ a.1 ∧ 0 ≤ a.2 ∧ a.2 ≤ κ * a.1}

/-- `√(p² - q²)`. -/
def rt (a : ℝ × ℝ) : ℝ := Real.sqrt (a.1 ^ 2 - a.2 ^ 2)

/-- The two partial derivatives of `rt`, divided by the obvious signs. -/
def A1 (a : ℝ × ℝ) : ℝ := if 0 < a.1 then a.1 / rt a else 0
def A2 (a : ℝ × ℝ) : ℝ := if 0 < a.1 then a.2 / rt a else 0

/-- The derivative of `rt ∘ P`, in terms of the derivative `v` of `P`. -/
def drt (a v : ℝ × ℝ) : ℝ := A1 a * v.1 - A2 a * v.2

lemma continuous_rt : Continuous rt :=
  Real.continuous_sqrt.comp ((continuous_fst.pow 2).sub (continuous_snd.pow 2))

lemma measurable_A1 : Measurable A1 :=
  Measurable.ite (measurableSet_lt measurable_const measurable_fst)
    (measurable_fst.div continuous_rt.measurable) measurable_const

lemma measurable_A2 : Measurable A2 :=
  Measurable.ite (measurableSet_lt measurable_const measurable_fst)
    (measurable_snd.div continuous_rt.measurable) measurable_const

lemma rt_nonneg (a : ℝ × ℝ) : 0 ≤ rt a := Real.sqrt_nonneg _

section cone
variable {κ ε : ℝ}

lemma kappa_le_one (hκ : 0 ≤ κ) (hκε : κ ^ 2 + ε ^ 2 = 1) : κ ≤ 1 := by
  nlinarith [sq_nonneg ε]

lemma eps_le_one (hε : 0 < ε) (hκε : κ ^ 2 + ε ^ 2 = 1) : ε ≤ 1 := by
  nlinarith [sq_nonneg κ]

lemma snd_le_fst {a : ℝ × ℝ} (ha : a ∈ cone κ) (hκ1 : κ ≤ 1) : a.2 ≤ a.1 := by
  obtain ⟨h1, h2, h3⟩ := ha
  nlinarith

lemma sq_rt {a : ℝ × ℝ} (ha : a ∈ cone κ) (hκ1 : κ ≤ 1) : rt a ^ 2 = a.1 ^ 2 - a.2 ^ 2 := by
  have h := snd_le_fst ha hκ1
  have : a.2 ^ 2 ≤ a.1 ^ 2 := pow_le_pow_left₀ ha.2.1 h 2
  exact Real.sq_sqrt (by linarith)

lemma rt_ge {a : ℝ × ℝ} (ha : a ∈ cone κ) (hκ : 0 ≤ κ) (hε : 0 < ε) (hκε : κ ^ 2 + ε ^ 2 = 1) :
    ε * a.1 ≤ rt a := by
  obtain ⟨h1, h2, h3⟩ := ha
  have h4 : a.2 ^ 2 ≤ (κ * a.1) ^ 2 := pow_le_pow_left₀ h2 h3 2
  calc ε * a.1 = Real.sqrt ((ε * a.1) ^ 2) := (Real.sqrt_sq (by positivity)).symm
    _ ≤ rt a := by
        refine Real.sqrt_le_sqrt ?_
        have : κ ^ 2 = 1 - ε ^ 2 := by linarith
        nlinarith

lemma rt_le {a : ℝ × ℝ} (ha : a ∈ cone κ) : rt a ≤ a.1 := by
  calc rt a ≤ Real.sqrt (a.1 ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg a.2])
    _ = a.1 := Real.sqrt_sq ha.1

lemma rt_pos {a : ℝ × ℝ} (ha : a ∈ cone κ) (hκ : 0 ≤ κ) (hε : 0 < ε) (hκε : κ ^ 2 + ε ^ 2 = 1)
    (h : 0 < a.1) : 0 < rt a :=
  lt_of_lt_of_le (mul_pos hε h) (rt_ge ha hκ hε hκε)

lemma rt_zero {a : ℝ × ℝ} (ha : a ∈ cone κ) (h : a.1 = 0) : a = 0 := by
  obtain ⟨h1, h2, h3⟩ := ha
  have : a.2 = 0 := le_antisymm (by rw [h, mul_zero] at h3; exact h3) h2
  exact Prod.ext h this

lemma abs_fst_sub_le (a b : ℝ × ℝ) : |a.1 - b.1| ≤ ‖a - b‖ := by
  have := norm_fst_le (a - b)
  simpa [Real.norm_eq_abs] using this

lemma abs_snd_sub_le (a b : ℝ × ℝ) : |a.2 - b.2| ≤ ‖a - b‖ := by
  have := norm_snd_le (a - b)
  simpa [Real.norm_eq_abs] using this

/-- `rt` is Lipschitz on the cone. -/
lemma rt_lip {a b : ℝ × ℝ} (ha : a ∈ cone κ) (hb : b ∈ cone κ) (hκ : 0 ≤ κ) (hε : 0 < ε)
    (hκε : κ ^ 2 + ε ^ 2 = 1) : |rt a - rt b| ≤ (2 / ε) * ‖a - b‖ := by
  have hκ1 := kappa_le_one hκ hκε
  set δ := ‖a - b‖ with hδ
  have hδ0 : 0 ≤ δ := norm_nonneg _
  have h1 := abs_fst_sub_le a b
  have h2 := abs_snd_sub_le a b
  rw [← hδ] at h1 h2
  by_cases hs : a.1 + b.1 = 0
  · have ha1 : a.1 = 0 := by linarith [ha.1, hb.1]
    have hb1 : b.1 = 0 := by linarith [ha.1, hb.1]
    rw [rt_zero ha ha1, rt_zero hb hb1]
    simp [rt]
    positivity
  · have hs0 : 0 < a.1 + b.1 := lt_of_le_of_ne (by linarith [ha.1, hb.1]) (Ne.symm hs)
    have hA := rt_ge ha hκ hε hκε
    have hB := rt_ge hb hκ hε hκε
    have key : (rt a - rt b) * (rt a + rt b) =
        (a.1 - b.1) * (a.1 + b.1) - (a.2 - b.2) * (a.2 + b.2) := by
      have : (rt a - rt b) * (rt a + rt b) = rt a ^ 2 - rt b ^ 2 := by ring
      rw [this, sq_rt ha hκ1, sq_rt hb hκ1]; ring
    have h2s : a.2 + b.2 ≤ a.1 + b.1 := by linarith [snd_le_fst ha hκ1, snd_le_fst hb hκ1]
    have h2n : 0 ≤ a.2 + b.2 := by linarith [ha.2.1, hb.2.1]
    have hsum : 0 ≤ rt a + rt b := by linarith [rt_nonneg a, rt_nonneg b]
    have hbound : |rt a - rt b| * (rt a + rt b) ≤ 2 * δ * (a.1 + b.1) := by
      have e1 : |rt a - rt b| * (rt a + rt b) =
          |(a.1 - b.1) * (a.1 + b.1) - (a.2 - b.2) * (a.2 + b.2)| := by
        rw [← key, abs_mul, abs_of_nonneg hsum]
      rw [e1]
      calc |(a.1 - b.1) * (a.1 + b.1) - (a.2 - b.2) * (a.2 + b.2)|
          ≤ |(a.1 - b.1) * (a.1 + b.1)| + |(a.2 - b.2) * (a.2 + b.2)| := abs_sub _ _
        _ = |a.1 - b.1| * (a.1 + b.1) + |a.2 - b.2| * (a.2 + b.2) := by
            rw [abs_mul, abs_mul, abs_of_nonneg hs0.le, abs_of_nonneg h2n]
        _ ≤ δ * (a.1 + b.1) + δ * (a.1 + b.1) := by
            gcongr
        _ = 2 * δ * (a.1 + b.1) := by ring
    have h3 : |rt a - rt b| * ε * (a.1 + b.1) ≤ 2 * δ * (a.1 + b.1) := by
      calc |rt a - rt b| * ε * (a.1 + b.1) = |rt a - rt b| * (ε * (a.1 + b.1)) := by ring
        _ ≤ |rt a - rt b| * (rt a + rt b) := by
            gcongr; linarith
        _ ≤ _ := hbound
    have h4 : |rt a - rt b| * ε ≤ 2 * δ := le_of_mul_le_mul_right h3 hs0
    rw [div_mul_eq_mul_div, le_div_iff₀ hε]
    linarith

lemma rt_bound {a : ℝ × ℝ} (ha : a ∈ cone κ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    |rt a| ≤ (2 / ε) * ‖a‖ := by
  rw [abs_of_nonneg (rt_nonneg a)]
  have h1 : a.1 ≤ ‖a‖ := by
    have := norm_fst_le a
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans this
  have h2 : 1 ≤ 2 / ε := by rw [le_div_iff₀ hε]; linarith
  calc rt a ≤ a.1 := rt_le ha
    _ ≤ ‖a‖ := h1
    _ ≤ (2 / ε) * ‖a‖ := le_mul_of_one_le_left (norm_nonneg _) h2

lemma A1_bound {a : ℝ × ℝ} (ha : a ∈ cone κ) (hκ : 0 ≤ κ) (hε : 0 < ε) (hκε : κ ^ 2 + ε ^ 2 = 1) :
    |A1 a| ≤ 1 / ε := by
  unfold A1
  split_ifs with h
  · have hr := rt_pos ha hκ hε hκε h
    rw [abs_of_nonneg (div_nonneg ha.1 hr.le), div_le_div_iff₀ hr hε]
    linarith [rt_ge ha hκ hε hκε]
  · simp only [abs_zero]; positivity

lemma A2_bound {a : ℝ × ℝ} (ha : a ∈ cone κ) (hκ : 0 ≤ κ) (hε : 0 < ε) (hκε : κ ^ 2 + ε ^ 2 = 1) :
    |A2 a| ≤ 1 / ε := by
  unfold A2
  split_ifs with h
  · have hr := rt_pos ha hκ hε hκε h
    rw [abs_of_nonneg (div_nonneg ha.2.1 hr.le), div_le_div_iff₀ hr hε]
    have := mul_le_mul_of_nonneg_right (snd_le_fst ha (kappa_le_one hκ hκε)) hε.le
    linarith [rt_ge ha hκ hε hκε]
  · simp only [abs_zero]; positivity

/-- `A1` and `A2` are continuous at points of the cone with `p > 0`. -/
lemma tendsto_A {a : ℕ → ℝ × ℝ} {a₀ : ℝ × ℝ} (ha₀ : a₀ ∈ cone κ) (hκ : 0 ≤ κ) (hε : 0 < ε)
    (hκε : κ ^ 2 + ε ^ 2 = 1) (h0 : 0 < a₀.1) (ha : Tendsto a atTop (𝓝 a₀)) :
    Tendsto (fun j => A1 (a j)) atTop (𝓝 (A1 a₀)) ∧ Tendsto (fun j => A2 (a j)) atTop (𝓝 (A2 a₀)) := by
  have hr := rt_pos ha₀ hκ hε hκε h0
  have h1 : Tendsto (fun j => (a j).1) atTop (𝓝 a₀.1) := (continuous_fst.tendsto a₀).comp ha
  have h2 : Tendsto (fun j => (a j).2) atTop (𝓝 a₀.2) := (continuous_snd.tendsto a₀).comp ha
  have h3 : Tendsto (fun j => rt (a j)) atTop (𝓝 (rt a₀)) := (continuous_rt.tendsto a₀).comp ha
  have hev : ∀ᶠ j in atTop, 0 < (a j).1 := h1.eventually (lt_mem_nhds h0)
  constructor
  · unfold A1
    rw [if_pos h0]
    refine (h1.div h3 hr.ne').congr' ?_
    filter_upwards [hev] with j hj
    rw [if_pos hj]; rfl
  · unfold A2
    rw [if_pos h0]
    refine (h2.div h3 hr.ne').congr' ?_
    filter_upwards [hev] with j hj
    rw [if_pos hj]; rfl

/-- Difference quotients of `rt` along the cone. -/
lemma dir_rt {a v : ℝ × ℝ} (ha : a ∈ cone κ) (hκ : 0 ≤ κ) (hε : 0 < ε) (hκε : κ ^ 2 + ε ^ 2 = 1)
    (hv : a.1 = 0 → v = 0) (s : ℕ → ℝ) (y : ℕ → ℝ × ℝ) (hs : Tendsto s atTop (𝓝[>] 0))
    (hy : ∀ j, y j ∈ cone κ) (hq : Tendsto (fun j => (s j)⁻¹ • (y j - a)) atTop (𝓝 v)) :
    Tendsto (fun j => (s j)⁻¹ * (rt (y j) - rt a)) atTop (𝓝 (drt a v)) := by
  have hκ1 := kappa_le_one hκ hκε
  have hpos : ∀ᶠ j in atTop, 0 < s j := (tendsto_nhdsWithin_iff.1 hs).2
  rcases lt_or_eq_of_le ha.1 with h0 | h0
  · have hya := tendsto_of_quot hs hq
    have hy1 : Tendsto (fun j => (y j).1) atTop (𝓝 a.1) := (continuous_fst.tendsto a).comp hya
    have hy2 : Tendsto (fun j => (y j).2) atTop (𝓝 a.2) := (continuous_snd.tendsto a).comp hya
    have hrt : Tendsto (fun j => rt (y j)) atTop (𝓝 (rt a)) := (continuous_rt.tendsto a).comp hya
    have hq1 : Tendsto (fun j => (s j)⁻¹ * ((y j).1 - a.1)) atTop (𝓝 v.1) := by
      have := (continuous_fst.tendsto v).comp hq
      simpa [Function.comp_def] using this
    have hq2 : Tendsto (fun j => (s j)⁻¹ * ((y j).2 - a.2)) atTop (𝓝 v.2) := by
      have := (continuous_snd.tendsto v).comp hq
      simpa [Function.comp_def] using this
    have hra := rt_pos ha hκ hε hκε h0
    have hlim := ((hq1.mul (hy1.add_const a.1)).sub (hq2.mul (hy2.add_const a.2))).div
      (hrt.add_const (rt a)) (by linarith : rt a + rt a ≠ 0)
    have hval : drt a v = (v.1 * (a.1 + a.1) - v.2 * (a.2 + a.2)) / (rt a + rt a) := by
      unfold drt A1 A2
      rw [if_pos h0, if_pos h0]
      field_simp
    rw [hval]
    refine hlim.congr' (Eventually.of_forall fun j => ?_)
    have hp : 0 < rt (y j) + rt a := by linarith [rt_nonneg (y j)]
    have key : (rt (y j) - rt a) * (rt (y j) + rt a) =
        ((y j).1 - a.1) * ((y j).1 + a.1) - ((y j).2 - a.2) * ((y j).2 + a.2) := by
      have : (rt (y j) - rt a) * (rt (y j) + rt a) = rt (y j) ^ 2 - rt a ^ 2 := by ring
      rw [this, sq_rt (hy j) hκ1, sq_rt ha hκ1]; ring
    simp only [Pi.div_apply]
    rw [div_eq_iff hp.ne', show (s j)⁻¹ * (rt (y j) - rt a) * (rt (y j) + rt a) =
      (s j)⁻¹ * ((rt (y j) - rt a) * (rt (y j) + rt a)) by ring, key]
    ring
  · have ha0 : a = 0 := rt_zero ha h0.symm
    have hv0 : v = 0 := hv h0.symm
    have hval : drt a v = 0 := by simp [drt, hv0]
    rw [hval]
    have hn : Tendsto (fun j => (2 / ε) * ‖(s j)⁻¹ • (y j - a)‖) atTop (𝓝 0) := by
      have := ((continuous_norm.tendsto v).comp hq).const_mul (2 / ε)
      simpa [hv0] using this
    refine squeeze_zero_norm' ?_ hn
    filter_upwards [hpos] with j hj
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hj), norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hj)]
    have := rt_lip (hy j) ha hκ hε hκε
    calc (s j)⁻¹ * |rt (y j) - rt a| ≤ (s j)⁻¹ * ((2 / ε) * ‖y j - a‖) :=
          mul_le_mul_of_nonneg_left this (inv_nonneg.2 hj.le)
      _ = 2 / ε * ((s j)⁻¹ * ‖y j - a‖) := by ring

end cone

section chainrt
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasureSpace V] [BorelSpace V] [(volume : Measure V).IsAddHaarMeasure]

lemma IsWeakDeriv.prod {F H gF gH : V → ℝ} {e : V} (hF : MemLp F 2 (volume : Measure V))
    (hH : MemLp H 2 (volume : Measure V)) (hgF : MemLp gF 2 (volume : Measure V))
    (hgH : MemLp gH 2 (volume : Measure V)) (hwF : IsWeakDeriv F gF e) (hwH : IsWeakDeriv H gH e) :
    IsWeakDeriv (fun x => (F x, H x)) (fun x => (gF x, gH x)) e := by
  intro φ hφ hs
  have hm := memLp_test hφ.continuous hs
  have hd := memLp_fderiv hφ hs e
  simp only [Prod.smul_mk]
  rw [integral_pair (integrable_smul22 hF hd) (integrable_smul22 hH hd),
    integral_pair (integrable_smul22 hgF hm) (integrable_smul22 hgH hm), hwF φ hφ hs, hwH φ hφ hs,
    Prod.neg_mk]

/-- Chain rule for `rt`. -/
lemma chain_rt {κ ε : ℝ} (hκ : 0 ≤ κ) (hε : 0 < ε) (hκε : κ ^ 2 + ε ^ 2 = 1)
    {F H gF gH : V → ℝ} {e : V} (hF : MemLp F 2 (volume : Measure V))
    (hH : MemLp H 2 (volume : Measure V)) (hgF : MemLp gF 2 (volume : Measure V))
    (hgH : MemLp gH 2 (volume : Measure V)) (hwF : IsWeakDeriv F gF e) (hwH : IsWeakDeriv H gH e)
    (hS : ∀ x, (F x, H x) ∈ cone κ) :
    MemLp (fun x => rt (F x, H x)) 2 (volume : Measure V) ∧
      MemLp (fun x => drt (F x, H x) (gF x, gH x)) 2 (volume : Measure V) ∧
      IsWeakDeriv (fun x => rt (F x, H x)) (fun x => drt (F x, H x) (gF x, gH x)) e := by
  have hP : MemLp (fun x => (F x, H x)) 2 (volume : Measure V) := MemLp.of_fst_snd ⟨hF, hH⟩
  have hg : MemLp (fun x => (gF x, gH x)) 2 (volume : Measure V) := MemLp.of_fst_snd ⟨hgF, hgH⟩
  have hL : ((2 / ε).toNNReal : ℝ) = 2 / ε := Real.coe_toNNReal _ (by positivity)
  have hε1 := eps_le_one hε hκε
  refine chain (Φ := rt) (S := cone κ) (L := (2 / ε).toNNReal)
    (D := fun x => drt (F x, H x) (gF x, gH x)) hP hg (IsWeakDeriv.prod hF hH hgF hgH hwF hwH)
    continuous_rt hS (fun a ha b hb => by rw [hL]; exact rt_lip ha hb hκ hε hκε)
    (fun a ha => by rw [hL]; exact rt_bound ha hε hε1) ?_
  filter_upwards [weakDeriv_zero' hF hgF hwF, weakDeriv_zero' hH hgH hwH] with x h1 h2 s y hs hy hq
  refine dir_rt (hS x) hκ hε hκε (fun h0 => ?_) s y hs hy hq
  have hx := rt_zero (hS x) h0
  simp only [Prod.mk_eq_zero] at hx
  rw [h1 hx.1, h2 hx.2]
  rfl

end chainrt

end LiebOpen
end

/-! Continuity in `H¹` of the positive part and of `rt`. -/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal


noncomputable section

namespace LiebOpen

lemma ind_bound (p q : Prop) [Decidable p] [Decidable q] (a b : ℝ) :
    |(if p then a else 0) - (if q then b else 0)| ≤
      |a - b| + |(if p then (1 : ℝ) else 0) - (if q then 1 else 0)| * |b| := by
  split_ifs <;> simp <;> linarith [abs_sub_abs_le_abs_sub a b, abs_nonneg (a - b), abs_nonneg b]

lemma ind_le_one (p q : Prop) [Decidable p] [Decidable q] :
    |(|(if p then (1 : ℝ) else 0) - (if q then 1 else 0)|)| ≤ 1 := by
  split_ifs <;> norm_num

lemma drt_bound {κ ε : ℝ} (hκ : 0 ≤ κ) (hε : 0 < ε) (hκε : κ ^ 2 + ε ^ 2 = 1) {a a₀ v v₀ : ℝ × ℝ}
    (ha : a ∈ cone κ) :
    |drt a v - drt a₀ v₀| ≤ ((1 / ε) * |v.1 - v₀.1| + (1 / ε) * |v.2 - v₀.2|) +
      (|A1 a - A1 a₀| * |v₀.1| + |A2 a - A2 a₀| * |v₀.2|) := by
  have e : drt a v - drt a₀ v₀ = A1 a * (v.1 - v₀.1) + (A1 a - A1 a₀) * v₀.1 -
      (A2 a * (v.2 - v₀.2) + (A2 a - A2 a₀) * v₀.2) := by unfold drt; ring
  rw [e]
  have h1 : |A1 a * (v.1 - v₀.1)| ≤ (1 / ε) * |v.1 - v₀.1| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (A1_bound ha hκ hε hκε) (abs_nonneg _)
  have h2 : |A2 a * (v.2 - v₀.2)| ≤ (1 / ε) * |v.2 - v₀.2| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (A2_bound ha hκ hε hκε) (abs_nonneg _)
  have h3 := abs_sub (A1 a * (v.1 - v₀.1) + (A1 a - A1 a₀) * v₀.1)
    (A2 a * (v.2 - v₀.2) + (A2 a - A2 a₀) * v₀.2)
  have h4 := abs_add_le (A1 a * (v.1 - v₀.1)) ((A1 a - A1 a₀) * v₀.1)
  have h5 := abs_add_le (A2 a * (v.2 - v₀.2)) ((A2 a - A2 a₀) * v₀.2)
  rw [abs_mul (A1 a - A1 a₀)] at h4
  rw [abs_mul (A2 a - A2 a₀)] at h5
  linarith

section conv
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasureSpace V] [BorelSpace V] [(volume : Measure V).IsAddHaarMeasure]

/-- A subsequence of an `L²`-convergent sequence converging a.e. -/
lemma ae_subseq {u : ℕ → V → ℝ} {u₀ : V → ℝ} (hu : ∀ k, MemLp (u k) 2 (volume : Measure V))
    (hu₀ : MemLp u₀ 2 (volume : Measure V))
    (hL : Tendsto (fun k => eLpNorm (fun x => u k x - u₀ x) 2 volume) atTop (𝓝 0))
    {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop) :
    ∃ ms : ℕ → ℕ, StrictMono ms ∧ ∀ᵐ x, Tendsto (fun j => u (ns (ms j)) x) atTop (𝓝 (u₀ x)) := by
  have h : TendstoInMeasure (volume : Measure V) (fun k => u (ns k)) atTop u₀ :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) (fun k => (hu (ns k)).1) hu₀.1
      (hL.comp hns)
  exact h.exists_seq_tendsto_ae

lemma eLpNorm_le_add {A B C : V → ℝ} (hB : AEStronglyMeasurable B (volume : Measure V))
    (hC : AEStronglyMeasurable C (volume : Measure V)) (h : ∀ x, ‖A x‖ ≤ B x + C x) :
    eLpNorm A 2 volume ≤ eLpNorm B 2 volume + eLpNorm C 2 volume :=
  (eLpNorm_mono_real h).trans (eLpNorm_add_le hB hC (by norm_num))

lemma eLpNorm_cmul_norm {c : ℝ} (hc : 0 ≤ c) (f : V → ℝ) :
    eLpNorm (fun x => c * ‖f x‖) 2 (volume : Measure V) = ENNReal.ofReal c * eLpNorm f 2 volume := by
  have : (fun x => c * ‖f x‖) = c • fun x => ‖f x‖ := by funext x; simp [smul_eq_mul]
  rw [this, eLpNorm_const_smul, Real.enorm_eq_ofReal hc, eLpNorm_norm]

/-- Positive parts converge in `H¹`. -/
lemma tendsto_pos {u g : ℕ → V → ℝ} {u₀ g₀ : V → ℝ} {e : V} (hum : ∀ k, Measurable (u k))
    (hu₀m : Measurable u₀) (hu : ∀ k, MemLp (u k) 2 (volume : Measure V))
    (hu₀ : MemLp u₀ 2 (volume : Measure V)) (hg : ∀ k, MemLp (g k) 2 (volume : Measure V))
    (hg₀ : MemLp g₀ 2 (volume : Measure V)) (hw₀ : IsWeakDeriv u₀ g₀ e)
    (hL : Tendsto (fun k => eLpNorm (fun x => u k x - u₀ x) 2 volume) atTop (𝓝 0))
    (hD : Tendsto (fun k => eLpNorm (fun x => g k x - g₀ x) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (fun x => {x | 0 < u k x}.indicator (g k) x -
      {x | 0 < u₀ x}.indicator g₀ x) 2 volume) atTop (𝓝 0) := by
  set w : ℕ → V → ℝ := fun k x =>
    |(if 0 < u k x then (1 : ℝ) else 0) - (if 0 < u₀ x then 1 else 0)| with hw
  have hwm : ∀ k, AEStronglyMeasurable (w k) (volume : Measure V) := fun k =>
    (continuous_abs.measurable.comp
      ((Measurable.ite (measurableSet_lt measurable_const (hum k)) measurable_const measurable_const).sub
        (Measurable.ite (measurableSet_lt measurable_const hu₀m) measurable_const
          measurable_const))).aestronglyMeasurable
  have hle : ∀ k, eLpNorm (fun x => {x | 0 < u k x}.indicator (g k) x -
      {x | 0 < u₀ x}.indicator g₀ x) 2 volume ≤
      eLpNorm (fun x => g k x - g₀ x) 2 volume + eLpNorm (fun x => w k x * ‖g₀ x‖) 2 volume := by
    intro k
    have h1 := eLpNorm_le_add (A := fun x => {x | 0 < u k x}.indicator (g k) x -
      {x | 0 < u₀ x}.indicator g₀ x) (B := fun x => ‖g k x - g₀ x‖) (C := fun x => w k x * ‖g₀ x‖)
      ((hg k).1.sub hg₀.1).norm ((hwm k).mul hg₀.1.norm) (fun x => by
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, Real.norm_eq_abs, hw]
        exact ind_bound _ _ _ _)
    rwa [eLpNorm_norm] at h1
  have h2 : Tendsto (fun k => eLpNorm (fun x => w k x * ‖g₀ x‖) 2 volume) atTop (𝓝 0) := by
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨ms, -, hae⟩ := ae_subseq hu hu₀ hL hns
    refine ⟨ms, tendsto_weighted hg₀ (w := fun j => w (ns (ms j))) (C := 1) (fun j => hwm _)
      (fun j x => ind_le_one _ _) ?_⟩
    filter_upwards [hae, weakDeriv_zero' hu₀ hg₀ hw₀] with x hx hz
    rcases lt_trichotomy (u₀ x) 0 with h | h | h
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hx.eventually (gt_mem_nhds h)] with j hj
      simp [hw, not_lt.2 hj.le, not_lt.2 h.le]
    · simp only [hz h, norm_zero, mul_zero]
      exact tendsto_const_nhds
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hx.eventually (lt_mem_nhds h)] with j hj
      simp [hw, hj, h]
  exact tz_of_le (tz_add hD h2) hle

/-- `rt` is continuous in `H¹` on the cone. -/
lemma tendsto_rt {κ ε : ℝ} (hκ : 0 ≤ κ) (hε : 0 < ε) (hκε : κ ^ 2 + ε ^ 2 = 1)
    {F H gF gH : ℕ → V → ℝ} {F₀ H₀ gF₀ gH₀ : V → ℝ} {e : V}
    (hFm : ∀ k, Measurable (F k)) (hHm : ∀ k, Measurable (H k)) (hF₀m : Measurable F₀)
    (hH₀m : Measurable H₀)
    (hF : ∀ k, MemLp (F k) 2 (volume : Measure V)) (hH : ∀ k, MemLp (H k) 2 (volume : Measure V))
    (hF₀ : MemLp F₀ 2 (volume : Measure V)) (hH₀ : MemLp H₀ 2 (volume : Measure V))
    (hgF : ∀ k, MemLp (gF k) 2 (volume : Measure V)) (hgH : ∀ k, MemLp (gH k) 2 (volume : Measure V))
    (hgF₀ : MemLp gF₀ 2 (volume : Measure V)) (hgH₀ : MemLp gH₀ 2 (volume : Measure V))
    (hwF₀ : IsWeakDeriv F₀ gF₀ e) (hwH₀ : IsWeakDeriv H₀ gH₀ e)
    (hS : ∀ k x, (F k x, H k x) ∈ cone κ) (hS₀ : ∀ x, (F₀ x, H₀ x) ∈ cone κ)
    (hLF : Tendsto (fun k => eLpNorm (fun x => F k x - F₀ x) 2 volume) atTop (𝓝 0))
    (hLH : Tendsto (fun k => eLpNorm (fun x => H k x - H₀ x) 2 volume) atTop (𝓝 0))
    (hDF : Tendsto (fun k => eLpNorm (fun x => gF k x - gF₀ x) 2 volume) atTop (𝓝 0))
    (hDH : Tendsto (fun k => eLpNorm (fun x => gH k x - gH₀ x) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (fun x => drt (F k x, H k x) (gF k x, gH k x) -
      drt (F₀ x, H₀ x) (gF₀ x, gH₀ x)) 2 volume) atTop (𝓝 0) := by
  set W1 : ℕ → V → ℝ := fun k x => |A1 (F k x, H k x) - A1 (F₀ x, H₀ x)| with hW1
  set W2 : ℕ → V → ℝ := fun k x => |A2 (F k x, H k x) - A2 (F₀ x, H₀ x)| with hW2
  have hW1m : ∀ k, AEStronglyMeasurable (W1 k) (volume : Measure V) := fun k =>
    (continuous_abs.measurable.comp ((measurable_A1.comp ((hFm k).prodMk (hHm k))).sub
      (measurable_A1.comp (hF₀m.prodMk hH₀m)))).aestronglyMeasurable
  have hW2m : ∀ k, AEStronglyMeasurable (W2 k) (volume : Measure V) := fun k =>
    (continuous_abs.measurable.comp ((measurable_A2.comp ((hFm k).prodMk (hHm k))).sub
      (measurable_A2.comp (hF₀m.prodMk hH₀m)))).aestronglyMeasurable
  have hc : 0 ≤ 1 / ε := by positivity
  have hle : ∀ k, eLpNorm (fun x => drt (F k x, H k x) (gF k x, gH k x) -
      drt (F₀ x, H₀ x) (gF₀ x, gH₀ x)) 2 volume ≤
      (ENNReal.ofReal (1 / ε) * eLpNorm (fun x => gF k x - gF₀ x) 2 volume +
        ENNReal.ofReal (1 / ε) * eLpNorm (fun x => gH k x - gH₀ x) 2 volume) +
      (eLpNorm (fun x => W1 k x * ‖gF₀ x‖) 2 volume + eLpNorm (fun x => W2 k x * ‖gH₀ x‖) 2 volume) := by
    intro k
    have hB1 : AEStronglyMeasurable (fun x => (1 / ε) * ‖gF k x - gF₀ x‖) (volume : Measure V) :=
      (((hgF k).1.sub hgF₀.1).norm).const_mul _
    have hB2 : AEStronglyMeasurable (fun x => (1 / ε) * ‖gH k x - gH₀ x‖) (volume : Measure V) :=
      (((hgH k).1.sub hgH₀.1).norm).const_mul _
    have hC1 : AEStronglyMeasurable (fun x => W1 k x * ‖gF₀ x‖) (volume : Measure V) :=
      (hW1m k).mul hgF₀.1.norm
    have hC2 : AEStronglyMeasurable (fun x => W2 k x * ‖gH₀ x‖) (volume : Measure V) :=
      (hW2m k).mul hgH₀.1.norm
    have h1 := eLpNorm_le_add (A := fun x => drt (F k x, H k x) (gF k x, gH k x) -
      drt (F₀ x, H₀ x) (gF₀ x, gH₀ x))
      (B := fun x => (1 / ε) * ‖gF k x - gF₀ x‖ + (1 / ε) * ‖gH k x - gH₀ x‖)
      (C := fun x => W1 k x * ‖gF₀ x‖ + W2 k x * ‖gH₀ x‖) (hB1.add hB2) (hC1.add hC2) (fun x => by
        simp only [Real.norm_eq_abs, hW1, hW2]
        exact drt_bound hκ hε hκε (hS k x))
    refine h1.trans (add_le_add ?_ ?_)
    · refine (eLpNorm_add_le hB1 hB2 (by norm_num)).trans (le_of_eq ?_)
      rw [eLpNorm_cmul_norm hc, eLpNorm_cmul_norm hc]
    · exact eLpNorm_add_le hC1 hC2 (by norm_num)
  have hA : Tendsto (fun k => eLpNorm (fun x => W1 k x * ‖gF₀ x‖) 2 volume +
      eLpNorm (fun x => W2 k x * ‖gH₀ x‖) 2 volume) atTop (𝓝 0) := by
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨m1, hm1, hae1⟩ := ae_subseq hF hF₀ hLF hns
    obtain ⟨m2, hm2, hae2⟩ := ae_subseq hH hH₀ hLH (hns.comp hm1.tendsto_atTop)
    have hconv : ∀ᵐ x, Tendsto (fun j => (F (ns (m1 (m2 j))) x, H (ns (m1 (m2 j))) x)) atTop
        (𝓝 (F₀ x, H₀ x)) := by
      filter_upwards [hae1, hae2] with x h1 h2
      exact (h1.comp hm2.tendsto_atTop).prodMk_nhds h2
    refine ⟨fun j => m1 (m2 j), tz_add ?_ ?_⟩
    · refine tendsto_weighted hgF₀ (w := fun j => W1 (ns (m1 (m2 j)))) (C := 2 / ε) (fun j => hW1m _)
        (fun j x => ?_) ?_
      · simp only [hW1, abs_abs]
        have := abs_sub (A1 (F (ns (m1 (m2 j))) x, H (ns (m1 (m2 j))) x)) (A1 (F₀ x, H₀ x))
        have h2e : (2 : ℝ) / ε = 1 / ε + 1 / ε := by ring
        linarith [A1_bound (hS (ns (m1 (m2 j))) x) hκ hε hκε, A1_bound (hS₀ x) hκ hε hκε]
      · filter_upwards [hconv, weakDeriv_zero' hF₀ hgF₀ hwF₀] with x hx hz
        rcases lt_or_eq_of_le (hS₀ x).1 with h | h
        · have h3 := (tendsto_A (hS₀ x) hκ hε hκε h hx).1
          have h4 : Tendsto (fun j => |A1 (F (ns (m1 (m2 j))) x, H (ns (m1 (m2 j))) x) -
              A1 (F₀ x, H₀ x)|) atTop (𝓝 0) := by
            have := (h3.sub_const (A1 (F₀ x, H₀ x))).abs
            simpa using this
          have := h4.mul_const ‖gF₀ x‖
          simpa [hW1] using this
        · simp only [hz h.symm, norm_zero, mul_zero]
          exact tendsto_const_nhds
    · refine tendsto_weighted hgH₀ (w := fun j => W2 (ns (m1 (m2 j)))) (C := 2 / ε) (fun j => hW2m _)
        (fun j x => ?_) ?_
      · simp only [hW2, abs_abs]
        have := abs_sub (A2 (F (ns (m1 (m2 j))) x, H (ns (m1 (m2 j))) x)) (A2 (F₀ x, H₀ x))
        have h2e : (2 : ℝ) / ε = 1 / ε + 1 / ε := by ring
        linarith [A2_bound (hS (ns (m1 (m2 j))) x) hκ hε hκε, A2_bound (hS₀ x) hκ hε hκε]
      · filter_upwards [hconv, weakDeriv_zero' hH₀ hgH₀ hwH₀] with x hx hz
        rcases lt_or_eq_of_le (hS₀ x).1 with h | h
        · have h3 := (tendsto_A (hS₀ x) hκ hε hκε h hx).2
          have h4 : Tendsto (fun j => |A2 (F (ns (m1 (m2 j))) x, H (ns (m1 (m2 j))) x) -
              A2 (F₀ x, H₀ x)|) atTop (𝓝 0) := by
            have := (h3.sub_const (A2 (F₀ x, H₀ x))).abs
            simpa using this
          have := h4.mul_const ‖gH₀ x‖
          simpa [hW2] using this
        · have hH0 : H₀ x = 0 := by
            have := rt_zero (hS₀ x) h.symm
            simp only [Prod.mk_eq_zero] at this
            exact this.2
          simp only [hz hH0, norm_zero, mul_zero]
          exact tendsto_const_nhds
  have hB : Tendsto (fun k => ENNReal.ofReal (1 / ε) * eLpNorm (fun x => gF k x - gF₀ x) 2 volume +
      ENNReal.ofReal (1 / ε) * eLpNorm (fun x => gH k x - gH₀ x) 2 volume) atTop (𝓝 0) :=
    tz_add (tz_const_mul hDF ENNReal.ofReal_ne_top) (tz_const_mul hDH ENNReal.ofReal_ne_top)
  exact tz_of_le (tz_add hB hA) hle

end conv

end LiebOpen
end

/-! The construction, for a fixed `κ`, and its limit as `k → ∞`. -/

open MeasureTheory Filter Topology Finset
open scoped ENNReal NNReal


noncomputable section

namespace LiebOpen

/-! ### Parameters `κ_m = 1 - 1/(m+2)`, `ε_m = √(1 - κ_m²)` -/

def kap (m : ℕ) : ℝ := 1 - tseq (m + 1)
def eps (m : ℕ) : ℝ := Real.sqrt (1 - kap m ^ 2)

lemma tseq_succ_lt_one (m : ℕ) : tseq (m + 1) < 1 := by
  unfold tseq
  push_cast
  rw [div_lt_one (by positivity)]
  linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

lemma kap_pos (m : ℕ) : 0 < kap m := by unfold kap; linarith [tseq_succ_lt_one m]
lemma kap_lt_one (m : ℕ) : kap m < 1 := by unfold kap; linarith [tseq_pos (m + 1)]

lemma kap_eps (m : ℕ) : kap m ^ 2 + eps m ^ 2 = 1 := by
  unfold eps
  rw [Real.sq_sqrt (by nlinarith [kap_pos m, kap_lt_one m])]
  ring

lemma eps_pos (m : ℕ) : 0 < eps m := Real.sqrt_pos.2 (by nlinarith [kap_pos m, kap_lt_one m])

lemma tendsto_kap : Tendsto kap atTop (𝓝 1) := by
  change Tendsto (fun m => 1 - tseq (m + 1)) atTop (𝓝 1)
  have h := (tendsto_nhdsWithin_iff.1 tendsto_tseq).1.comp (tendsto_add_atTop_nat 1)
  have := (tendsto_const_nhds (x := (1 : ℝ))).sub h
  simpa [kap, Function.comp_def] using this

lemma tendsto_eps : Tendsto eps atTop (𝓝 0) := by
  change Tendsto (fun m => Real.sqrt (1 - kap m ^ 2)) atTop (𝓝 0)
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_kap.pow 2)
  have := (Real.continuous_sqrt.tendsto _).comp h
  simpa [eps, Function.comp_def] using this

lemma tendsto_one_sub_kap : Tendsto (fun m => 1 - kap m) atTop (𝓝 0) := by
  have := (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_kap
  simpa using this

/-! ### The functions -/

section defs
variable {V : Type*}

/-- `min(h, κ F)`, written with a positive part. -/
def low (h F : V → ℝ) (κ : ℝ) (x : V) : ℝ := h x - max (h x - κ * F x) 0

def dlow (h F dh dF : V → ℝ) (κ : ℝ) (x : V) : ℝ :=
  dh x - {y | 0 < h y - κ * F y}.indicator (fun y => dh y - κ * dF y) x

/-- `max(g, ε f)`, written with a positive part. -/
def up (g f : V → ℝ) (ε : ℝ) (x : V) : ℝ := g x + max (ε * f x - g x) 0

def dup (g f dg df : V → ℝ) (ε : ℝ) (x : V) : ℝ :=
  dg x + {y | 0 < ε * f y - g y}.indicator (fun y => ε * df y - dg y) x

def rtf (F H : V → ℝ) (x : V) : ℝ := rt (F x, H x)

def drtf (F H dF dH : V → ℝ) (x : V) : ℝ := drt (F x, H x) (dF x, dH x)

lemma low_eq_min (h F : V → ℝ) (κ : ℝ) (x : V) : low h F κ x = min (h x) (κ * F x) := by
  unfold low
  rcases le_total (h x) (κ * F x) with c | c
  · rw [max_eq_right (by linarith), min_eq_left c]; ring
  · rw [max_eq_left (by linarith), min_eq_right c]; ring

lemma low_cone {h F : V → ℝ} {κ : ℝ} (hκ : 0 ≤ κ) (hh : ∀ x, 0 ≤ h x) (hF : ∀ x, 0 ≤ F x) (x : V) :
    (F x, low h F κ x) ∈ cone κ := by
  rw [low_eq_min]
  simp only [cone, Set.mem_ofPred_eq]
  exact ⟨hF x, le_min (hh x) (mul_nonneg hκ (hF x)), min_le_right _ _⟩

lemma low_nonneg {h F : V → ℝ} {κ : ℝ} (hκ : 0 ≤ κ) (hh : ∀ x, 0 ≤ h x) (hF : ∀ x, 0 ≤ F x)
    (x : V) : 0 ≤ low h F κ x :=
  (low_cone hκ hh hF x).2.1

lemma low_lip (h a b κ : ℝ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    |(h - max (h - κ * a) 0) - (h - max (h - κ * b) 0)| ≤ |a - b| := by
  have e : (h - max (h - κ * a) 0) - (h - max (h - κ * b) 0) =
      -(max (h - κ * a) 0 - max (h - κ * b) 0) := by ring
  rw [e, abs_neg]
  calc |max (h - κ * a) 0 - max (h - κ * b) 0| ≤ |(h - κ * a) - (h - κ * b)| :=
        abs_max_sub_max_le_abs _ _ _
    _ = κ * |a - b| := by
        rw [show (h - κ * a) - (h - κ * b) = κ * (b - a) by ring, abs_mul, abs_of_nonneg hκ0,
          abs_sub_comm]
    _ ≤ |a - b| := mul_le_of_le_one_left (abs_nonneg _) hκ1

/-- The key identity `√(f² - min(h, κf)²) = max(g, εf)` when `f² = g² + h²`. -/
lemma rt_min_eq {f g h κ ε : ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g) (hh : 0 ≤ h) (hsq : f ^ 2 = g ^ 2 + h ^ 2)
    (hκ : 0 ≤ κ) (hε : 0 ≤ ε) (hκε : κ ^ 2 + ε ^ 2 = 1) :
    rt (f, min h (κ * f)) = g + max (ε * f - g) 0 := by
  unfold rt
  simp only
  have e2 : (κ * f) ^ 2 + (ε * f) ^ 2 = f ^ 2 := by
    rw [mul_pow, mul_pow, ← add_mul, hκε, one_mul]
  have hεf : 0 ≤ ε * f := mul_nonneg hε hf
  rcases le_total h (κ * f) with c | c
  · rw [min_eq_left c]
    have e1 : h ^ 2 ≤ (κ * f) ^ 2 := pow_le_pow_left₀ hh c 2
    have h1 : ε * f ≤ g := by
      by_contra hc
      push Not at hc
      nlinarith [mul_pos (sub_pos.2 hc) (by linarith : 0 < ε * f + g)]
    rw [max_eq_right (by linarith), add_zero, show f ^ 2 - h ^ 2 = g ^ 2 by linarith,
      Real.sqrt_sq hg]
  · rw [min_eq_right c]
    have e1 : (κ * f) ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ (mul_nonneg hκ hf) c 2
    have h1 : g ≤ ε * f := by
      by_contra hc
      push Not at hc
      nlinarith [mul_pos (sub_pos.2 hc) (by linarith : 0 < ε * f + g)]
    rw [max_eq_left (by linarith), show f ^ 2 - (κ * f) ^ 2 = (ε * f) ^ 2 by linarith,
      Real.sqrt_sq hεf]
    ring

end defs

section weak
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasureSpace V] [BorelSpace V] [(volume : Measure V).IsAddHaarMeasure]

lemma low_weak {h F dh dF : V → ℝ} {e : V} (κ : ℝ) (hh : MemLp h 2 (volume : Measure V))
    (hF : MemLp F 2 (volume : Measure V)) (hhm : Measurable h) (hFm : Measurable F)
    (hdh : MemLp dh 2 (volume : Measure V)) (hdF : MemLp dF 2 (volume : Measure V))
    (hwh : IsWeakDeriv h dh e) (hwF : IsWeakDeriv F dF e) :
    MemLp (low h F κ) 2 (volume : Measure V) ∧ MemLp (dlow h F dh dF κ) 2 (volume : Measure V) ∧
      IsWeakDeriv (low h F κ) (dlow h F dh dF κ) e := by
  have hu : MemLp (fun x => h x - κ * F x) 2 (volume : Measure V) := hh.sub (hF.const_mul κ)
  have hum : Measurable (fun x => h x - κ * F x) := hhm.sub (hFm.const_mul κ)
  have hdu : MemLp (fun x => dh x - κ * dF x) 2 (volume : Measure V) := hdh.sub (hdF.const_mul κ)
  have hwu : IsWeakDeriv (fun x => h x - κ * F x) (fun x => dh x - κ * dF x) e :=
    IsWeakDeriv.sub' hh (hF.const_mul κ) hdh (hdF.const_mul κ) hwh (hwF.const_mul' κ)
  obtain ⟨h1, h2, h3⟩ := chain_pos hu hum hdu hwu
  exact ⟨hh.sub h1, hdh.sub h2, IsWeakDeriv.sub' hh h1 hdh h2 hwh h3⟩

lemma up_weak {g f dg df : V → ℝ} {e : V} (ε : ℝ) (hg : MemLp g 2 (volume : Measure V))
    (hf : MemLp f 2 (volume : Measure V)) (hgm : Measurable g) (hfm : Measurable f)
    (hdg : MemLp dg 2 (volume : Measure V)) (hdf : MemLp df 2 (volume : Measure V))
    (hwg : IsWeakDeriv g dg e) (hwf : IsWeakDeriv f df e) :
    MemLp (up g f ε) 2 (volume : Measure V) ∧ MemLp (dup g f dg df ε) 2 (volume : Measure V) ∧
      IsWeakDeriv (up g f ε) (dup g f dg df ε) e := by
  have hu : MemLp (fun x => ε * f x - g x) 2 (volume : Measure V) := (hf.const_mul ε).sub hg
  have hum : Measurable (fun x => ε * f x - g x) := (hfm.const_mul ε).sub hgm
  have hdu : MemLp (fun x => ε * df x - dg x) 2 (volume : Measure V) := (hdf.const_mul ε).sub hdg
  have hwu : IsWeakDeriv (fun x => ε * f x - g x) (fun x => ε * df x - dg x) e :=
    IsWeakDeriv.sub' (hf.const_mul ε) hg (hdf.const_mul ε) hdg (hwf.const_mul' ε) hwg
  obtain ⟨h1, h2, h3⟩ := chain_pos hu hum hdu hwu
  exact ⟨hg.add h1, hdg.add h2, IsWeakDeriv.add' hg h1 hdg h2 hwg h3⟩

/-- Weak derivatives in `L²` are unique. -/
lemma weakDeriv_unique {u g₁ g₂ : V → ℝ} {e : V} (hu : MemLp u 2 (volume : Measure V))
    (h1 : MemLp g₁ 2 (volume : Measure V)) (h2 : MemLp g₂ 2 (volume : Measure V))
    (hw1 : IsWeakDeriv u g₁ e) (hw2 : IsWeakDeriv u g₂ e) : g₁ =ᵐ[volume] g₂ := by
  have t1 := tendsto_quot hu h1 hw1
  have t2 := tendsto_quot hu h2 hw2
  have hle : ∀ t : ℝ, eLpNorm (fun x => g₁ x - g₂ x) 2 volume ≤
      eLpNorm (fun x => t⁻¹ • (u (x + t • e) - u x) - g₂ x) 2 volume +
        eLpNorm (fun x => t⁻¹ • (u (x + t • e) - u x) - g₁ x) 2 volume := by
    intro t
    have h3 : AEStronglyMeasurable (fun x => u (x + t • e)) (volume : Measure V) :=
      hu.1.comp_measurePreserving (measurePreserving_add_right volume (t • e))
    have hq : AEStronglyMeasurable (fun x => t⁻¹ • (u (x + t • e) - u x)) (volume : Measure V) :=
      (h3.sub hu.1).const_smul (t⁻¹ : ℝ)
    calc eLpNorm (fun x => g₁ x - g₂ x) 2 volume
        = eLpNorm ((fun x => t⁻¹ • (u (x + t • e) - u x)) - g₂ -
            ((fun x => t⁻¹ • (u (x + t • e) - u x)) - g₁)) 2 volume := by
          congr 1; funext x; simp only [Pi.sub_apply]; ring
      _ ≤ eLpNorm ((fun x => t⁻¹ • (u (x + t • e) - u x)) - g₂) 2 volume +
            eLpNorm ((fun x => t⁻¹ • (u (x + t • e) - u x)) - g₁) 2 volume :=
          eLpNorm_sub_le (hq.sub h2.1) (hq.sub h1.1) (by norm_num)
      _ = _ := rfl
  have h0 : eLpNorm (fun x => g₁ x - g₂ x) 2 volume = 0 :=
    nonpos_iff_eq_zero.1 (ge_of_tendsto' (tz_add t2 t1) hle)
  have h0' : eLpNorm (g₁ - g₂) 2 volume = 0 := h0
  rw [eLpNorm_eq_zero_iff (h1.1.sub h2.1) (by norm_num)] at h0'
  replace h0 := h0'
  filter_upwards [h0] with x hx
  simpa [sub_eq_zero] using hx

end weak

/-! ### The data -/

section data
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasureSpace V] [BorelSpace V] [(volume : Measure V).IsAddHaarMeasure]
variable {ι : Type*} [Fintype ι]

/-- Everything we know, with measurable and everywhere nonnegative representatives. -/
structure Data (b : ι → V) (F : ℕ → V → ℝ) (f g h : V → ℝ) (dF : ℕ → ι → V → ℝ)
    (df dg dh : ι → V → ℝ) : Prop where
  mF : ∀ k, Measurable (F k)
  mf : Measurable f
  mg : Measurable g
  mh : Measurable h
  nF : ∀ k x, 0 ≤ F k x
  nf : ∀ x, 0 ≤ f x
  ng : ∀ x, 0 ≤ g x
  nh : ∀ x, 0 ≤ h x
  LF : ∀ k, MemLp (F k) 2 (volume : Measure V)
  Lf : MemLp f 2 (volume : Measure V)
  Lg : MemLp g 2 (volume : Measure V)
  Lh : MemLp h 2 (volume : Measure V)
  LdF : ∀ k i, MemLp (dF k i) 2 (volume : Measure V)
  Ldf : ∀ i, MemLp (df i) 2 (volume : Measure V)
  Ldg : ∀ i, MemLp (dg i) 2 (volume : Measure V)
  Ldh : ∀ i, MemLp (dh i) 2 (volume : Measure V)
  wF : ∀ k i, IsWeakDeriv (F k) (dF k i) (b i)
  wf : ∀ i, IsWeakDeriv f (df i) (b i)
  wg : ∀ i, IsWeakDeriv g (dg i) (b i)
  wh : ∀ i, IsWeakDeriv h (dh i) (b i)
  sq : ∀ᵐ x, f x ^ 2 = g x ^ 2 + h x ^ 2
  cL : Tendsto (fun k => eLpNorm (fun x => F k x - f x) 2 volume) atTop (𝓝 0)
  cD : ∀ i, Tendsto (fun k => eLpNorm (fun x => dF k i x - df i x) 2 volume) atTop (𝓝 0)

variable {b : ι → V} {F : ℕ → V → ℝ} {f g h : V → ℝ} {dF : ℕ → ι → V → ℝ} {df dg dh : ι → V → ℝ}

lemma Data.up_eq (D : Data b F f g h dF df dg dh) (m : ℕ) :
    rtf f (low h f (kap m)) =ᵐ[volume] up g f (eps m) := by
  filter_upwards [D.sq] with x hx
  simp only [rtf, up]
  rw [low_eq_min]
  exact rt_min_eq (D.nf x) (D.ng x) (D.nh x) hx (kap_pos m).le (eps_pos m).le (kap_eps m)

/-- The lower component converges as `k → ∞`. -/
lemma Data.conv_low (D : Data b F f g h dF df dg dh) (m : ℕ) :
    Tendsto (fun k => eLpNorm (fun x => low h (F k) (kap m) x - low h f (kap m) x) 2 volume)
      atTop (𝓝 0) ∧
    ∀ i, Tendsto (fun k => eLpNorm (fun x => dlow h (F k) (dh i) (dF k i) (kap m) x -
      dlow h f (dh i) (df i) (kap m) x) 2 volume) atTop (𝓝 0) := by
  have hκ0 := (kap_pos m).le
  have hκ1 := (kap_lt_one m).le
  refine ⟨tz_of_le D.cL fun k => eLpNorm_mono fun x => ?_, fun i => ?_⟩
  · simp only [low, Real.norm_eq_abs]
    exact low_lip _ _ _ _ hκ0 hκ1
  have hL : Tendsto (fun k => eLpNorm (fun x => (h x - kap m * F k x) - (h x - kap m * f x)) 2 volume)
      atTop (𝓝 0) := by
    refine tz_of_le D.cL fun k => eLpNorm_mono fun x => ?_
    simp only [Real.norm_eq_abs]
    rw [show (h x - kap m * F k x) - (h x - kap m * f x) = kap m * (f x - F k x) by ring, abs_mul,
      abs_of_pos (kap_pos m), abs_sub_comm]
    exact mul_le_of_le_one_left (abs_nonneg _) hκ1
  have hD : Tendsto (fun k => eLpNorm (fun x => (dh i x - kap m * dF k i x) -
      (dh i x - kap m * df i x)) 2 volume) atTop (𝓝 0) := by
    refine tz_of_le (D.cD i) fun k => eLpNorm_mono fun x => ?_
    simp only [Real.norm_eq_abs]
    rw [show (dh i x - kap m * dF k i x) - (dh i x - kap m * df i x) = kap m * (df i x - dF k i x) by
      ring, abs_mul, abs_of_pos (kap_pos m), abs_sub_comm]
    exact mul_le_of_le_one_left (abs_nonneg _) hκ1
  have hw₀ : IsWeakDeriv (fun x => h x - kap m * f x) (fun x => dh i x - kap m * df i x) (b i) :=
    IsWeakDeriv.sub' D.Lh (D.Lf.const_mul _) (D.Ldh i) ((D.Ldf i).const_mul _) (D.wh i)
      ((D.wf i).const_mul' _)
  have := tendsto_pos (u := fun k x => h x - kap m * F k x) (u₀ := fun x => h x - kap m * f x)
    (g := fun k x => dh i x - kap m * dF k i x) (g₀ := fun x => dh i x - kap m * df i x)
    (fun k => D.mh.sub ((D.mF k).const_mul _)) (D.mh.sub (D.mf.const_mul _))
    (fun k => D.Lh.sub ((D.LF k).const_mul _)) (D.Lh.sub (D.Lf.const_mul _))
    (fun k => (D.Ldh i).sub ((D.LdF k i).const_mul _)) ((D.Ldh i).sub ((D.Ldf i).const_mul _)) hw₀ hL hD
  refine this.congr fun k => ?_
  rw [← eLpNorm_neg]
  congr 1
  funext x
  simp only [dlow, Pi.neg_apply]
  ring

/-- The upper component converges as `k → ∞`. -/
lemma Data.conv_up (D : Data b F f g h dF df dg dh) (m : ℕ) :
    Tendsto (fun k => eLpNorm (fun x => rtf (F k) (low h (F k) (kap m)) x - up g f (eps m) x) 2 volume)
      atTop (𝓝 0) ∧
    ∀ i, Tendsto (fun k => eLpNorm (fun x => drtf (F k) (low h (F k) (kap m)) (dF k i)
      (dlow h (F k) (dh i) (dF k i) (kap m)) x - dup g f (dg i) (df i) (eps m) x) 2 volume)
      atTop (𝓝 0) := by
  have hκ0 := (kap_pos m).le
  have hκ1 := (kap_lt_one m).le
  have hε := eps_pos m
  have hκε := kap_eps m
  have hcone : ∀ k x, (F k x, low h (F k) (kap m) x) ∈ cone (kap m) := fun k x =>
    low_cone hκ0 D.nh (D.nF k) x
  have hcone₀ : ∀ x, (f x, low h f (kap m) x) ∈ cone (kap m) := fun x => low_cone hκ0 D.nh D.nf x
  obtain ⟨cl, cd⟩ := D.conv_low m
  constructor
  · have h1 : ∀ k, eLpNorm (fun x => rtf (F k) (low h (F k) (kap m)) x - up g f (eps m) x) 2 volume =
        eLpNorm (fun x => rtf (F k) (low h (F k) (kap m)) x - rtf f (low h f (kap m)) x) 2 volume := by
      intro k
      refine eLpNorm_congr_ae ?_
      filter_upwards [D.up_eq m] with x hx
      rw [hx]
    simp only [h1]
    have h2 : Tendsto (fun k => ENNReal.ofReal (2 / eps m) * eLpNorm (fun x => F k x - f x) 2 volume)
        atTop (𝓝 0) := tz_const_mul D.cL ENNReal.ofReal_ne_top
    refine tz_of_le h2 fun k => ?_
    rw [← eLpNorm_cmul_norm (by positivity)]
    refine eLpNorm_mono_real fun x => ?_
    simp only [rtf, Real.norm_eq_abs]
    refine (rt_lip (hcone k x) (hcone₀ x) hκ0 hε hκε).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Prod.norm_def]
    simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
    exact max_le le_rfl (by simp only [low]; exact low_lip _ _ _ _ hκ0 hκ1)
  · intro i
    obtain ⟨l1, l2, l3⟩ := low_weak (e := b i) (kap m) D.Lh D.Lf D.mh D.mf (D.Ldh i) (D.Ldf i) (D.wh i)
      (D.wf i)
    obtain ⟨r1, r2, r3⟩ := chain_rt hκ0 hε hκε D.Lf l1 (D.Ldf i) l2 (D.wf i) l3 hcone₀
    obtain ⟨u1, u2, u3⟩ := up_weak (e := b i) (eps m) D.Lg D.Lf D.mg D.mf (D.Ldg i) (D.Ldf i) (D.wg i)
      (D.wf i)
    have huniq : drtf f (low h f (kap m)) (df i) (dlow h f (dh i) (df i) (kap m)) =ᵐ[volume]
        dup g f (dg i) (df i) (eps m) :=
      weakDeriv_unique u1 r2 u2 (r3.congr (D.up_eq m) (ae_eq_refl _)) u3
    have hlow_m : ∀ k, Measurable (low h (F k) (kap m)) := fun k =>
      D.mh.sub ((D.mh.sub ((D.mF k).const_mul _)).max measurable_const)
    have hlow₀m : Measurable (low h f (kap m)) :=
      D.mh.sub ((D.mh.sub (D.mf.const_mul _)).max measurable_const)
    have hT := tendsto_rt hκ0 hε hκε (F := F) (H := fun k => low h (F k) (kap m))
      (gF := fun k => dF k i) (gH := fun k => dlow h (F k) (dh i) (dF k i) (kap m))
      (F₀ := f) (H₀ := low h f (kap m)) (gF₀ := df i) (gH₀ := dlow h f (dh i) (df i) (kap m))
      D.mF hlow_m D.mf hlow₀m D.LF
      (fun k => (low_weak (e := b i) (kap m) D.Lh (D.LF k) D.mh (D.mF k) (D.Ldh i) (D.LdF k i) (D.wh i)
        (D.wF k i)).1) D.Lf l1 (fun k => D.LdF k i)
      (fun k => (low_weak (e := b i) (kap m) D.Lh (D.LF k) D.mh (D.mF k) (D.Ldh i) (D.LdF k i) (D.wh i)
        (D.wF k i)).2.1) (D.Ldf i) l2 (D.wf i) l3 hcone hcone₀ D.cL cl (D.cD i) (cd i)
    refine hT.congr fun k => ?_
    refine eLpNorm_congr_ae ?_
    filter_upwards [huniq] with x hx
    simp only [drtf] at hx ⊢
    rw [hx]

end data

end LiebOpen
end

/-! The limit `κ → 1`, a diagonal argument, and the core theorem. -/

open MeasureTheory Filter Topology Finset
open scoped ENNReal NNReal


noncomputable section

namespace LiebOpen

lemma tz_mul_const {ι : Type*} {l : Filter ι} {m : ι → ℝ≥0∞} (h : Tendsto m l (𝓝 0)) {a : ℝ≥0∞}
    (ha : a ≠ ⊤) : Tendsto (fun x => m x * a) l (𝓝 0) := by
  have := ENNReal.Tendsto.mul_const h (Or.inr ha)
  rwa [zero_mul] at this

/-- A diagonal sequence. -/
lemma diag {A : ℕ → ℕ → ℝ≥0∞} (hA : ∀ m, Tendsto (A m) atTop (𝓝 0)) :
    ∃ mk : ℕ → ℕ, Tendsto mk atTop atTop ∧ Tendsto (fun k => A (mk k) k) atTop (𝓝 0) := by
  have hN : ∀ m, ∃ N, ∀ k ≥ N, A m k < ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ := fun m =>
    eventually_atTop.1 ((hA m).eventually (gt_mem_nhds (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top _))))
  choose N hN using hN
  let N' : ℕ → ℕ := fun m => (Finset.range (m + 1)).sup N
  have hNle : ∀ m, N m ≤ N' m := fun m =>
    Finset.le_sup (f := N) (Finset.mem_range.2 (Nat.lt_succ_self m))
  let mk : ℕ → ℕ := fun k => Nat.findGreatest (fun m => N' m ≤ k) k
  have h1 : Tendsto mk atTop atTop := by
    refine tendsto_atTop.2 fun M => eventually_atTop.2 ⟨max M (N' M), fun k hk => ?_⟩
    exact Nat.le_findGreatest (le_of_max_le_left hk) (le_of_max_le_right hk)
  have h2 : ∀ k, N' 0 ≤ k → N' (mk k) ≤ k := fun k hk =>
    Nat.findGreatest_spec (P := fun m => N' m ≤ k) (Nat.zero_le k) hk
  refine ⟨mk, h1, ?_⟩
  have h3 : Tendsto (fun k => ((mk k + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp ((tendsto_add_atTop_nat 1).comp h1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop (N' 0)] with k hk
  exact (hN (mk k) k ((hNle (mk k)).trans (h2 k hk))).le

section data
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasureSpace V] [BorelSpace V] [(volume : Measure V).IsAddHaarMeasure]
variable {ι : Type*} [Fintype ι]
variable {b : ι → V} {F : ℕ → V → ℝ} {f g h : V → ℝ} {dF : ℕ → ι → V → ℝ} {df dg dh : ι → V → ℝ}

lemma tri {a c d : V → ℝ} (ha : AEStronglyMeasurable a (volume : Measure V))
    (hc : AEStronglyMeasurable c (volume : Measure V)) (hd : AEStronglyMeasurable d (volume : Measure V)) :
    eLpNorm (fun x => a x - d x) 2 volume ≤
      eLpNorm (fun x => a x - c x) 2 volume + eLpNorm (fun x => c x - d x) 2 volume := by
  calc eLpNorm (fun x => a x - d x) 2 volume
      = eLpNorm ((fun x => a x - c x) + (fun x => c x - d x)) 2 volume := by
        congr 1; funext x; simp only [Pi.add_apply]; ring
    _ ≤ _ := eLpNorm_add_le (ha.sub hc) (hc.sub hd) (by norm_num)

lemma Data.h_le_f (D : Data b F f g h dF df dg dh) : ∀ᵐ x, h x ≤ f x := by
  filter_upwards [D.sq] with x hx
  by_contra hc
  push Not at hc
  nlinarith [mul_pos (sub_pos.2 hc) (by linarith [D.nf x] : 0 < h x + f x), sq_nonneg (g x)]

lemma eLpNorm_cmul_le {c : ℝ} (hc : 0 ≤ c) {u v : V → ℝ} (h : ∀ᵐ x, |u x| ≤ c * |v x|) :
    eLpNorm u 2 (volume : Measure V) ≤ ENNReal.ofReal c * eLpNorm v 2 volume := by
  rw [← eLpNorm_cmul_norm hc]
  refine eLpNorm_mono_ae ?_
  filter_upwards [h] with x hx
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ c * ‖v x‖), Real.norm_eq_abs, Real.norm_eq_abs]
  exact hx

lemma Data.lim_low (D : Data b F f g h dF df dg dh) :
    Tendsto (fun m => eLpNorm (fun x => low h f (kap m) x - h x) 2 volume) atTop (𝓝 0) ∧
    ∀ i, Tendsto (fun m => eLpNorm (fun x => dlow h f (dh i) (df i) (kap m) x - dh i x) 2 volume)
      atTop (𝓝 0) := by
  have hc : ∀ m, 0 ≤ 1 - kap m := fun m => by linarith [kap_lt_one m]
  have hk : Tendsto (fun m => ENNReal.ofReal (1 - kap m)) atTop (𝓝 0) := tz_ofReal tendsto_one_sub_kap
  constructor
  · refine tz_of_le (tz_mul_const hk D.Lf.2.ne) fun m => eLpNorm_cmul_le (hc m) ?_
    filter_upwards [D.h_le_f] with x hx
    simp only [low]
    rw [show h x - max (h x - kap m * f x) 0 - h x = -max (h x - kap m * f x) 0 by ring, abs_neg,
      abs_of_nonneg (le_max_right _ _), abs_of_nonneg (D.nf x)]
    exact max_le (by linarith) (mul_nonneg (hc m) (D.nf x))
  · intro i
    have hL : Tendsto (fun m => eLpNorm (fun x => (h x - kap m * f x) - (h x - f x)) 2 volume)
        atTop (𝓝 0) := by
      refine tz_of_le (tz_mul_const hk D.Lf.2.ne) fun m => eLpNorm_cmul_le (hc m) ?_
      refine Eventually.of_forall fun x => ?_
      rw [show (h x - kap m * f x) - (h x - f x) = (1 - kap m) * f x by ring, abs_mul,
        abs_of_nonneg (hc m)]
    have hD : Tendsto (fun m => eLpNorm (fun x => (dh i x - kap m * df i x) - (dh i x - df i x)) 2
        volume) atTop (𝓝 0) := by
      refine tz_of_le (tz_mul_const hk (D.Ldf i).2.ne) fun m => eLpNorm_cmul_le (hc m) ?_
      refine Eventually.of_forall fun x => ?_
      rw [show (dh i x - kap m * df i x) - (dh i x - df i x) = (1 - kap m) * df i x by ring, abs_mul,
        abs_of_nonneg (hc m)]
    have key := tendsto_pos (u := fun m x => h x - kap m * f x) (u₀ := fun x => h x - f x)
      (g := fun m x => dh i x - kap m * df i x) (g₀ := fun x => dh i x - df i x)
      (fun m => D.mh.sub (D.mf.const_mul _)) (D.mh.sub D.mf)
      (fun m => D.Lh.sub (D.Lf.const_mul _)) (D.Lh.sub D.Lf)
      (fun m => (D.Ldh i).sub ((D.Ldf i).const_mul _)) ((D.Ldh i).sub (D.Ldf i))
      (IsWeakDeriv.sub' D.Lh D.Lf (D.Ldh i) (D.Ldf i) (D.wh i) (D.wf i)) hL hD
    refine key.congr fun m => ?_
    rw [← eLpNorm_neg]
    refine eLpNorm_congr_ae ?_
    filter_upwards [D.h_le_f] with x hx
    have h0 : ¬ (0 < h x - f x) := by linarith
    simp only [Pi.neg_apply, dlow, Set.indicator_apply, Set.mem_ofPred_eq, h0, if_false]
    ring

lemma Data.lim_up (D : Data b F f g h dF df dg dh) :
    Tendsto (fun m => eLpNorm (fun x => up g f (eps m) x - g x) 2 volume) atTop (𝓝 0) ∧
    ∀ i, Tendsto (fun m => eLpNorm (fun x => dup g f (dg i) (df i) (eps m) x - dg i x) 2 volume)
      atTop (𝓝 0) := by
  have hc : ∀ m, 0 ≤ eps m := fun m => (eps_pos m).le
  have hk : Tendsto (fun m => ENNReal.ofReal (eps m)) atTop (𝓝 0) := tz_ofReal tendsto_eps
  constructor
  · refine tz_of_le (tz_mul_const hk D.Lf.2.ne) fun m => eLpNorm_cmul_le (hc m) ?_
    refine Eventually.of_forall fun x => ?_
    simp only [up]
    rw [show g x + max (eps m * f x - g x) 0 - g x = max (eps m * f x - g x) 0 by ring,
      abs_of_nonneg (le_max_right _ _), abs_of_nonneg (D.nf x)]
    exact max_le (by linarith [D.ng x]) (mul_nonneg (hc m) (D.nf x))
  · intro i
    have hL : Tendsto (fun m => eLpNorm (fun x => (eps m * f x - g x) - (-g x)) 2 volume)
        atTop (𝓝 0) := by
      refine tz_of_le (tz_mul_const hk D.Lf.2.ne) fun m => eLpNorm_cmul_le (hc m) ?_
      refine Eventually.of_forall fun x => ?_
      rw [show (eps m * f x - g x) - (-g x) = eps m * f x by ring, abs_mul, abs_of_nonneg (hc m)]
    have hD : Tendsto (fun m => eLpNorm (fun x => (eps m * df i x - dg i x) - (-dg i x)) 2 volume)
        atTop (𝓝 0) := by
      refine tz_of_le (tz_mul_const hk (D.Ldf i).2.ne) fun m => eLpNorm_cmul_le (hc m) ?_
      refine Eventually.of_forall fun x => ?_
      rw [show (eps m * df i x - dg i x) - (-dg i x) = eps m * df i x by ring, abs_mul,
        abs_of_nonneg (hc m)]
    have key := tendsto_pos (u := fun m x => eps m * f x - g x) (u₀ := fun x => -g x)
      (g := fun m x => eps m * df i x - dg i x) (g₀ := fun x => -dg i x)
      (fun m => (D.mf.const_mul _).sub D.mg) D.mg.neg
      (fun m => (D.Lf.const_mul _).sub D.Lg) D.Lg.neg
      (fun m => ((D.Ldf i).const_mul _).sub (D.Ldg i)) (D.Ldg i).neg (D.wg i).neg' hL hD
    refine key.congr fun m => ?_
    congr 1
    funext x
    have h0 : ¬ (0 < -g x) := by linarith [D.ng x]
    simp only [dup, Set.indicator_apply, Set.mem_ofPred_eq, h0, if_false]
    ring

/-- **Core theorem**, for measurable and everywhere nonnegative representatives. -/
theorem Data.core (D : Data b F f g h dF df dg dh) :
    ∃ (G H : ℕ → V → ℝ) (dG dH : ℕ → ι → V → ℝ),
      (∀ k, MemLp (G k) 2 (volume : Measure V) ∧ MemLp (H k) 2 (volume : Measure V)) ∧
      (∀ k i, MemLp (dG k i) 2 (volume : Measure V) ∧ IsWeakDeriv (G k) (dG k i) (b i)) ∧
      (∀ k i, MemLp (dH k i) 2 (volume : Measure V) ∧ IsWeakDeriv (H k) (dH k i) (b i)) ∧
      (∀ k x, 0 ≤ G k x) ∧ (∀ k x, 0 ≤ H k x) ∧ (∀ k x, F k x ^ 2 = G k x ^ 2 + H k x ^ 2) ∧
      Tendsto (fun k => eLpNorm (fun x => G k x - g x) 2 volume) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm (fun x => H k x - h x) 2 volume) atTop (𝓝 0) ∧
      (∀ i, Tendsto (fun k => eLpNorm (fun x => dG k i x - dg i x) 2 volume) atTop (𝓝 0)) ∧
      (∀ i, Tendsto (fun k => eLpNorm (fun x => dH k i x - dh i x) 2 volume) atTop (𝓝 0)) := by
  -- the approximations for given `m` and `k`
  let Hk : ℕ → ℕ → V → ℝ := fun m k => low h (F k) (kap m)
  let dHk : ℕ → ℕ → ι → V → ℝ := fun m k i => dlow h (F k) (dh i) (dF k i) (kap m)
  let Gk : ℕ → ℕ → V → ℝ := fun m k => rtf (F k) (Hk m k)
  let dGk : ℕ → ℕ → ι → V → ℝ := fun m k i => drtf (F k) (Hk m k) (dF k i) (dHk m k i)
  let Hm : ℕ → V → ℝ := fun m => low h f (kap m)
  let dHm : ℕ → ι → V → ℝ := fun m i => dlow h f (dh i) (df i) (kap m)
  let Gm : ℕ → V → ℝ := fun m => up g f (eps m)
  let dGm : ℕ → ι → V → ℝ := fun m i => dup g f (dg i) (df i) (eps m)
  have wH : ∀ m k i, MemLp (Hk m k) 2 (volume : Measure V) ∧ MemLp (dHk m k i) 2 (volume : Measure V) ∧
      IsWeakDeriv (Hk m k) (dHk m k i) (b i) := fun m k i =>
    low_weak (kap m) D.Lh (D.LF k) D.mh (D.mF k) (D.Ldh i) (D.LdF k i) (D.wh i) (D.wF k i)
  have cone_k : ∀ m k x, (F k x, Hk m k x) ∈ cone (kap m) := fun m k x =>
    low_cone (kap_pos m).le D.nh (D.nF k) x
  have wG : ∀ m k i, MemLp (Gk m k) 2 (volume : Measure V) ∧ MemLp (dGk m k i) 2 (volume : Measure V) ∧
      IsWeakDeriv (Gk m k) (dGk m k i) (b i) := fun m k i =>
    chain_rt (kap_pos m).le (eps_pos m) (kap_eps m) (D.LF k) (wH m k i).1 (D.LdF k i) (wH m k i).2.1
      (D.wF k i) (wH m k i).2.2 (cone_k m k)
  have wHm : ∀ m i, MemLp (Hm m) 2 (volume : Measure V) ∧ MemLp (dHm m i) 2 (volume : Measure V) :=
    fun m i => ⟨(low_weak (e := b i) (kap m) D.Lh D.Lf D.mh D.mf (D.Ldh i) (D.Ldf i) (D.wh i)
      (D.wf i)).1, (low_weak (e := b i) (kap m) D.Lh D.Lf D.mh D.mf (D.Ldh i) (D.Ldf i) (D.wh i)
      (D.wf i)).2.1⟩
  have wGm : ∀ m i, MemLp (Gm m) 2 (volume : Measure V) ∧ MemLp (dGm m i) 2 (volume : Measure V) :=
    fun m i => ⟨(up_weak (e := b i) (eps m) D.Lg D.Lf D.mg D.mf (D.Ldg i) (D.Ldf i) (D.wg i)
      (D.wf i)).1, (up_weak (e := b i) (eps m) D.Lg D.Lf D.mg D.mf (D.Ldg i) (D.Ldf i) (D.wg i)
      (D.wf i)).2.1⟩
  -- the errors
  let A : ℕ → ℕ → ℝ≥0∞ := fun m k =>
    (eLpNorm (fun x => Gk m k x - Gm m x) 2 volume + eLpNorm (fun x => Hk m k x - Hm m x) 2 volume) +
      ∑ i, (eLpNorm (fun x => dGk m k i x - dGm m i x) 2 volume +
        eLpNorm (fun x => dHk m k i x - dHm m i x) 2 volume)
  let B : ℕ → ℝ≥0∞ := fun m =>
    (eLpNorm (fun x => Gm m x - g x) 2 volume + eLpNorm (fun x => Hm m x - h x) 2 volume) +
      ∑ i, (eLpNorm (fun x => dGm m i x - dg i x) 2 volume +
        eLpNorm (fun x => dHm m i x - dh i x) 2 volume)
  have hA : ∀ m, Tendsto (A m) atTop (𝓝 0) := by
    intro m
    obtain ⟨u1, u2⟩ := D.conv_up m
    obtain ⟨l1, l2⟩ := D.conv_low m
    have hs := tendsto_finset_sum (Finset.univ : Finset ι) (fun i _ => tz_add (u2 i) (l2 i))
    simp only [Finset.sum_const_zero] at hs
    exact tz_add (tz_add u1 l1) hs
  have hB : Tendsto B atTop (𝓝 0) := by
    obtain ⟨u1, u2⟩ := D.lim_up
    obtain ⟨l1, l2⟩ := D.lim_low
    have hs := tendsto_finset_sum (Finset.univ : Finset ι) (fun i _ => tz_add (u2 i) (l2 i))
    simp only [Finset.sum_const_zero] at hs
    exact tz_add (tz_add u1 l1) hs
  obtain ⟨mk, hmk, hAk⟩ := diag hA
  have hE : Tendsto (fun k => A (mk k) k + B (mk k)) atTop (𝓝 0) := tz_add hAk (hB.comp hmk)
  have mHk : ∀ m k, Measurable (Hk m k) := fun m k =>
    D.mh.sub ((D.mh.sub ((D.mF k).const_mul _)).max measurable_const)
  have LHk : ∀ m k, MemLp (Hk m k) 2 (volume : Measure V) := fun m k => by
    refine MemLp.of_le D.Lh (mHk m k).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    show ‖low h (F k) (kap m) x‖ ≤ ‖h x‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (low_nonneg (kap_pos m).le D.nh (D.nF k) x),
      abs_of_nonneg (D.nh x), low_eq_min]
    exact min_le_left _ _
  have LGk : ∀ m k, MemLp (Gk m k) 2 (volume : Measure V) := fun m k => by
    refine MemLp.of_le (D.LF k)
      (continuous_rt.measurable.comp ((D.mF k).prodMk (mHk m k))).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    show ‖rt (F k x, Hk m k x)‖ ≤ ‖F k x‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (rt_nonneg _), abs_of_nonneg (D.nF k x)]
    exact rt_le (cone_k m k x)
  have mHm : ∀ m, Measurable (Hm m) := fun m =>
    D.mh.sub ((D.mh.sub (D.mf.const_mul _)).max measurable_const)
  have LHm : ∀ m, MemLp (Hm m) 2 (volume : Measure V) := fun m => by
    refine MemLp.of_le D.Lh (mHm m).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    show ‖low h f (kap m) x‖ ≤ ‖h x‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (low_nonneg (kap_pos m).le D.nh D.nf x),
      abs_of_nonneg (D.nh x), low_eq_min]
    exact min_le_left _ _
  have mGm : ∀ m, Measurable (Gm m) := fun m =>
    D.mg.add (((D.mf.const_mul _).sub D.mg).max measurable_const)
  have LGm : ∀ m, MemLp (Gm m) 2 (volume : Measure V) := fun m => by
    refine MemLp.of_le (D.Lg.add (D.Lf.const_mul (eps m))) (mGm m).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    show ‖g x + max (eps m * f x - g x) 0‖ ≤ ‖g x + eps m * f x‖
    have h1 : 0 ≤ eps m * f x := mul_nonneg (eps_pos m).le (D.nf x)
    have h2 : max (eps m * f x - g x) 0 ≤ eps m * f x := max_le (by linarith [D.ng x]) h1
    have h3 : 0 ≤ max (eps m * f x - g x) 0 := le_max_right _ _
    have h4 := D.ng x
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ g x + max (eps m * f x - g x) 0),
      abs_of_nonneg (by linarith : 0 ≤ g x + eps m * f x)]
    linarith
  refine ⟨fun k => Gk (mk k) k, fun k => Hk (mk k) k, fun k i => dGk (mk k) k i,
    fun k i => dHk (mk k) k i, fun k => ⟨LGk (mk k) k, LHk (mk k) k⟩,
    fun k i => ⟨(wG (mk k) k i).2.1, (wG (mk k) k i).2.2⟩,
    fun k i => ⟨(wH (mk k) k i).2.1, (wH (mk k) k i).2.2⟩,
    fun k x => rt_nonneg _, fun k x => low_nonneg (kap_pos _).le D.nh (D.nF k) x, fun k x => ?_,
    ?_, ?_, fun i => ?_, fun i => ?_⟩
  · have h1 := sq_rt (cone_k (mk k) k x) (kap_lt_one _).le
    dsimp only at h1
    show F k x ^ 2 = rt (F k x, Hk (mk k) k x) ^ 2 + Hk (mk k) k x ^ 2
    rw [h1]
    ring
  · refine tz_of_le hE fun k => (tri (LGk (mk k) k).1 (LGm (mk k)).1 D.Lg.1).trans (add_le_add ?_ ?_)
    · exact le_add_right (le_add_right le_rfl)
    · exact le_add_right (le_add_right le_rfl)
  · refine tz_of_le hE fun k => (tri (LHk (mk k) k).1 (LHm (mk k)).1 D.Lh.1).trans (add_le_add ?_ ?_)
    · exact le_add_right (le_add_left le_rfl)
    · exact le_add_right (le_add_left le_rfl)
  · refine tz_of_le hE fun k => (tri (wG (mk k) k i).2.1.1 (wGm (mk k) i).2.1 (D.Ldg i).1).trans
      (add_le_add ?_ ?_)
    · have h1 := Finset.single_le_sum (f := fun j => eLpNorm (fun x => dGk (mk k) k j x - dGm (mk k) j x) 2
        volume + eLpNorm (fun x => dHk (mk k) k j x - dHm (mk k) j x) 2 volume) (fun j _ => zero_le)
        (Finset.mem_univ i)
      exact le_add_left ((le_add_right le_rfl).trans h1)
    · have h1 := Finset.single_le_sum (f := fun j => eLpNorm (fun x => dGm (mk k) j x - dg j x) 2
        volume + eLpNorm (fun x => dHm (mk k) j x - dh j x) 2 volume) (fun j _ => zero_le)
        (Finset.mem_univ i)
      exact le_add_left ((le_add_right le_rfl).trans h1)
  · refine tz_of_le hE fun k => (tri (wH (mk k) k i).2.1.1 (wHm (mk k) i).2.1 (D.Ldh i).1).trans
      (add_le_add ?_ ?_)
    · have h1 := Finset.single_le_sum (f := fun j => eLpNorm (fun x => dGk (mk k) k j x - dGm (mk k) j x) 2
        volume + eLpNorm (fun x => dHk (mk k) k j x - dHm (mk k) j x) 2 volume) (fun j _ => zero_le)
        (Finset.mem_univ i)
      exact le_add_left ((le_add_left le_rfl).trans h1)
    · have h1 := Finset.single_le_sum (f := fun j => eLpNorm (fun x => dGm (mk k) j x - dg j x) 2
        volume + eLpNorm (fun x => dHm (mk k) j x - dh j x) 2 volume) (fun j _ => zero_le)
        (Finset.mem_univ i)
      exact le_add_left ((le_add_left le_rfl).trans h1)

end data

end LiebOpen
end

/-! The statement of `mo-311481`, as formalized in the statement file. -/

open MeasureTheory Filter Topology
open scoped ENNReal


noncomputable section

namespace LiebOpen

variable {n : ℕ}

lemma sw_iff {u v : (Fin n → ℝ) → ℝ} {i : Fin n} :
    OMA.S_mo_311481.IsWeakDeriv u i v ↔
      MemLp v 2 (volume : Measure (Fin n → ℝ)) ∧ IsWeakDeriv u v (Pi.single i 1) := by
  unfold OMA.S_mo_311481.IsWeakDeriv IsWeakDeriv
  refine and_congr_right fun _ => forall_congr' fun φ => imp_congr_right fun _ =>
    imp_congr_right fun _ => ?_
  simp only [smul_eq_mul, mul_comm]

lemma exists_rep {u : (Fin n → ℝ) → ℝ} (hu : AEStronglyMeasurable u (volume : Measure (Fin n → ℝ)))
    (h0 : ∀ᵐ x, 0 ≤ u x) :
    ∃ u' : (Fin n → ℝ) → ℝ, Measurable u' ∧ (∀ x, 0 ≤ u' x) ∧ u =ᵐ[volume] u' := by
  refine ⟨fun x => max (hu.mk u x) 0, hu.stronglyMeasurable_mk.measurable.max measurable_const,
    fun x => le_max_right _ _, ?_⟩
  filter_upwards [hu.ae_eq_mk, h0] with x h1 h2
  rw [← h1, max_eq_left h2]

lemma tendsto_congr_sub {u u' : ℕ → (Fin n → ℝ) → ℝ} {v v' : (Fin n → ℝ) → ℝ}
    (hu : ∀ k, u k =ᵐ[volume] u' k) (hv : v =ᵐ[volume] v')
    (h : Tendsto (fun k => eLpNorm (fun x => u k x - v x) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (fun x => u' k x - v' x) 2 volume) atTop (𝓝 0) := by
  refine h.congr fun k => eLpNorm_congr_ae ?_
  filter_upwards [hu k, hv] with x h1 h2
  rw [h1, h2]

end LiebOpen

open LiebOpen in
/-- **mo-311481: yes.** -/
theorem OMA.solution : type_of% @OMA.S_mo_311481.main := by
  intro n hn f g h hf hg hh hf0 hg0 hh0 hsq fSeq hfs0 hconv
  obtain ⟨hcL, hfL, hcLim, hcD⟩ := hconv
  obtain ⟨f', mf', nf', ef⟩ := exists_rep hfL.1 hf0
  obtain ⟨g', mg', ng', eg⟩ := exists_rep hg.1.1 hg0
  obtain ⟨h', mh', nh', eh⟩ := exists_rep hh.1.1 hh0
  choose F mF nF eF using fun k => exists_rep (hcL k).1 (hfs0 k)
  choose dF df hdF hdf hcd using hcD
  choose dg hdg using hg.2
  choose dh hdh using hh.2
  have D : Data (fun i : Fin n => (Pi.single i 1 : Fin n → ℝ)) F f' g' h' (fun k i => dF i k) df dg dh :=
    { mF := mF, mf := mf', mg := mg', mh := mh', nF := nF, nf := nf', ng := ng', nh := nh'
      LF := fun k => (hcL k).ae_eq (eF k)
      Lf := hfL.ae_eq ef
      Lg := hg.1.ae_eq eg
      Lh := hh.1.ae_eq eh
      LdF := fun k i => (sw_iff.1 (hdF i k)).1
      Ldf := fun i => (sw_iff.1 (hdf i)).1
      Ldg := fun i => (sw_iff.1 (hdg i)).1
      Ldh := fun i => (sw_iff.1 (hdh i)).1
      wF := fun k i => (sw_iff.1 (hdF i k)).2.congr (eF k) (ae_eq_refl _)
      wf := fun i => (sw_iff.1 (hdf i)).2.congr ef (ae_eq_refl _)
      wg := fun i => (sw_iff.1 (hdg i)).2.congr eg (ae_eq_refl _)
      wh := fun i => (sw_iff.1 (hdh i)).2.congr eh (ae_eq_refl _)
      sq := by
        filter_upwards [hsq, ef, eg, eh] with x hx h1 h2 h3
        rw [← h1, ← h2, ← h3]
        exact hx
      cL := tendsto_congr_sub eF ef hcLim
      cD := hcd }
  obtain ⟨G, H, dG, dH, hL, hwG, hwH, nG, nH, hid, tG, tH, tdG, tdH⟩ := D.core
  refine ⟨G, H, fun k => Eventually.of_forall (nG k), fun k => Eventually.of_forall (nH k),
    fun k => ?_, ⟨fun k => (hL k).1, hg.1, ?_, fun i => ⟨fun k => dG k i, dg i,
      fun k => sw_iff.2 (hwG k i), hdg i, tdG i⟩⟩,
    ⟨fun k => (hL k).2, hh.1, ?_, fun i => ⟨fun k => dH k i, dh i,
      fun k => sw_iff.2 (hwH k i), hdh i, tdH i⟩⟩⟩
  · filter_upwards [eF k] with x hx
    rw [hx]
    exact hid k x
  · exact tendsto_congr_sub (fun k => ae_eq_refl _) eg.symm tG
  · exact tendsto_congr_sub (fun k => ae_eq_refl _) eh.symm tH
end
