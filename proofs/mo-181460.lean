import OMAStatements.S_mo_181460

-- Problem: Differentiability of Nemytskii operator on Sobolev space
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_181460.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

namespace MO181460

/-- Hoelder exponent `θ = 2 / (n + 2)`. -/
noncomputable def th (n : ℕ) : ℝ≥0 := 2 / ((n : ℝ≥0) + 2)

/-- Sobolev exponent `q = 2 (1 + θ) = 2 (n + 4) / (n + 2)` (the critical exponent in dimension `n + 4`). -/
noncomputable def qq (n : ℕ) : ℝ≥0 := 2 * (1 + th n)

lemma th_pos (n : ℕ) : 0 < th n := by unfold th; positivity

lemma th_le_one (n : ℕ) : th n ≤ 1 := by
  unfold th; rw [div_le_one (by positivity)]; exact le_add_self

lemma qq_pos (n : ℕ) : 0 < qq n := by unfold qq; positivity

/-- `L^p` norm of a tensor product on a product space. -/
lemma eLpNorm_prod_mul {α β : Type*} [MeasureSpace α] [MeasureSpace β]
    [SFinite (volume : Measure α)] [SFinite (volume : Measure β)]
    (F : α → ℝ) (G : β → ℝ) (hF : Measurable F) (hG : Measurable G)
    (p : ℝ≥0∞) (hp0 : p ≠ 0) (hpt : p ≠ ∞) :
    eLpNorm (fun z : α × β => F z.1 * G z.2) p (volume : Measure (α × β))
      = eLpNorm F p volume * eLpNorm G p volume := by
  have hpp : 0 ≤ p.toReal := ENNReal.toReal_nonneg
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt,
    ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  congr 1
  rw [Measure.volume_eq_prod, ← lintegral_prod_mul]
  · refine lintegral_congr fun z => ?_
    rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hpp]
  · exact (hF.enorm.pow_const _).aemeasurable
  · exact (hG.enorm.pow_const _).aemeasurable

/-- Sobolev inequality with a supercritical-free exponent `q > 2`, valid in every dimension
(including `0, 1, 2`), obtained from the Gagliardo-Nirenberg-Sobolev inequality in dimension
`n + 4` applied to `φ ⊗ ψ` with a fixed bump function `ψ` on `ℝ⁴`. -/
lemma sob (n : ℕ) : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 φ →
    HasCompactSupport φ →
    eLpNorm φ (qq n) volume ≤ C * (eLpNorm φ 2 volume + eLpNorm (fderiv ℝ φ) 2 volume) := by
  let ψ0 : ContDiffBump (0 : EuclideanSpace ℝ (Fin 4)) := default
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : EuclideanSpace ℝ (Fin 4) → ℝ, ψ = ψ0 := ⟨_, rfl⟩
  have hψc : ContDiff ℝ 1 ψ := hψdef ▸ ψ0.contDiff
  have hψs : HasCompactSupport ψ := hψdef ▸ ψ0.hasCompactSupport
  have hψ1 : ψ 0 = 1 := by
    rw [hψdef]; exact ψ0.one_of_mem_closedBall (Metric.mem_closedBall_self ψ0.rIn_pos.le)
  have hq0 : ((qq n : ℝ≥0) : ℝ≥0∞) ≠ 0 := by
    simpa using (qq_pos n).ne'
  set e := eLpNorm ψ (qq n) volume with he
  set a := eLpNorm (fderiv ℝ ψ) 2 volume with ha
  set b := eLpNorm ψ 2 volume with hb
  have he_top : e ≠ ∞ := (hψc.continuous.memLp_of_hasCompactSupport hψs).eLpNorm_ne_top
  have ha_top : a ≠ ∞ :=
    ((hψc.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hψs.fderiv (𝕜 := ℝ))).eLpNorm_ne_top
  have hb_top : b ≠ ∞ := (hψc.continuous.memLp_of_hasCompactSupport hψs).eLpNorm_ne_top
  have he0 : e ≠ 0 := by
    intro h
    rw [he, eLpNorm_eq_zero_iff hψc.continuous.aestronglyMeasurable hq0] at h
    have h2 := (Continuous.ae_eq_iff_eq volume hψc.continuous continuous_zero).1 h
    rw [h2] at hψ1
    simp at hψ1
  have hHaar : (volume : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 4))).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  obtain ⟨C0, hC0⟩ : ∃ C0 : ℝ≥0, ∀ u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 4) → ℝ,
      ContDiff ℝ 1 u → HasCompactSupport u →
      eLpNorm u (qq n) volume ≤ C0 * eLpNorm (fderiv ℝ u) ((2 : ℝ≥0) : ℝ≥0∞) volume :=
    ⟨_, fun u hu h2u => eLpNorm_le_eLpNorm_fderiv_of_eq (μ := volume) (p := 2) (p' := qq n)
      hu h2u (by norm_num) (by simp)
      (by
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        simp only [Module.finrank_prod, finrank_euclideanSpace, Fintype.card_fin]
        unfold qq th
        push_cast
        field_simp
        ring)⟩
  rw [ENNReal.coe_ofNat] at hC0
  refine ⟨C0 * (a + b) / e, ?_, fun φ hφ hφs => ?_⟩
  · exact (ENNReal.div_lt_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.add_ne_top.2 ⟨ha_top, hb_top⟩)) he0).ne
  set U : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 4) → ℝ := fun z => φ z.1 * ψ z.2
    with hU
  have hUc : ContDiff ℝ 1 U := (hφ.comp contDiff_fst).mul (hψc.comp contDiff_snd)
  have hUs : HasCompactSupport U := by
    refine HasCompactSupport.intro (hφs.isCompact.prod hψs.isCompact) fun z hz => ?_
    simp only [Set.mem_prod, not_and_or] at hz
    rcases hz with hz | hz
    · simp [hU, image_eq_zero_of_notMem_tsupport hz]
    · simp [hU, image_eq_zero_of_notMem_tsupport hz]
  have h1 := hC0 U hUc hUs
  have hUq : eLpNorm U (qq n) volume = eLpNorm φ (qq n) volume * e :=
    eLpNorm_prod_mul _ _ hφ.continuous.measurable hψc.continuous.measurable _ hq0
      ENNReal.coe_ne_top
  have hder : ∀ z, ‖fderiv ℝ U z‖ ≤
      ‖φ z.1‖ * ‖fderiv ℝ ψ z.2‖ + ‖fderiv ℝ φ z.1‖ * ‖ψ z.2‖ := by
    intro z
    have d1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 4) => φ z.1)
        ((fderiv ℝ φ z.1).comp (ContinuousLinearMap.fst ℝ _ _)) z :=
      ((hφ.differentiable (by simp)).differentiableAt.hasFDerivAt).comp z hasFDerivAt_fst
    have d2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 4) => ψ z.2)
        ((fderiv ℝ ψ z.2).comp (ContinuousLinearMap.snd ℝ _ _)) z :=
      ((hψc.differentiable (by simp)).differentiableAt.hasFDerivAt).comp z hasFDerivAt_snd
    have d3 := d1.mul d2
    have d4 := d3.fderiv
    rw [hU]
    change ‖fderiv ℝ ((fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 4) => φ z.1)
      * fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 4) => ψ z.2) z‖ ≤ _
    rw [d4]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    have e1 := (ContinuousLinearMap.opNorm_comp_le (fderiv ℝ φ z.1)
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin 4)))).trans
      (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ _ _))
    have e2 := (ContinuousLinearMap.opNorm_comp_le (fderiv ℝ ψ z.2)
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin 4)))).trans
      (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ℝ _ _))
    refine add_le_add (mul_le_mul_of_nonneg_left e2 (norm_nonneg _)) ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right e1 (norm_nonneg _)
  set s := eLpNorm φ 2 volume with hs
  set t := eLpNorm (fderiv ℝ φ) 2 volume with ht
  have hfφ : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  have hfψ : Continuous (fderiv ℝ ψ) := hψc.continuous_fderiv (by simp)
  have hD : eLpNorm (fderiv ℝ U) 2 volume ≤ s * a + t * b := by
    calc eLpNorm (fderiv ℝ U) 2 volume
        ≤ eLpNorm (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 4) =>
            ‖φ z.1‖ * ‖fderiv ℝ ψ z.2‖ + ‖fderiv ℝ φ z.1‖ * ‖ψ z.2‖) 2 volume :=
          eLpNorm_mono_real hder
      _ ≤ eLpNorm (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 4) =>
            ‖φ z.1‖ * ‖fderiv ℝ ψ z.2‖) 2 volume
          + eLpNorm (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 4) =>
            ‖fderiv ℝ φ z.1‖ * ‖ψ z.2‖) 2 volume :=
          eLpNorm_add_le
            (((hφ.continuous.norm.comp continuous_fst).mul
              (hfψ.norm.comp continuous_snd)).aestronglyMeasurable)
            (((hfφ.norm.comp continuous_fst).mul
              (hψc.continuous.norm.comp continuous_snd)).aestronglyMeasurable) (by norm_num)
      _ = s * a + t * b := by
          rw [eLpNorm_prod_mul (fun x => ‖φ x‖) (fun y => ‖fderiv ℝ ψ y‖)
              hφ.continuous.norm.measurable hfψ.norm.measurable 2 (by norm_num) (by norm_num),
            eLpNorm_prod_mul (fun x => ‖fderiv ℝ φ x‖) (fun y => ‖ψ y‖)
              hfφ.norm.measurable hψc.continuous.norm.measurable 2 (by norm_num) (by norm_num),
            eLpNorm_norm, eLpNorm_norm, eLpNorm_norm, eLpNorm_norm]
  rw [hUq] at h1
  have h2 : eLpNorm φ (qq n) volume * e ≤ C0 * (a + b) * (s + t) := by
    refine h1.trans ?_
    rw [mul_assoc]
    gcongr
    refine hD.trans ?_
    have : (a + b) * (s + t) = s * a + t * b + (a * t + b * s) := by ring
    rw [this]
    exact le_self_add
  have h3 := (ENNReal.le_div_iff_mul_le (Or.inl he0) (Or.inl he_top)).2 h2
  refine h3.trans (le_of_eq ?_)
  rw [div_eq_mul_inv, div_eq_mul_inv]
  ring

lemma grad_add {n : ℕ} {φ ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : Differentiable ℝ φ)
    (hψ : Differentiable ℝ ψ) (z : EuclideanSpace ℝ (Fin n)) :
    gradient (φ + ψ) z = gradient φ z + gradient ψ z := by
  have h : fderiv ℝ (φ + ψ) z = fderiv ℝ φ z + fderiv ℝ ψ z :=
    ((hφ z).hasFDerivAt.add (hψ z).hasFDerivAt).fderiv
  unfold gradient
  rw [h, map_add]

lemma grad_smul {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : Differentiable ℝ φ)
    (c : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    gradient (c • φ) z = c • gradient φ z := by
  have h : fderiv ℝ (c • φ) z = c • fderiv ℝ φ z :=
    ((hφ z).hasFDerivAt.const_smul c).fderiv
  unfold gradient
  rw [h, map_smul]

open OMA.S_mo_181460 in
lemma span_sub (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    ((Submodule.span ℝ (testPairs Ω) : Set _)) ⊆ testPairs Ω := by
  intro p hp
  induction hp using Submodule.span_induction with
  | mem x h => exact h
  | zero =>
    refine ⟨0, contDiff_const, HasCompactSupport.zero, ?_, ?_, ?_⟩
    · simp [tsupport]
    · exact Lp.coeFn_zero _ _ _
    · filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin n)) 2
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω)] with z hz
      change ((0 : Lp (EuclideanSpace ℝ (Fin n)) 2 _) : _ → _) z = _
      rw [hz]
      simp [gradient]
  | add x y _ _ hx hy =>
    obtain ⟨φ, hφ, hφs, hφΩ, h1, h2⟩ := hx
    obtain ⟨ψ, hψ, hψs, hψΩ, h1', h2'⟩ := hy
    have dφ : Differentiable ℝ φ := hφ.differentiable (by simp)
    have dψ : Differentiable ℝ ψ := hψ.differentiable (by simp)
    refine ⟨φ + ψ, hφ.add hψ, hφs.add hψs, ?_, ?_, ?_⟩
    · refine (closure_mono (Function.support_add φ ψ)).trans ?_
      rw [closure_union]
      exact Set.union_subset hφΩ hψΩ
    · filter_upwards [Lp.coeFn_add x.1 y.1, h1, h1'] with z hz a b
      change ((x.1 + y.1 : Lp ℝ 2 _) : _ → ℝ) z = φ z + ψ z
      rw [hz, Pi.add_apply, a, b]
    · filter_upwards [Lp.coeFn_add x.2 y.2, h2, h2'] with z hz a b
      change ((x.2 + y.2 : Lp (EuclideanSpace ℝ (Fin n)) 2 _) : _ → _) z = gradient (φ + ψ) z
      rw [hz, Pi.add_apply, a, b, grad_add dφ dψ]
  | smul c x _ hx =>
    obtain ⟨φ, hφ, hφs, hφΩ, h1, h2⟩ := hx
    have dφ : Differentiable ℝ φ := hφ.differentiable (by simp)
    refine ⟨c • φ, contDiff_const.smul hφ, ?_, ?_, ?_, ?_⟩
    · exact HasCompactSupport.intro hφs.isCompact fun z hz => by
        simp [image_eq_zero_of_notMem_tsupport hz]
    · refine (closure_mono (fun z hz => ?_)).trans hφΩ
      intro h0
      exact hz (by simp [h0])
    · filter_upwards [Lp.coeFn_smul c x.1, h1] with z hz a
      change ((c • x.1 : Lp ℝ 2 _) : _ → ℝ) z = c • φ z
      rw [hz, Pi.smul_apply, a]
    · filter_upwards [Lp.coeFn_smul c x.2, h2] with z hz a
      change ((c • x.2 : Lp (EuclideanSpace ℝ (Fin n)) 2 _) : _ → _) z = gradient (c • φ) z
      rw [hz, Pi.smul_apply, a, grad_smul dφ]

set_option maxHeartbeats 1600000 in
open OMA.S_mo_181460 in
lemma testPairs_bound (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ p ∈ testPairs Ω,
      eLpNorm p.1 (qq n) ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω)
        ≤ C * ENNReal.ofReal ‖p‖ := by
  obtain ⟨C, hC, h⟩ := sob n
  refine ⟨C * 2, ENNReal.mul_ne_top hC (by norm_num), ?_⟩
  rintro p ⟨φ, hφ, hφs, hφΩ, h1, h2⟩
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hs1 : Function.support φ ⊆ Ω := (subset_tsupport φ).trans hφΩ
  have hs2 : Function.support (fderiv ℝ φ) ⊆ Ω := (support_fderiv_subset ℝ).trans hφΩ
  have hs3 : Function.support (fun x => ‖fderiv ℝ φ x‖) ⊆ Ω := fun x hx => hs2 (by
    rw [Function.mem_support] at hx ⊢
    exact fun h0 => hx (by rw [h0, norm_zero]))
  have n1 : eLpNorm p.1 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω)
      = ENNReal.ofReal ‖p.1‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  have n2 : eLpNorm p.2 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω)
      = ENNReal.ofReal ‖p.2‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  calc eLpNorm p.1 (qq n) ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω)
      = eLpNorm φ (qq n) ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω) :=
        eLpNorm_congr_ae h1
    _ ≤ eLpNorm φ (qq n) volume := eLpNorm_mono_measure _ Measure.restrict_le_self
    _ ≤ C * (eLpNorm φ 2 volume + eLpNorm (fderiv ℝ φ) 2 volume) := h φ hφ1 hφs
    _ = C * (eLpNorm φ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω)
          + eLpNorm (fderiv ℝ φ) 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω)) := by
        have r1 : eLpNorm φ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω)
            = eLpNorm φ 2 volume := eLpNorm_restrict_eq_of_support_subset hs1
        have r2 : eLpNorm (fderiv ℝ φ) 2
            ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω)
            = eLpNorm (fderiv ℝ φ) 2 volume := by
          rw [← eLpNorm_norm (fderiv ℝ φ), eLpNorm_restrict_eq_of_support_subset hs3,
            eLpNorm_norm]
        rw [r1, r2]
    _ = C * (eLpNorm p.1 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω)
          + eLpNorm p.2 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω)) := by
        congr 2
        · exact (eLpNorm_congr_ae h1).symm
        · refine eLpNorm_congr_norm_ae ?_
          filter_upwards [h2] with x hx
          rw [hx]
          simp [gradient]
    _ ≤ C * (ENNReal.ofReal ‖p‖ + ENNReal.ofReal ‖p‖) := by
        rw [n1, n2]
        gcongr
        · exact norm_fst_le p
        · exact norm_snd_le p
    _ = C * 2 * ENNReal.ofReal ‖p‖ := by ring

open OMA.S_mo_181460 in
/-- Sobolev inequality on `H₀¹(Ω)`. -/
lemma sobV (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v ∈ (Submodule.span ℝ (testPairs Ω)).topologicalClosure,
      eLpNorm v.1 (qq n) ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω)
        ≤ ENNReal.ofReal (C * ‖v‖) := by
  obtain ⟨C, hC, h⟩ := testPairs_bound n Ω
  refine ⟨C.toReal, ENNReal.toReal_nonneg, fun v hv => ?_⟩
  have hv' : v ∈ closure (Submodule.span ℝ (testPairs Ω) : Set _) := hv
  obtain ⟨p, hp, hlim⟩ := mem_closure_iff_seq_limit.1 hv'
  have h1 : Tendsto (fun k => (p k).1) atTop (𝓝 v.1) := (continuous_fst.tendsto v).comp hlim
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp h1).exists_seq_tendsto_ae
  have hF := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := ((qq n : ℝ≥0) : ℝ≥0∞))
    (f := fun k => ((p (ns k)).1 : EuclideanSpace ℝ (Fin n) → ℝ))
    (fun k => Lp.aestronglyMeasurable _) (v.1) hae
  refine hF.trans ?_
  have hT : Tendsto (fun k => C * ENNReal.ofReal ‖p (ns k)‖) atTop
      (𝓝 (C * ENNReal.ofReal ‖v‖)) :=
    ENNReal.Tendsto.const_mul ((ENNReal.continuous_ofReal.tendsto _).comp
      ((continuous_norm.tendsto v).comp (hlim.comp hns.tendsto_atTop))) (Or.inr hC)
  calc liminf (fun k => eLpNorm ((p (ns k)).1 : EuclideanSpace ℝ (Fin n) → ℝ) (qq n)
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω)) atTop
      ≤ liminf (fun k => C * ENNReal.ofReal ‖p (ns k)‖) atTop :=
        liminf_le_liminf (Eventually.of_forall fun k => h _ (span_sub n Ω (hp (ns k))))
    _ = C * ENNReal.ofReal ‖v‖ := hT.liminf_eq
    _ = ENNReal.ofReal (C.toReal * ‖v‖) := by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hC]

/-- Multiplication by a bounded measurable function as a bounded operator on `L²`. -/
lemma mulExists {α : Type*} [MeasurableSpace α] (μ : Measure α) (c : α → ℝ)
    (hc : AEStronglyMeasurable c μ) (M : ℝ) (hM : ∀ x, |c x| ≤ M) :
    ∃ T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ, ∀ f : Lp ℝ 2 μ,
      (T f : α → ℝ) =ᵐ[μ] fun x => c x * f x := by
  have hmem : ∀ f : Lp ℝ 2 μ, MemLp (fun x => c x * f x) 2 μ := fun f =>
    (Lp.memLp f).of_le_mul (hc.mul (Lp.aestronglyMeasurable f)) (Eventually.of_forall fun x => by
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _))
  let T0 : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ :=
    { toFun := fun f => (hmem f).toLp _
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [(hmem (f + g)).coeFn_toLp, (hmem f).coeFn_toLp, (hmem g).coeFn_toLp,
          Lp.coeFn_add f g, Lp.coeFn_add ((hmem f).toLp _) ((hmem g).toLp _)]
          with x h1 h2 h3 h4 h5
        rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply, mul_add]
      map_smul' := fun a f => by
        apply Lp.ext
        filter_upwards [(hmem (a • f)).coeFn_toLp, (hmem f).coeFn_toLp, Lp.coeFn_smul a f,
          Lp.coeFn_smul a ((hmem f).toLp _)] with x h1 h2 h3 h4
        simp only [RingHom.id_apply]
        rw [h1, h4, Pi.smul_apply, h2, h3, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        ring }
  refine ⟨T0.mkContinuous M fun f => ?_, fun f => (hmem f).coeFn_toLp⟩
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [(hmem f).coeFn_toLp] with x hx
  change ‖((hmem f).toLp _ : α → ℝ) x‖ ≤ _
  rw [hx, norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)

/-- Hoelder: `‖ |a|^θ |b| ‖₂ ≤ ‖a‖_q^θ ‖b‖_q` with `q = 2 (1 + θ)`. -/
lemma holder_bound {α : Type*} [MeasurableSpace α] (μ : Measure α) (n : ℕ) (a b : α → ℝ)
    (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ) :
    eLpNorm (fun x => ‖a x‖ ^ (th n : ℝ) * ‖b x‖) 2 μ
      ≤ eLpNorm a (qq n) μ ^ (th n : ℝ) * eLpNorm b (qq n) μ := by
  have hth := th_pos n
  have hq := qq_pos n
  have : ENNReal.HolderTriple ((qq n / th n : ℝ≥0) : ℝ≥0∞) ((qq n : ℝ≥0) : ℝ≥0∞) 2 := ⟨by
    rw [← ENNReal.coe_inv (by positivity), ← ENNReal.coe_inv hq.ne', ← ENNReal.coe_add,
      show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) from rfl, ← ENNReal.coe_inv two_ne_zero,
      ENNReal.coe_inj]
    unfold qq
    field_simp
    ring⟩
  have h := eLpNorm_smul_le_mul_eLpNorm (p := ((qq n / th n : ℝ≥0) : ℝ≥0∞))
    (q := ((qq n : ℝ≥0) : ℝ≥0∞)) (r := 2) (μ := μ) (f := fun x => ‖b x‖)
    (φ := fun x => ‖a x‖ ^ (th n : ℝ)) hb.norm
    (ha.norm.aemeasurable.pow_const _).aestronglyMeasurable
  rw [eLpNorm_norm_rpow a (by exact_mod_cast hth), eLpNorm_norm] at h
  have e : ((qq n / th n : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (th n : ℝ) = ((qq n : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.ofReal_coe_nnreal, ← ENNReal.coe_mul, div_mul_cancel₀ _ hth.ne']
  rw [e] at h
  exact h

/-- Pointwise bounds for `g` with `g'` bounded and Lipschitz. -/
lemma g_bounds (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g) (M : ℝ) (hM : ∀ x, |deriv g x| ≤ M)
    (K : ℝ≥0) (hK : LipschitzWith K (deriv g)) (θ : ℝ) (h0 : 0 < θ) (h1 : θ ≤ 1) :
    ∃ D : ℝ, 0 ≤ D ∧ (∀ a b, |deriv g a - deriv g b| ≤ D * |a - b| ^ θ) ∧
      (∀ a b, |g (a + b) - g a - deriv g a * b| ≤ D * |b| ^ θ * |b|) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hK0 : (0 : ℝ) ≤ K := K.coe_nonneg
  have hD0 : (0 : ℝ) ≤ max (K : ℝ) (2 * M) := le_max_of_le_left hK0
  have first : ∀ a b, |deriv g a - deriv g b| ≤ max (K : ℝ) (2 * M) * |a - b| ^ θ := by
    intro a b
    have hd : (0 : ℝ) ≤ |a - b| := abs_nonneg _
    rcases le_total |a - b| 1 with hle | hge
    · have k1 : |deriv g a - deriv g b| ≤ K * |a - b| := by
        have := hK.dist_le_mul a b
        rwa [Real.dist_eq, Real.dist_eq] at this
      have k2 : |a - b| ≤ |a - b| ^ θ := by
        have := Real.rpow_le_rpow_of_exponent_ge' hd hle h0.le h1
        rwa [Real.rpow_one] at this
      calc |deriv g a - deriv g b| ≤ K * |a - b| := k1
        _ ≤ K * |a - b| ^ θ := mul_le_mul_of_nonneg_left k2 hK0
        _ ≤ max (K : ℝ) (2 * M) * |a - b| ^ θ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hd _)
    · have k1 : |deriv g a - deriv g b| ≤ 2 * M := by
        have := abs_sub (deriv g a) (deriv g b)
        linarith [hM a, hM b]
      have k2 : (1 : ℝ) ≤ |a - b| ^ θ := Real.one_le_rpow hge h0.le
      calc |deriv g a - deriv g b| ≤ 2 * M := k1
        _ ≤ max (K : ℝ) (2 * M) := le_max_right _ _
        _ ≤ max (K : ℝ) (2 * M) * |a - b| ^ θ := le_mul_of_one_le_right hD0 k2
  refine ⟨max (K : ℝ) (2 * M), hD0, first, fun a b => ?_⟩
  have hdiff : Differentiable ℝ g := hg.differentiable (by simp)
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x => g x - x * deriv g a) (f' := fun x => deriv g x - deriv g a)
    (s := Set.uIcc a (a + b)) (x := a) (y := a + b) (C := max (K : ℝ) (2 * M) * |b| ^ θ)
    (fun x _ => ((hdiff x).hasDerivAt.sub (hasDerivAt_mul_const (deriv g a))).hasDerivWithinAt)
    (fun x hx => by
      rw [Real.norm_eq_abs]
      refine (first x a).trans (mul_le_mul_of_nonneg_left ?_ hD0)
      have := Set.abs_sub_left_of_mem_uIcc hx
      rw [add_sub_cancel_left] at this
      exact Real.rpow_le_rpow (abs_nonneg _) this h0.le)
    (convex_uIcc a (a + b)) Set.left_mem_uIcc Set.right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left] at key
  have e : g (a + b) - g a - deriv g a * b
      = g (a + b) - (a + b) * deriv g a - (g a - a * deriv g a) := by ring
  rw [e]
  exact key

lemma ofReal_split (D A B θ : ℝ) (hD : 0 ≤ D) (hA : 0 ≤ A) (hθ : 0 ≤ θ) :
    ENNReal.ofReal (D * A ^ θ * B)
      = ENNReal.ofReal D * (ENNReal.ofReal A ^ θ * ENNReal.ofReal B) := by
  rw [ENNReal.ofReal_mul (mul_nonneg hD (Real.rpow_nonneg hA _)), ENNReal.ofReal_mul hD,
    ENNReal.ofReal_rpow_of_nonneg hA hθ, mul_assoc]

end MO181460

set_option maxHeartbeats 3200000 in
open MO181460 in
theorem OMA.solution : type_of% @OMA.S_mo_181460.main := by
  intro n Ω hΩ hΩb g hg0 hg V hV N hN
  obtain ⟨hgc, -, ⟨M, hM⟩, K, hK⟩ := hg
  subst hV
  obtain ⟨CS, hCS0, hCS⟩ := sobV n Ω
  have hθ : (0 : ℝ) < (th n : ℝ) := by exact_mod_cast th_pos n
  have hθ1 : ((th n : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast th_le_one n
  obtain ⟨D, hD0, hD1, hD2⟩ := g_bounds g hgc M hM K hK (th n) hθ hθ1
  have hdc : Continuous (deriv g) := hgc.continuous_deriv (by simp)
  have hT := fun v : (Submodule.span ℝ (OMA.S_mo_181460.testPairs Ω)).topologicalClosure =>
    mulExists ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω)
      (fun x => deriv g ((v.1.1 : EuclideanSpace ℝ (Fin n) → ℝ) x))
      (hdc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)) M (fun x => hM _)
  choose T hTs using hT
  let P : (Submodule.span ℝ (OMA.S_mo_181460.testPairs Ω)).topologicalClosure →L[ℝ]
      Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω) :=
    (ContinuousLinearMap.fst ℝ _ _).comp (Submodule.subtypeL _)
  let L : (Submodule.span ℝ (OMA.S_mo_181460.testPairs Ω)).topologicalClosure →
      ((Submodule.span ℝ (OMA.S_mo_181460.testPairs Ω)).topologicalClosure →L[ℝ]
        Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω)) :=
    fun v => (T v).comp P
  have hL : ∀ v h, (L v h : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω]
      fun x => deriv g ((v.1.1 : EuclideanSpace ℝ (Fin n) → ℝ) x)
        * (h.1.1 : EuclideanSpace ℝ (Fin n) → ℝ) x := fun v h => hTs v (P h)
  have key : ∀ (F : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω))
      (u w : (Submodule.span ℝ (OMA.S_mo_181460.testPairs Ω)).topologicalClosure),
      (∀ᵐ x ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω),
        |F x| ≤ D * |(u.1.1 : EuclideanSpace ℝ (Fin n) → ℝ) x| ^ (th n : ℝ)
          * |(w.1.1 : EuclideanSpace ℝ (Fin n) → ℝ) x|) →
      ‖F‖ ≤ D * (CS * ‖u‖) ^ (th n : ℝ) * (CS * ‖w‖) := by
    intro F u w h
    have h1 : eLpNorm F 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω)
        ≤ ENNReal.ofReal D * eLpNorm (fun x => ‖(u.1.1 : EuclideanSpace ℝ (Fin n) → ℝ) x‖
          ^ (th n : ℝ) * ‖(w.1.1 : EuclideanSpace ℝ (Fin n) → ℝ) x‖) 2
          ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω) := by
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ 2
      filter_upwards [h] with x hx
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs,
        Real.norm_eq_abs, ← mul_assoc]
      exact hx
    have h2 := holder_bound ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω) n _ _
      (Lp.aestronglyMeasurable u.1.1) (Lp.aestronglyMeasurable w.1.1)
    have hu0 : 0 ≤ CS * ‖u‖ := mul_nonneg hCS0 (norm_nonneg _)
    have hw0 : 0 ≤ CS * ‖w‖ := mul_nonneg hCS0 (norm_nonneg _)
    have h3 : eLpNorm F 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω)
        ≤ ENNReal.ofReal (D * (CS * ‖u‖) ^ (th n : ℝ) * (CS * ‖w‖)) := by
      have hu' : eLpNorm (u.1.1 : EuclideanSpace ℝ (Fin n) → ℝ) (qq n)
          ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω)
          ≤ ENNReal.ofReal (CS * ‖u‖) := hCS u.1 u.2
      have hw' : eLpNorm (w.1.1 : EuclideanSpace ℝ (Fin n) → ℝ) (qq n)
          ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω)
          ≤ ENNReal.ofReal (CS * ‖w‖) := hCS w.1 w.2
      rw [ofReal_split _ _ _ _ hD0 hu0 hθ.le]
      refine h1.trans (mul_le_mul_right (h2.trans
        (mul_le_mul' (ENNReal.rpow_le_rpow hu' hθ.le) hw')) _)
    have hF : ‖F‖ = (eLpNorm F 2
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω)).toReal := Lp.norm_def F
    rw [hF]
    exact ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg (mul_nonneg hD0 (Real.rpow_nonneg hu0 _)) hw0) h3
  have hder : ∀ v, HasFDerivAt N (L v) v := by
    intro v
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    have hb : ∀ h, ‖N (v + h) - N v - L v h‖
        ≤ D * (CS * ‖h‖) ^ (th n : ℝ) * (CS * ‖h‖) := by
      intro h
      apply key _ h h
      filter_upwards [Lp.coeFn_sub (N (v + h) - N v) (L v h), Lp.coeFn_sub (N (v + h)) (N v),
        hN (v + h), hN v, hL v h, Lp.coeFn_add v.1.1 h.1.1] with x e1 e2 e3 e4 e5 e6
      have e6' : ((v + h).1.1 : EuclideanSpace ℝ (Fin n) → ℝ) x
          = (v.1.1 : EuclideanSpace ℝ (Fin n) → ℝ) x
            + (h.1.1 : EuclideanSpace ℝ (Fin n) → ℝ) x := e6
      rw [e1, Pi.sub_apply, e2, Pi.sub_apply, e3, e4, e5, e6']
      exact hD2 _ _
    have ht : Tendsto (fun h : (Submodule.span ℝ
        (OMA.S_mo_181460.testPairs Ω)).topologicalClosure =>
        D * (CS * ‖h‖) ^ (th n : ℝ) * CS) (𝓝 0) (𝓝 0) := by
      have hc' : Continuous (fun h : (Submodule.span ℝ
          (OMA.S_mo_181460.testPairs Ω)).topologicalClosure =>
          D * (CS * ‖h‖) ^ (th n : ℝ) * CS) :=
        (continuous_const.mul ((continuous_const.mul continuous_norm).rpow_const
          (fun _ => Or.inr hθ.le))).mul continuous_const
      have := hc'.tendsto 0
      simpa [Real.zero_rpow hθ.ne'] using this
    filter_upwards [ht.eventually (gt_mem_nhds hc)] with h hh
    calc ‖N (v + h) - N v - L v h‖ ≤ D * (CS * ‖h‖) ^ (th n : ℝ) * (CS * ‖h‖) := hb h
      _ = (D * (CS * ‖h‖) ^ (th n : ℝ) * CS) * ‖h‖ := by ring
      _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hh.le (norm_nonneg _)
  have hcont : Continuous L := by
    have hb : ∀ v w, ‖L v - L w‖ ≤ D * (CS * ‖v - w‖) ^ (th n : ℝ) * CS := by
      intro v w
      refine ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (mul_nonneg hD0 (Real.rpow_nonneg (mul_nonneg hCS0 (norm_nonneg _)) _))
          hCS0) fun h => ?_
      have hk := key ((L v - L w) h) (v - w) h (by
        filter_upwards [Lp.coeFn_sub (L v h) (L w h), hL v h, hL w h,
          Lp.coeFn_sub v.1.1 w.1.1] with x e1 e2 e3 e4
        have e4' : ((v - w).1.1 : EuclideanSpace ℝ (Fin n) → ℝ) x
            = (v.1.1 : EuclideanSpace ℝ (Fin n) → ℝ) x
              - (w.1.1 : EuclideanSpace ℝ (Fin n) → ℝ) x := e4
        rw [sub_apply, e1, Pi.sub_apply, e2, e3, ← sub_mul, abs_mul, e4']
        exact mul_le_mul_of_nonneg_right (hD1 _ _) (abs_nonneg _))
      rw [← mul_assoc] at hk
      exact hk
    rw [continuous_iff_continuousAt]
    intro w
    refine (tendsto_iff_norm_sub_tendsto_zero (f := L) (a := 𝓝 w) (b := L w)).2 ?_
    have ht : Tendsto (fun v : (Submodule.span ℝ
        (OMA.S_mo_181460.testPairs Ω)).topologicalClosure =>
        D * (CS * ‖v - w‖) ^ (th n : ℝ) * CS) (𝓝 w) (𝓝 0) := by
      have hc' : Continuous (fun v : (Submodule.span ℝ
          (OMA.S_mo_181460.testPairs Ω)).topologicalClosure =>
          D * (CS * ‖v - w‖) ^ (th n : ℝ) * CS) :=
        (continuous_const.mul ((continuous_const.mul
          (continuous_id.sub continuous_const).norm).rpow_const
          (fun _ => Or.inr hθ.le))).mul continuous_const
      have := hc'.tendsto w
      simpa [Real.zero_rpow hθ.ne'] using this
    exact squeeze_zero (fun v => norm_nonneg (L v - L w)) (fun v => hb v w) ht
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun v => (hder v).differentiableAt, ?_⟩
  have hfd : fderiv ℝ N = L := funext fun v => (hder v).fderiv
  rw [hfd]
  exact hcont
