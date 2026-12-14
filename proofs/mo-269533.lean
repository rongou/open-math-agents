import OMAStatements.S_mo_269533

open OMA.S_mo_269533
open Filter MeasureTheory TopologicalSpace Set
open scoped Topology ENNReal BoundedContinuousFunction

namespace OMA.P_mo_269533

theorem perfect {Y : Type*} [TopologicalSpace Y] [RegularSpace Y]
    [HereditarilyLindelofSpace Y] : PerfectlyNormalSpace Y := by
  classical
  refine { toNormalSpace := inferInstance, closed_gdelta := ?_ }
  intro F hF
  let I := {U : Set Y // IsOpen U ∧ closure U ⊆ Fᶜ}
  letI : Nonempty I := ⟨⟨∅, isOpen_empty, by simp⟩⟩
  obtain ⟨k, hk⟩ := eq_open_union_nat (fun i : I => i.1) (fun i => i.2.1)
  have h : (⋃ i : I, i.1) = Fᶜ := by
    apply Subset.antisymm
    · exact iUnion_subset fun i => subset_closure.trans i.2.2
    · intro x hx
      obtain ⟨U, hU, hsub⟩ := (hasBasis_opens_closure x).mem_iff.mp
        (hF.isOpen_compl.mem_nhds hx)
      exact mem_iUnion.mpr ⟨⟨U, hU.2, hsub⟩, hU.1⟩
  refine isGδ_iff_eq_iInter_nat.mpr ⟨fun n => (closure (k n).1)ᶜ,
    fun n => isClosed_closure.isOpen_compl, ?_⟩
  ext x
  simp only [mem_iInter, mem_compl_iff]
  constructor
  · intro hx n hn
    exact (k n).2.2 hn hx
  · intro hx
    by_contra hn
    have hm : x ∈ ⋃ n, (k n).1 := by rw [hk, h]; exact hn
    obtain ⟨n, hn⟩ := mem_iUnion.mp hm
    exact hx n (subset_closure hn)

theorem limit_bound {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [PerfectlyNormalSpace Y] {μ : ℕ → ProbabilityMeasure Y} {ν : ProbabilityMeasure Y}
    (ht : Tendsto μ atTop (𝓝 ν)) {K : Set Y} (hK : IsClosed K)
    {d : ℝ} (hd : 0 < d) (hm : ∀ n, ((μ n : Measure Y) Kᶜ).toReal ≤ d) :
    (ν : Measure Y).real Kᶜ ≤ d := by
  obtain ⟨f, hf, -⟩ := perfectlyNormalSpace_iff_forall_isClosed_preimage_zero.mp
    (inferInstance : PerfectlyNormalSpace Y) K hK
  have ht' := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μ ν ht f.continuous
  have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht'
    (isClosed_singleton (x := (0 : ℝ))).isOpen_compl
  simp only [ProbabilityMeasure.map_apply' _ f.continuous.measurable.aemeasurable
    (isClosed_singleton (x := (0 : ℝ))).isOpen_compl.measurableSet, preimage_compl, ← hf] at h
  apply ENNReal.toReal_le_of_le_ofReal hd.le
  refine h.trans (liminf_le_of_le (by isBoundedDefault) ?_)
  intro b hb
  obtain ⟨n, hn⟩ := hb.exists
  have hh := ENNReal.ofReal_le_ofReal (hm n)
  rw [ENNReal.ofReal_toReal (by finiteness)] at hh
  exact hn.trans hh

theorem extension {Y : Type*} [TopologicalSpace Y] [T2Space Y] [NormalSpace Y]
    {K : Set Y} (hK : IsCompact K) [MetrizableSpace K]
    {f : Y → ℝ} (hf : SeqContinuous f) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x, |f x| ≤ C) :
    ∃ g : Y →ᵇ ℝ, (∀ x, |g x| ≤ C) ∧ EqOn g f K := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hc : Continuous (fun x : K => f x) := SeqContinuous.continuous
    (fun u x hu => hf (continuous_subtype_val.continuousAt.tendsto.comp hu))
  let ff : K →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨_, hc⟩
  obtain ⟨g, hg, he⟩ := BoundedContinuousFunction.exists_norm_eq_domRestrict_eq_of_closed ff hK.isClosed
  refine ⟨g, fun x => ?_, fun x hx => ?_⟩
  · rw [← Real.norm_eq_abs]
    exact (g.norm_coe_le_norm x).trans (hg ▸ (BoundedContinuousFunction.norm_le hC).2
      (fun x => hb x))
  · exact congrArg (fun h : K →ᵇ ℝ => h ⟨x, hx⟩) he

theorem integrable_of_approx {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (ρ : ProbabilityMeasure Y) {f : Y → ℝ} {C : ℝ} (hb : ∀ x, |f x| ≤ C)
    (ha : ∀ d > (0 : ℝ), ∃ K : Set Y, IsClosed K ∧
      (ρ : Measure Y).real Kᶜ ≤ d ∧ ∃ g : Y →ᵇ ℝ, EqOn g f K) :
    Integrable f (ρ : Measure Y) := by
  classical
  choose K hK hm g hg using fun n : ℕ => ha (1 / (n + 1)) (by positivity)
  have hz : (ρ : Measure Y) (⋃ n, K n)ᶜ = 0 := by
    apply (measureReal_eq_zero_iff (by finiteness)).1
    apply le_antisymm _ measureReal_nonneg
    apply ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat
    intro n
    exact (measureReal_mono (compl_subset_compl.mpr (subset_iUnion K n))).trans (hm n)
  have hr : (ρ : Measure Y).restrict (⋃ n, K n) = ρ :=
    Measure.restrict_eq_self_of_ae_mem (by rwa [ae_iff])
  apply Integrable.of_bound _ C (ae_of_all _ fun x => hb x)
  rw [← hr, aestronglyMeasurable_iUnion_iff]
  intro n
  exact (g n).continuous.measurable.aestronglyMeasurable.congr
    ((ae_restrict_mem (hK n).measurableSet).mono fun x hx => hg n hx)

theorem error_bound {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (ρ : ProbabilityMeasure Y) {f : Y → ℝ} {g : Y →ᵇ ℝ}
    {C : ℝ} (hf : Integrable f (ρ : Measure Y)) (hb : ∀ x, |f x| ≤ C)
    (hg : ∀ x, |g x| ≤ C) {K : Set Y} (hK : MeasurableSet K) (he : EqOn g f K) :
    |(∫ x, f x ∂(ρ : Measure Y)) - ∫ x, g x ∂(ρ : Measure Y)| ≤
      2 * ((ρ : Measure Y).real Kᶜ * C) := by
  have hfg : (∫ x in K, f x ∂(ρ : Measure Y)) = ∫ x in K, g x ∂(ρ : Measure Y) :=
    setIntegral_congr_fun hK (fun x hx => (he hx).symm)
  have h1 := norm_integral_sub_setIntegral_le (ae_of_all (ρ : Measure Y) hb) hK hf
  have h2 := norm_integral_sub_setIntegral_le (ae_of_all (ρ : Measure Y) hg) hK (g.integrable _)
  rw [Real.norm_eq_abs, hfg] at h1
  rw [Real.norm_eq_abs] at h2
  exact abs_le.mpr ⟨by linarith [(abs_le.mp h1).1, (abs_le.mp h2).2],
    by linarith [(abs_le.mp h1).2, (abs_le.mp h2).1]⟩

end OMA.P_mo_269533

open OMA.P_mo_269533

theorem OMA.solution : type_of% @OMA.S_mo_269533.main := by
  classical
  constructor
  · intro X _ _ _ _ _ _ μ ν ht hw f hf ⟨C, hb⟩
    let W := WeakSpace ℝ X
    haveI : HereditarilyLindelofSpace W := by
      constructor
      intro s hs
      have h := HereditarilyLindelofSpace.isLindelof ((toWeakSpace ℝ X) ⁻¹' s)
      have hh := h.image (toWeakSpaceCLM ℝ X).continuous
      simpa only [show (⇑(toWeakSpaceCLM ℝ X)) = ⇑(toWeakSpace ℝ X) from rfl,
        image_preimage_eq _ (toWeakSpace ℝ X).surjective] using hh
    haveI : PerfectlyNormalSpace W := perfect
    have hC : 0 ≤ C := (abs_nonneg (f 0)).trans (hb 0)
    have app : ∀ d > (0 : ℝ), ∃ K : Set W, IsClosed K ∧
        (∀ n, (μ n : Measure W).real Kᶜ ≤ d) ∧ (ν : Measure W).real Kᶜ ≤ d ∧
        ∃ g : W →ᵇ ℝ, (∀ x, |g x| ≤ C) ∧ EqOn g f K := by
      intro d hd
      obtain ⟨K, hk, hmet, hm⟩ := ht d hd
      exact ⟨K, hk.isClosed, fun n => (hm n).le, limit_bound hw hk.isClosed hd (fun n => (hm n).le),
        extension hk hf hC hb⟩
    have hi (n : ℕ) : Integrable f (μ n : Measure W) := integrable_of_approx (μ n) hb
      (fun d hd => by obtain ⟨K, hk, hm, hn, g, hg, he⟩ := app d hd; exact ⟨K,hk,hm n,g,he⟩)
    have hj : Integrable f (ν : Measure W) := integrable_of_approx ν hb
      (fun d hd => by obtain ⟨K, hk, hm, hn, g, hg, he⟩ := app d hd; exact ⟨K,hk,hn,g,he⟩)
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let d := ε / (8 * (C + 1))
    have hd : 0 < d := by dsimp [d]; positivity
    obtain ⟨K,hk,hm,hn,g,hg,he⟩ := app d hd
    have hlim := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw g
    filter_upwards [Metric.tendsto_nhds.mp hlim (ε / 2) (by positivity)] with n h
    have b1 := (error_bound (μ n) (hi n) hb hg hk.measurableSet he).trans
      (by gcongr <;> exact hm n : _ ≤ 2 * (d * C))
    have b2 := (error_bound ν hj hb hg hk.measurableSet he).trans
      (by gcongr <;> exact hn : _ ≤ 2 * (d * C))
    rw [Real.dist_eq] at h ⊢
    have hd' : d * (8 * (C + 1)) = ε := by dsimp [d]; field_simp <;> ring
    apply abs_lt.mpr
    constructor <;> linarith [(abs_le.mp b1).1, (abs_le.mp b1).2,
      (abs_le.mp b2).1, (abs_le.mp b2).2, (abs_lt.mp h).1, (abs_lt.mp h).2]
  · let a (n : ℕ) : ℝ := 1 / (n + 1)
    have ha (n : ℕ) : 0 ≤ a n := by dsimp [a]; positivity
    have ha' (n : ℕ) : a n ≤ 1 := by dsimp [a]; apply div_le_one (by positivity) |>.2; simp
    let μ (n : ℕ) : ProbabilityMeasure ℝ :=
      ⟨ENNReal.ofReal (1 - a n) • Measure.dirac 0 +
        ENNReal.ofReal (a n) • Measure.dirac (n + 1 : ℝ),
        ⟨by simp [Measure.add_apply, Measure.smul_apply, ← ENNReal.ofReal_add
          (sub_nonneg.mpr (ha' n)) (ha n)]⟩⟩
    let ν := diracProba (0 : ℝ)
    have int (f : ℝ → ℝ) (n : ℕ) : Integrable f (μ n : Measure ℝ) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top |>.add_measure
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
    have eq (f : ℝ → ℝ) (n : ℕ) : (∫ x, f x ∂(μ n : Measure ℝ)) =
        (1 - a n) * f 0 + a n * f (n+1) := by
      change (∫ x, f x ∂(_ • Measure.dirac 0 + _ • Measure.dirac (n+1 : ℝ))) = _
      rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
      simp [integral_smul_measure, ENNReal.toReal_ofReal (ha n),
        ENNReal.toReal_ofReal (sub_nonneg.mpr (ha' n))]
    refine ⟨μ, ν, id, ?_, ?_, continuous_id, int id, integrable_dirac (by simp), ?_⟩
    · intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      let K := Icc (0 : ℝ) (N + 1)
      refine ⟨K, isCompact_Icc, inferInstance, fun n => ?_⟩
      have h0 : (0 : ℝ) ∈ K := by dsimp [K]; constructor <;> positivity
      change ((ENNReal.ofReal (1-a n) • Measure.dirac (0 : ℝ) +
        ENNReal.ofReal (a n) • Measure.dirac (n+1 : ℝ) : Measure ℝ) Kᶜ).toReal < ε
      have hmeas : MeasurableSet Kᶜ := isClosed_Icc.isOpen_compl.measurableSet
      rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
        Measure.dirac_apply' _ hmeas, Measure.dirac_apply' _ hmeas]
      rw [indicator_of_notMem (show (0 : ℝ) ∉ Kᶜ from not_not_intro h0), smul_zero, zero_add]
      by_cases hn : (n + 1 : ℝ) ∈ K
      · rw [indicator_of_notMem (show (n+1 : ℝ) ∉ Kᶜ from not_not_intro hn), smul_zero, ENNReal.toReal_zero]
        exact hε
      · rw [indicator_of_mem (show (n+1 : ℝ) ∈ Kᶜ from hn), Pi.one_apply, smul_eq_mul, mul_one,
          ENNReal.toReal_ofReal (ha n)]
        have hn' : N < n := by
          by_contra! hh
          apply hn
          change 0 ≤ (n : ℝ) + 1 ∧ (n : ℝ) + 1 ≤ (N : ℝ) + 1
          exact ⟨by positivity, by exact_mod_cast Nat.add_le_add_right hh 1⟩
        have hle : a n ≤ 1 / (N+1 : ℝ) := by dsimp [a]; gcongr
        exact hle.trans_lt hN
    · apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
      intro g
      simp only [eq, ν, diracProba, ProbabilityMeasure.coe_mk, integral_dirac]
      have hA : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have hz : Tendsto (fun n => a n * g (n+1)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        apply squeeze_zero (fun n => norm_nonneg _) _ (by simpa using hA.mul tendsto_const_nhds (b := ‖g‖))
        intro n
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (ha n)]
        exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) (ha n)
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub hA).mul
        (tendsto_const_nhds (x := g 0))).add hz
    · simp only [eq, ν, diracProba, ProbabilityMeasure.coe_mk, integral_dirac, id_eq, mul_zero, zero_add]
      have h1 (n : ℕ) : a n * (n+1 : ℝ) = 1 := by dsimp [a]; field_simp
      simp only [h1]
      exact fun h => zero_ne_one (tendsto_nhds_unique h tendsto_const_nhds)
