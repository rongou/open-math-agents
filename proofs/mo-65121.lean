import OMAStatements.S_mo_65121
-- Credit: @dynamicwebpaige
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Probability.ProductMeasure

namespace Mo65121Disproof

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal Real

private abbrev Omega := ℕ → Bool

private noncomputable def cantorTerm (ω : Omega) (k : ℕ) : ℝ :=
  if ω k then (3 : ℝ)⁻¹ ^ (k + 1) else 0

private noncomputable def cantorMap (ω : Omega) : ℝ :=
  (1 / 4 : ℝ) + ∑' k : ℕ, cantorTerm ω k

private def cantorReal : Set ℝ := Set.range cantorMap

private def cantorComplex : Set ℂ := Complex.ofReal '' cantorReal

private def D1 : Set ℂ := Metric.ball (0 : ℂ) 1 \ cantorComplex

private def D : Set (OMA.S_mo_65121.CSpace 1) := {z | z 0 ∈ D1}

private lemma tsum_inv_three_succ :
    (∑' k : ℕ, (3 : ℝ)⁻¹ ^ (k + 1)) = (1 / 2 : ℝ) := by
  have h : (fun k : ℕ => (3 : ℝ)⁻¹ ^ (k + 1)) = fun k => (3 : ℝ)⁻¹ * (3 : ℝ)⁻¹ ^ k := by
    ext k; ring
  rw [h, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
  norm_num

private lemma summable_inv_three_succ :
    Summable (fun k : ℕ => (3 : ℝ)⁻¹ ^ (k + 1)) := by
  have h : (fun k : ℕ => (3 : ℝ)⁻¹ ^ (k + 1)) = fun k => (3 : ℝ)⁻¹ * (3 : ℝ)⁻¹ ^ k := by
    ext k; ring
  rw [h]
  exact (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _

private lemma cantorTerm_nonneg (ω : Omega) (k : ℕ) : 0 ≤ cantorTerm ω k := by
  unfold cantorTerm
  split_ifs <;> positivity

private lemma cantorTerm_le (ω : Omega) (k : ℕ) :
    cantorTerm ω k ≤ (3 : ℝ)⁻¹ ^ (k + 1) := by
  unfold cantorTerm
  split_ifs
  · exact le_rfl
  · positivity

private lemma summable_cantorTerm (ω : Omega) : Summable (cantorTerm ω) := by
  refine Summable.of_nonneg_of_le (cantorTerm_nonneg ω) (cantorTerm_le ω) summable_inv_three_succ

private lemma cantorMap_mem_Icc (ω : Omega) :
    cantorMap ω ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := by
  unfold cantorMap
  constructor
  · have h0 : 0 ≤ ∑' k, cantorTerm ω k := tsum_nonneg (cantorTerm_nonneg ω)
    linarith
  · have h1 : ∑' k, cantorTerm ω k ≤ ∑' k, (3 : ℝ)⁻¹ ^ (k + 1) :=
      (summable_cantorTerm ω).tsum_le_tsum (cantorTerm_le ω) summable_inv_three_succ
    rw [tsum_inv_three_succ] at h1
    linarith

private lemma continuous_cantorMap : Continuous cantorMap := by
  unfold cantorMap
  refine continuous_const.add ?_
  refine continuous_tsum (fun k => ?_) summable_inv_three_succ (fun k ω => ?_)
  · have hcont : Continuous (fun ω : Omega => ω k) := continuous_apply k
    exact Continuous.comp (continuous_of_discreteTopology (f := fun b : Bool => if b then (3 : ℝ)⁻¹ ^ (k + 1) else 0)) hcont
  · rw [Real.norm_of_nonneg (cantorTerm_nonneg ω k)]
    exact cantorTerm_le ω k

private lemma isCompact_cantorReal : IsCompact cantorReal :=
  isCompact_range continuous_cantorMap

private lemma isCompact_cantorComplex : IsCompact cantorComplex :=
  isCompact_cantorReal.image Complex.continuous_ofReal

private lemma isClosed_cantorComplex : IsClosed cantorComplex :=
  isCompact_cantorComplex.isClosed

private lemma mem_cantorComplex_iff {z : ℂ} :
    z ∈ cantorComplex ↔ z.re ∈ cantorReal ∧ z.im = 0 := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx, rfl⟩
  · rintro ⟨hre, him⟩
    exact ⟨z.re, hre, Complex.ext rfl (by simp [him])⟩

private lemma zero_notMem_cantorComplex : (0 : ℂ) ∉ cantorComplex := by
  rintro ⟨x, ⟨ω, rfl⟩, hx⟩
  have hre : cantorMap ω = 0 := by simpa using congrArg Complex.re hx
  have hge := (cantorMap_mem_Icc ω).1
  linarith

private lemma zero_mem_D1 : (0 : ℂ) ∈ D1 := by
  refine ⟨by simp, zero_notMem_cantorComplex⟩

private lemma isOpen_D1 : IsOpen D1 :=
  Metric.isOpen_ball.sdiff isClosed_cantorComplex

private lemma isConnected_D1 : IsConnected D1 := by
  refine ⟨⟨0, zero_mem_D1⟩, ?_⟩
  let Utop : Set ℂ := Metric.ball (0 : ℂ) 1 ∩ {z | 0 < Complex.imCLM z}
  let Ubot : Set ℂ := Metric.ball (0 : ℂ) 1 ∩ {z | Complex.imCLM z < 0}
  let Uleft : Set ℂ := Metric.ball (0 : ℂ) 1 ∩ {z | Complex.reCLM z < 1 / 4}
  have hUtop_sub : Utop ⊆ D1 := fun z ⟨h1, h2⟩ => ⟨h1, fun hz => by
    have : z.im = 0 := (mem_cantorComplex_iff.mp hz).2
    have h2' : 0 < z.im := h2
    linarith⟩
  have hUbot_sub : Ubot ⊆ D1 := fun z ⟨h1, h2⟩ => ⟨h1, fun hz => by
    have : z.im = 0 := (mem_cantorComplex_iff.mp hz).2
    have h2' : z.im < 0 := h2
    linarith⟩
  have hUleft_sub : Uleft ⊆ D1 := fun z ⟨h1, h2⟩ => ⟨h1, fun hz => by
    rcases (mem_cantorComplex_iff.mp hz).1 with ⟨ω, hω⟩
    have := (cantorMap_mem_Icc ω).1
    have h2' : z.re < 1 / 4 := h2
    linarith⟩
  have hconv_top : Convex ℝ Utop :=
    (convex_ball (0 : ℂ) 1).inter (convex_halfSpace_gt Complex.imCLM.toLinearMap.isLinear 0)
  have hconv_bot : Convex ℝ Ubot :=
    (convex_ball (0 : ℂ) 1).inter (convex_halfSpace_lt Complex.imCLM.toLinearMap.isLinear 0)
  have hconv_left : Convex ℝ Uleft :=
    (convex_ball (0 : ℂ) 1).inter (convex_halfSpace_lt Complex.reCLM.toLinearMap.isLinear (1 / 4))
  have hU0 : IsPreconnected (Utop ∪ Uleft ∪ Ubot) := by
    have h1 : IsPreconnected (Utop ∪ Uleft) :=
      hconv_top.isPreconnected.union' ⟨(1 / 2 : ℝ) * Complex.I,
        ⟨by simp; norm_num, by simp⟩, ⟨by simp; norm_num, by simp⟩⟩
        hconv_left.isPreconnected
    exact h1.union' ⟨-(1 / 2 : ℝ) * Complex.I,
      Or.inr ⟨by simp; norm_num, by simp⟩,
      ⟨by simp; norm_num, by simp⟩⟩ hconv_bot.isPreconnected
  have hU0_sub : Utop ∪ Uleft ∪ Ubot ⊆ D1 :=
    Set.union_subset (Set.union_subset hUtop_sub hUleft_sub) hUbot_sub
  have h0_mem_U0 : (0 : ℂ) ∈ Utop ∪ Uleft ∪ Ubot :=
    Or.inl (Or.inr ⟨by simp, by simp⟩)
  have hstep : ∀ z ∈ D1, ∃ S : Set ℂ, IsPreconnected S ∧ S ⊆ D1 ∧ z ∈ S ∧ (0 : ℂ) ∈ S := by
    intro z hz
    rcases Metric.isOpen_iff.mp isOpen_D1 z hz with ⟨r, hr, hball⟩
    have hne : ((Utop ∪ Uleft ∪ Ubot) ∩ Metric.ball z r).Nonempty := by
      by_cases him : z.im = 0
      · let δ : ℝ := min (r / 2) ((1 - ‖z‖) / 2)
        have h1z : 0 < 1 - ‖z‖ := by
          have : ‖z‖ < 1 := by simpa using hz.1
          linarith
        have hδ : 0 < δ := lt_min (by positivity) (by positivity)
        refine ⟨z + δ * Complex.I, Or.inl (Or.inl ⟨?_, by simp [him, hδ]⟩), ?_⟩
        · rw [Metric.mem_ball, dist_zero_right]
          calc ‖z + δ * Complex.I‖ ≤ ‖z‖ + ‖(δ : ℂ) * Complex.I‖ := norm_add_le _ _
            _ = ‖z‖ + δ := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hδ.le]
            _ ≤ ‖z‖ + (1 - ‖z‖) / 2 := by linarith [min_le_right (r / 2) ((1 - ‖z‖) / 2)]
            _ < 1 := by linarith
        · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_of_nonneg hδ.le]
          exact (min_le_left _ _).trans_lt (by linarith)
      · rcases lt_or_gt_of_ne him with hlt | hgt
        · exact ⟨z, Or.inr ⟨hz.1, hlt⟩, Metric.mem_ball_self hr⟩
        · exact ⟨z, Or.inl (Or.inl ⟨hz.1, hgt⟩), Metric.mem_ball_self hr⟩
    exact ⟨(Utop ∪ Uleft ∪ Ubot) ∪ Metric.ball z r,
      hU0.union' hne (convex_ball z r).isPreconnected,
      Set.union_subset hU0_sub hball,
      Or.inr (Metric.mem_ball_self hr),
      Or.inl h0_mem_U0⟩
  choose S hS using hstep
  have hD1_eq : D1 = ⋃₀ Set.range (fun z : D1 => S z.1 z.2) := by
    apply Set.Subset.antisymm
    · intro z hz
      exact Set.mem_sUnion.mpr ⟨S z hz, ⟨⟨z, hz⟩, rfl⟩, (hS z hz).2.2.1⟩
    · refine Set.sUnion_subset ?_
      rintro _ ⟨z, rfl⟩
      exact (hS z.1 z.2).2.1
  rw [hD1_eq]
  refine isPreconnected_sUnion (0 : ℂ) _ ?_ ?_
  · rintro _ ⟨z, rfl⟩
    exact (hS z.1 z.2).2.2.2
  · rintro _ ⟨z, rfl⟩
    exact (hS z.1 z.2).1

private lemma tsum_tail_inv_three (N : ℕ) :
    (∑' k : ℕ, (3 : ℝ)⁻¹ ^ (N + k + 1)) = (1 / 2 : ℝ) * (3 : ℝ)⁻¹ ^ N := by
  have h : (fun k : ℕ => (3 : ℝ)⁻¹ ^ (N + k + 1)) =
      fun k => (3 : ℝ)⁻¹ ^ N * (3 : ℝ)⁻¹ ^ (k + 1) := by
    ext k; rw [← pow_add]; congr 1
  rw [h, tsum_mul_left, tsum_inv_three_succ]
  ring

private lemma volume_cantorReal : volume cantorReal = 0 := by
  refine le_antisymm ?_ bot_le
  have hbound : ∀ N : ℕ, volume cantorReal ≤ ENNReal.ofReal ((1 / 2 : ℝ) * (2 / 3 : ℝ) ^ N) := by
    intro N
    let pref : (Fin N → Bool) → ℝ := fun p =>
      (1 / 4 : ℝ) + ∑ k : Fin N, if p k then (3 : ℝ)⁻¹ ^ (k.1 + 1) else 0
    have hsub : cantorReal ⊆ ⋃ p : Fin N → Bool, Set.Icc (pref p) (pref p + (1 / 2 : ℝ) * (3 : ℝ)⁻¹ ^ N) := by
      rintro _ ⟨ω, rfl⟩
      refine Set.mem_iUnion.mpr ⟨fun k : Fin N => ω k.1, ?_⟩
      unfold cantorMap
      have hsplit : ∑' k : ℕ, cantorTerm ω k =
          (∑ k ∈ Finset.range N, cantorTerm ω k) + ∑' k : ℕ, cantorTerm ω (k + N) :=
        ((summable_cantorTerm ω).sum_add_tsum_nat_add N).symm
      have hfin : ∑ k ∈ Finset.range N, cantorTerm ω k =
          ∑ k : Fin N, if ω k.1 then (3 : ℝ)⁻¹ ^ (k.1 + 1) else 0 := by
        rw [Fin.sum_univ_eq_sum_range (fun k => if ω k then (3 : ℝ)⁻¹ ^ (k + 1) else 0)]
        rfl
      rw [hsplit, hfin]
      constructor
      · have h0 : 0 ≤ ∑' k : ℕ, cantorTerm ω (k + N) :=
          tsum_nonneg (fun k => cantorTerm_nonneg ω (k + N))
        dsimp [pref]; linarith
      · have hsum_tail : Summable (fun k : ℕ => cantorTerm ω (k + N)) :=
          (summable_cantorTerm ω).comp_injective (add_left_injective N)
        have hsum_dom : Summable (fun k : ℕ => (3 : ℝ)⁻¹ ^ (N + k + 1)) := by
          have : (fun k : ℕ => (3 : ℝ)⁻¹ ^ (N + k + 1)) = fun k => (3 : ℝ)⁻¹ ^ (k + N + 1) := by
            ext k; congr 1; omega
          rw [this]
          exact summable_inv_three_succ.comp_injective (add_left_injective N)
        have hle : ∑' k : ℕ, cantorTerm ω (k + N) ≤ ∑' k : ℕ, (3 : ℝ)⁻¹ ^ (N + k + 1) :=
          hsum_tail.tsum_le_tsum (fun k => by
            simpa [add_comm k N] using cantorTerm_le ω (k + N)) hsum_dom
        rw [tsum_tail_inv_three] at hle
        dsimp [pref]; linarith
    calc volume cantorReal
        ≤ volume (⋃ p : Fin N → Bool, Set.Icc (pref p) (pref p + (1 / 2 : ℝ) * (3 : ℝ)⁻¹ ^ N)) :=
          measure_mono hsub
      _ ≤ ∑ p : Fin N → Bool, volume (Set.Icc (pref p) (pref p + (1 / 2 : ℝ) * (3 : ℝ)⁻¹ ^ N)) :=
          measure_iUnion_fintype_le _ _
      _ = ∑ _p : Fin N → Bool, ENNReal.ofReal ((1 / 2 : ℝ) * (3 : ℝ)⁻¹ ^ N) := by
          congr 1; ext p; rw [Real.volume_Icc, add_sub_cancel_left]
      _ = ENNReal.ofReal ((1 / 2 : ℝ) * (2 / 3 : ℝ) ^ N) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
            nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          push_cast
          rw [div_pow, div_eq_mul_inv, inv_pow]
          ring
  have htend : Tendsto (fun N : ℕ => ENNReal.ofReal ((1 / 2 : ℝ) * (2 / 3 : ℝ) ^ N)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (2 / 3 : ℝ) < 1)).const_mul (1 / 2 : ℝ)
  exact ge_of_tendsto htend (Eventually.of_forall hbound)

private lemma volume_cantorComplex : volume cantorComplex = 0 := by
  refine measure_mono_null (t := {z : ℂ | z.im = 0}) (fun z hz => (mem_cantorComplex_iff.mp hz).2) ?_
  have hpre : {z : ℂ | z.im = 0} = Complex.measurableEquivRealProd ⁻¹' (Set.univ ×ˢ ({0} : Set ℝ)) := by
    ext z; simp [Complex.measurableEquivRealProd]
  rw [hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv]
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  simp

private lemma volume_D1 : volume D1 = ENNReal.ofReal Real.pi := by
  unfold D1
  rw [measure_sdiff_null volume_cantorComplex, Complex.volume_ball]
  rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  simp

private lemma volume_D : volume D = ENNReal.ofReal Real.pi := by
  have hpre : D = MeasurableEquiv.funUnique (Fin 1) ℂ ⁻¹' D1 := rfl
  rw [hpre]
  exact ((volume_preserving_funUnique (Fin 1) ℂ).measure_preimage_equiv D1).trans volume_D1

private lemma isOpen_D : IsOpen D :=
  isOpen_D1.preimage (continuous_apply 0)

private lemma isConnected_D : IsConnected D := by
  let e : (Fin 1 → ℂ) ≃L[ℂ] ℂ := ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ
  have hD : D = e.symm '' D1 := by
    ext z
    constructor
    · intro hz
      exact ⟨z 0, hz, by ext i; fin_cases i; rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact hw
  rw [hD]
  exact isConnected_D1.image e.symm e.symm.continuous.continuousOn

private lemma isBounded_D : Bornology.IsBounded D := by
  rw [Metric.isBounded_iff_subset_ball (0 : OMA.S_mo_65121.CSpace 1)]
  refine ⟨1, fun z hz => ?_⟩
  rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff zero_lt_one]
  intro i
  fin_cases i
  simpa using hz.1

private lemma zero_mem_D : (0 : OMA.S_mo_65121.CSpace 1) ∈ D := zero_mem_D1

private lemma toReal_volume_D : (volume D).toReal = Real.pi := by
  rw [volume_D, ENNReal.toReal_ofReal Real.pi_pos.le]

/-! ### Section 2: Determinants, Cauchy integral on rectangles, and removable singularity -/

private lemma det_smulRight_real (c : ℂ) :
    ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c).restrictScalars ℝ).det = ‖c‖ ^ 2 := by
  change LinearMap.det (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c).restrictScalars ℝ).toLinearMap) = ‖c‖ ^ 2
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self, Complex.coe_basisOneI, Complex.coe_basisOneI_repr,
    Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
    one_mul, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

private lemma det_fderiv_fin1 {F : OMA.S_mo_65121.CSpace 1 → OMA.S_mo_65121.CSpace 1}
    {z : OMA.S_mo_65121.CSpace 1} (hF : DifferentiableAt ℂ F z) :
    LinearMap.det (fderiv ℂ F z).toLinearMap = deriv (fun w : ℂ => F (fun _ => w) 0) (z 0) := by
  let e : (Fin 1 → ℂ) ≃L[ℂ] ℂ := ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ
  let F1 : ℂ → ℂ := fun w => F (fun _ => w) 0
  have he_symm_e : ∀ x : Fin 1 → ℂ, e.symm (e x) = x := fun x => e.symm_apply_apply x
  have hF_eq : F = fun x => e.symm (F1 (e x)) := by
    ext x i
    fin_cases i
    change F x 0 = F (fun _ => x 0) 0
    congr 1
    ext j
    fin_cases j
    rfl
  have hF1 : DifferentiableAt ℂ F1 (e z) := by
    have hF' : DifferentiableAt ℂ F (e.symm (e z)) := by rwa [he_symm_e]
    exact e.differentiableAt.comp _ (hF'.comp (e z) e.symm.differentiableAt)
  have hderiv : HasFDerivAt F (e.symm.toContinuousLinearMap.comp
      ((fderiv ℂ F1 (e z)).comp e.toContinuousLinearMap)) z := by
    rw [hF_eq]
    exact e.symm.hasFDerivAt.comp z (hF1.hasFDerivAt.comp z e.hasFDerivAt)
  rw [hderiv.fderiv]
  have hlin : (e.symm.toContinuousLinearMap.comp
      ((fderiv ℂ F1 (e z)).comp e.toContinuousLinearMap)).toLinearMap =
      (e.symm.toLinearEquiv : ℂ →ₗ[ℂ] (Fin 1 → ℂ)) ∘ₗ (fderiv ℂ F1 (e z)).toLinearMap ∘ₗ
        (e.symm.toLinearEquiv.symm : (Fin 1 → ℂ) →ₗ[ℂ] ℂ) := by
    ext x i
    rfl
  rw [hlin, LinearMap.det_conj]
  have hfd : fderiv ℂ F1 (e z) = ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv F1 (e z)) :=
    hF1.hasDerivAt.hasFDerivAt.fderiv
  have h1 : (fderiv ℂ F1 (e z)).toLinearMap = deriv F1 (e z) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ) := by
    ext
    simp [hfd, smul_eq_mul]
  rw [h1, LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_self, pow_one]
  rfl

private lemma hasDerivAt_cauchy_integral {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsFiniteMeasure ν] {φ γ : α → ℂ} {z₀ : ℂ} {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (hφ : AEStronglyMeasurable φ ν) (hγ : AEStronglyMeasurable γ ν)
    (hφ_bd : ∀ᵐ a ∂ν, ‖φ a‖ ≤ M) (hγ_bd : ∀ᵐ a ∂ν, 2 * r ≤ ‖γ a - z₀‖) :
    HasDerivAt (fun z => ∫ a, φ a / (γ a - z) ∂ν) (∫ a, φ a / (γ a - z₀) ^ 2 ∂ν) z₀ := by
  have hγ0_ne : ∀ᵐ a ∂ν, γ a - z₀ ≠ 0 := hγ_bd.mono fun a ha h => by
    rw [h, norm_zero] at ha; linarith
  have hmeas_div : ∀ z : ℂ, AEStronglyMeasurable (fun a => φ a / (γ a - z)) ν := fun z =>
    (hφ.aemeasurable.div (hγ.aemeasurable.sub aemeasurable_const)).aestronglyMeasurable
  have hmeas_div2 : AEStronglyMeasurable (fun a => φ a / (γ a - z₀) ^ 2) ν :=
    (hφ.aemeasurable.div ((hγ.aemeasurable.sub aemeasurable_const).pow_const 2)).aestronglyMeasurable
  have hint_g0 : Integrable (fun a => φ a / (γ a - z₀)) ν := by
    refine Integrable.of_bound (hmeas_div z₀) (M / (2 * r)) ?_
    filter_upwards [hφ_bd, hγ_bd] with a hφa hγa
    rw [norm_div]
    exact div_le_div₀ hM hφa (by positivity) hγa
  have hint_d0 : Integrable (fun a => φ a / (γ a - z₀) ^ 2) ν := by
    refine Integrable.of_bound hmeas_div2 (M / (2 * r) ^ 2) ?_
    filter_upwards [hφ_bd, hγ_bd] with a hφa hγa
    rw [norm_div, norm_pow]
    exact div_le_div₀ hM hφa (by positivity) (pow_le_pow_left₀ (by positivity) hγa 2)
  rw [hasDerivAt_iff_isLittleO]
  have hbig : (fun z => (∫ a, φ a / (γ a - z) ∂ν) - (∫ a, φ a / (γ a - z₀) ∂ν) -
      (z - z₀) * (∫ a, φ a / (γ a - z₀) ^ 2 ∂ν)) =O[𝓝 z₀] (fun z => ‖z - z₀‖ ^ 2) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨(M / (r * (2 * r) ^ 2)) * (ν Set.univ).toReal, ?_⟩
    filter_upwards [Metric.ball_mem_nhds z₀ hr] with z hz
    have hzz₀ : ‖z - z₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hγz_bd : ∀ᵐ a ∂ν, r ≤ ‖γ a - z‖ := hγ_bd.mono fun a hγa => by
      have htri : ‖γ a - z₀‖ ≤ ‖γ a - z‖ + ‖z - z₀‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (γ a - z) (z - z₀)
      linarith
    have hγz_ne : ∀ᵐ a ∂ν, γ a - z ≠ 0 := hγz_bd.mono fun a ha h => by
      rw [h, norm_zero] at ha; linarith
    have hint_gz : Integrable (fun a => φ a / (γ a - z)) ν := by
      refine Integrable.of_bound (hmeas_div z) (M / r) ?_
      filter_upwards [hφ_bd, hγz_bd] with a hφa hγa
      rw [norm_div]
      exact div_le_div₀ hM hφa hr hγa
    have hsub1 : Integrable (fun a => φ a / (γ a - z) - φ a / (γ a - z₀)) ν :=
      hint_gz.sub hint_g0
    have hmul1 : Integrable (fun a => (z - z₀) * (φ a / (γ a - z₀) ^ 2)) ν :=
      hint_d0.const_mul (z - z₀)
    have hrew : (∫ a, φ a / (γ a - z) ∂ν) - (∫ a, φ a / (γ a - z₀) ∂ν) -
        (z - z₀) * (∫ a, φ a / (γ a - z₀) ^ 2 ∂ν) =
        ∫ a, (z - z₀) ^ 2 * (φ a / ((γ a - z) * (γ a - z₀) ^ 2)) ∂ν := by
      rw [← integral_const_mul, ← integral_sub hint_gz hint_g0, ← integral_sub hsub1 hmul1]
      refine integral_congr_ae ?_
      filter_upwards [hγz_ne, hγ0_ne] with a h1 h2
      field_simp
      ring
    rw [hrew, integral_const_mul, norm_mul, norm_pow]
    have hbd_int : ‖∫ a, φ a / ((γ a - z) * (γ a - z₀) ^ 2) ∂ν‖ ≤
        (M / (r * (2 * r) ^ 2)) * (ν Set.univ).toReal := by
      have hle := norm_integral_le_of_norm_le_const (μ := ν)
        (C := M / (r * (2 * r) ^ 2)) (f := fun a => φ a / ((γ a - z) * (γ a - z₀) ^ 2)) ?_
      · simpa [Measure.real] using hle
      · filter_upwards [hφ_bd, hγz_bd, hγ_bd] with a hφa hγza hγ0a
        rw [norm_div, norm_mul, norm_pow]
        exact div_le_div₀ hM hφa (by positivity)
          (mul_le_mul hγza (pow_le_pow_left₀ (by positivity) hγ0a 2)
            (by positivity) (by positivity))
    calc ‖z - z₀‖ ^ 2 * ‖∫ a, φ a / ((γ a - z) * (γ a - z₀) ^ 2) ∂ν‖
        ≤ ‖z - z₀‖ ^ 2 * ((M / (r * (2 * r) ^ 2)) * (ν Set.univ).toReal) :=
          mul_le_mul_of_nonneg_left hbd_int (sq_nonneg _)
      _ = (M / (r * (2 * r) ^ 2)) * (ν Set.univ).toReal * ‖‖z - z₀‖ ^ 2‖ := by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; ring
  have hlittle : (fun z : ℂ => ‖z - z₀‖ ^ 2) =o[𝓝 z₀] (fun z => z - z₀) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds z₀ hc] with z hz
    have hlt : ‖z - z₀‖ < c := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right hlt.le (norm_nonneg _)
  simpa [smul_eq_mul] using hbig.trans_isLittleO hlittle

private noncomputable def rectIntegral (g : ℂ → ℂ) (x₀ x₁ y₀ y₁ : ℝ) : ℂ :=
  (∫ x in x₀..x₁, g (x + y₀ * Complex.I)) -
  (∫ x in x₀..x₁, g (x + y₁ * Complex.I)) +
  Complex.I * (∫ y in y₀..y₁, g (x₁ + y * Complex.I)) -
  Complex.I * (∫ y in y₀..y₁, g (x₀ + y * Complex.I))

private lemma rectIntegral_eq_zero_of_differentiableOn {g : ℂ → ℂ} {x₀ x₁ y₀ y₁ : ℝ}
    (h : DifferentiableOn ℂ g (Set.uIcc x₀ x₁ ×ℂ Set.uIcc y₀ y₁)) :
    rectIntegral g x₀ x₁ y₀ y₁ = 0 := by
  have h1 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g
    (x₀ + y₀ * Complex.I) (x₁ + y₁ * Complex.I) (by simpa using h)
  simpa [rectIntegral, smul_eq_mul] using h1

private lemma rectIntegral_split_y {g : ℂ → ℂ} {x₀ x₁ y₀ ym y₁ : ℝ}
    (hL0 : IntervalIntegrable (fun y : ℝ => g (x₀ + y * Complex.I)) volume y₀ ym)
    (hL1 : IntervalIntegrable (fun y : ℝ => g (x₀ + y * Complex.I)) volume ym y₁)
    (hR0 : IntervalIntegrable (fun y : ℝ => g (x₁ + y * Complex.I)) volume y₀ ym)
    (hR1 : IntervalIntegrable (fun y : ℝ => g (x₁ + y * Complex.I)) volume ym y₁) :
    rectIntegral g x₀ x₁ y₀ y₁ = rectIntegral g x₀ x₁ y₀ ym + rectIntegral g x₀ x₁ ym y₁ := by
  unfold rectIntegral
  rw [← intervalIntegral.integral_add_adjacent_intervals hR0 hR1,
    ← intervalIntegral.integral_add_adjacent_intervals hL0 hL1]
  ring

private lemma rectIntegral_split_x {g : ℂ → ℂ} {x₀ xm x₁ y₀ y₁ : ℝ}
    (hB0 : IntervalIntegrable (fun x : ℝ => g (x + y₀ * Complex.I)) volume x₀ xm)
    (hB1 : IntervalIntegrable (fun x : ℝ => g (x + y₀ * Complex.I)) volume xm x₁)
    (hT0 : IntervalIntegrable (fun x : ℝ => g (x + y₁ * Complex.I)) volume x₀ xm)
    (hT1 : IntervalIntegrable (fun x : ℝ => g (x + y₁ * Complex.I)) volume xm x₁) :
    rectIntegral g x₀ x₁ y₀ y₁ = rectIntegral g x₀ xm y₀ y₁ + rectIntegral g xm x₁ y₀ y₁ := by
  unfold rectIntegral
  rw [← intervalIntegral.integral_add_adjacent_intervals hB0 hB1,
    ← intervalIntegral.integral_add_adjacent_intervals hT0 hT1]
  ring

private lemma horiz_inv_integral (u b x₀ x₁ : ℝ) (hb : b ≠ 0) :
    (∫ x in x₀..x₁, ((x - u : ℝ) + (b : ℂ) * Complex.I)⁻¹) =
      ((Real.log ((x₁ - u) ^ 2 + b ^ 2) / 2 - Real.log ((x₀ - u) ^ 2 + b ^ 2) / 2 : ℝ) : ℂ) -
      Complex.I * ((Real.arctan ((x₁ - u) / b) - Real.arctan ((x₀ - u) / b) : ℝ) : ℂ) := by
  let F : ℝ → ℂ := fun x =>
    ((Real.log ((x - u) ^ 2 + b ^ 2) / 2 : ℝ) : ℂ) - Complex.I * ((Real.arctan ((x - u) / b) : ℝ) : ℂ)
  have hpos : ∀ x : ℝ, 0 < (x - u) ^ 2 + b ^ 2 := fun x => by positivity
  have hderiv : ∀ x : ℝ, HasDerivAt F (((x - u : ℝ) + (b : ℂ) * Complex.I)⁻¹) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => Real.log ((x - u) ^ 2 + b ^ 2) / 2)
        ((x - u) / ((x - u) ^ 2 + b ^ 2)) x := by
      have hd1 : HasDerivAt (fun x : ℝ => (x - u) ^ 2 + b ^ 2) (2 * (x - u)) x := by
        have h0 := (((hasDerivAt_id x).sub_const u).pow 2).add_const (b ^ 2)
        exact h0.congr_deriv (by simp)
      have hd2 := (hd1.log (hpos x).ne').div_const 2
      exact hd2.congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ => Real.arctan ((x - u) / b))
        (b / ((x - u) ^ 2 + b ^ 2)) x := by
      have hd1 : HasDerivAt (fun x : ℝ => (x - u) / b) (1 / b) x :=
        (((hasDerivAt_id x).sub_const u).div_const b).congr_deriv (by ring)
      have hd2 := (Real.hasDerivAt_arctan ((x - u) / b)).comp x hd1
      refine hd2.congr_deriv ?_
      have hp := (hpos x).ne'
      have hdenom : 1 + ((x - u) / b) ^ 2 = ((x - u) ^ 2 + b ^ 2) / b ^ 2 := by
        field_simp
        ring
      rw [hdenom]
      field_simp
    have h1c : HasDerivAt (fun x : ℝ => ((Real.log ((x - u) ^ 2 + b ^ 2) / 2 : ℝ) : ℂ))
        (((x - u) / ((x - u) ^ 2 + b ^ 2) : ℝ) : ℂ) x :=
      h1.ofReal_comp
    have h2c : HasDerivAt (fun x : ℝ => Complex.I * ((Real.arctan ((x - u) / b) : ℝ) : ℂ))
        (Complex.I * ((b / ((x - u) ^ 2 + b ^ 2) : ℝ) : ℂ)) x :=
      h2.ofReal_comp.const_mul Complex.I
    refine (h1c.sub h2c).congr_deriv ?_
    have hne : ((x - u : ℝ) + (b : ℂ) * Complex.I) ≠ 0 := by
      intro h
      have := congrArg Complex.im h
      simp [hb] at this
    have hp : (((x - u) ^ 2 + b ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hpos x).ne'
    push_cast at hne hp ⊢
    rw [← one_div, eq_div_iff hne]
    field_simp [hp]
    ring_nf
    simp [Complex.I_sq]
  have hcont : Continuous (fun x : ℝ => ((x - u : ℝ) + (b : ℂ) * Complex.I)⁻¹) := by
    refine Continuous.inv₀ (by fun_prop) fun x h => ?_
    have := congrArg Complex.im h
    simp [hb] at this
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x) (hcont.intervalIntegrable x₀ x₁)]
  simp only [F]
  push_cast
  ring

private lemma vert_inv_integral (a v y₀ y₁ : ℝ) (ha : a ≠ 0) :
    Complex.I * (∫ y in y₀..y₁, ((a : ℂ) + ((y - v : ℝ) : ℂ) * Complex.I)⁻¹) =
      ((Real.log (a ^ 2 + (y₁ - v) ^ 2) / 2 - Real.log (a ^ 2 + (y₀ - v) ^ 2) / 2 : ℝ) : ℂ) +
      Complex.I * ((Real.arctan ((y₁ - v) / a) - Real.arctan ((y₀ - v) / a) : ℝ) : ℂ) := by
  let F : ℝ → ℂ := fun y =>
    ((Real.log (a ^ 2 + (y - v) ^ 2) / 2 : ℝ) : ℂ) + Complex.I * ((Real.arctan ((y - v) / a) : ℝ) : ℂ)
  have hpos : ∀ y : ℝ, 0 < a ^ 2 + (y - v) ^ 2 := fun y => by positivity
  have hderiv : ∀ y : ℝ, HasDerivAt F (Complex.I * ((a : ℂ) + ((y - v : ℝ) : ℂ) * Complex.I)⁻¹) y := by
    intro y
    have h1 : HasDerivAt (fun y : ℝ => Real.log (a ^ 2 + (y - v) ^ 2) / 2)
        ((y - v) / (a ^ 2 + (y - v) ^ 2)) y := by
      have hd1 : HasDerivAt (fun y : ℝ => a ^ 2 + (y - v) ^ 2) (2 * (y - v)) y := by
        have h0 := (((hasDerivAt_id y).sub_const v).pow 2).const_add (a ^ 2)
        exact h0.congr_deriv (by simp)
      have hd2 := (hd1.log (hpos y).ne').div_const 2
      exact hd2.congr_deriv (by ring)
    have h2 : HasDerivAt (fun y : ℝ => Real.arctan ((y - v) / a))
        (a / (a ^ 2 + (y - v) ^ 2)) y := by
      have hd1 : HasDerivAt (fun y : ℝ => (y - v) / a) (1 / a) y :=
        (((hasDerivAt_id y).sub_const v).div_const a).congr_deriv (by ring)
      have hd2 := (Real.hasDerivAt_arctan ((y - v) / a)).comp y hd1
      refine hd2.congr_deriv ?_
      have hp := (hpos y).ne'
      have hdenom : 1 + ((y - v) / a) ^ 2 = (a ^ 2 + (y - v) ^ 2) / a ^ 2 := by
        field_simp
      rw [hdenom]
      field_simp
    have h1c : HasDerivAt (fun y : ℝ => ((Real.log (a ^ 2 + (y - v) ^ 2) / 2 : ℝ) : ℂ))
        (((y - v) / (a ^ 2 + (y - v) ^ 2) : ℝ) : ℂ) y :=
      h1.ofReal_comp
    have h2c : HasDerivAt (fun y : ℝ => Complex.I * ((Real.arctan ((y - v) / a) : ℝ) : ℂ))
        (Complex.I * ((a / (a ^ 2 + (y - v) ^ 2) : ℝ) : ℂ)) y :=
      h2.ofReal_comp.const_mul Complex.I
    refine (h1c.add h2c).congr_deriv ?_
    have hne : ((a : ℂ) + ((y - v : ℝ) : ℂ) * Complex.I) ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp [ha] at this
    have hp : ((a ^ 2 + (y - v) ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hpos y).ne'
    push_cast at hne hp ⊢
    rw [← div_eq_mul_inv, eq_div_iff hne]
    field_simp [hp]
    ring_nf
    simp [Complex.I_sq]
  have hcont : Continuous (fun y : ℝ => Complex.I * ((a : ℂ) + ((y - v : ℝ) : ℂ) * Complex.I)⁻¹) := by
    refine continuous_const.mul (Continuous.inv₀ (by fun_prop) fun y h => ?_)
    have := congrArg Complex.re h
    simp [ha] at this
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hderiv y) (hcont.intervalIntegrable y₀ y₁)]
  simp only [F]
  push_cast
  ring

private lemma rectIntegral_inv_sub {x₀ x₁ y₀ y₁ : ℝ} {z : ℂ}
    (hx₀ : x₀ < z.re) (hx₁ : z.re < x₁) (hy₀ : y₀ < z.im) (hy₁ : z.im < y₁) :
    rectIntegral (fun w => (w - z)⁻¹) x₀ x₁ y₀ y₁ = 2 * Real.pi * Complex.I := by
  have hrew_h : ∀ (y x : ℝ), ((x : ℂ) + (y : ℂ) * Complex.I - z) =
      ((x - z.re : ℝ) : ℂ) + ((y - z.im : ℝ) : ℂ) * Complex.I := by
    intro y x; apply Complex.ext <;> simp
  have hrew_v : ∀ (x y : ℝ), ((x : ℂ) + (y : ℂ) * Complex.I - z) =
      ((x - z.re : ℝ) : ℂ) + ((y - z.im : ℝ) : ℂ) * Complex.I := by
    intro x y; apply Complex.ext <;> simp
  unfold rectIntegral
  simp_rw [hrew_h, horiz_inv_integral z.re (y₀ - z.im) x₀ x₁ (sub_ne_zero.mpr hy₀.ne),
    horiz_inv_integral z.re (y₁ - z.im) x₀ x₁ (sub_ne_zero.mpr hy₁.ne'),
    vert_inv_integral (x₁ - z.re) z.im y₀ y₁ (sub_ne_zero.mpr hx₁.ne'),
    vert_inv_integral (x₀ - z.re) z.im y₀ y₁ (sub_ne_zero.mpr hx₀.ne)]
  have hp1 : 0 < (x₁ - z.re) / (y₁ - z.im) := div_pos (sub_pos.mpr hx₁) (sub_pos.mpr hy₁)
  have hp2 : (x₁ - z.re) / (y₀ - z.im) < 0 := div_neg_of_pos_of_neg (sub_pos.mpr hx₁) (sub_neg.mpr hy₀)
  have hp3 : (x₀ - z.re) / (y₁ - z.im) < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hx₀) (sub_pos.mpr hy₁)
  have hp4 : 0 < (x₀ - z.re) / (y₀ - z.im) := div_pos_of_neg_of_neg (sub_neg.mpr hx₀) (sub_neg.mpr hy₀)
  have hc1 : Real.arctan ((y₁ - z.im) / (x₁ - z.re)) = Real.pi / 2 - Real.arctan ((x₁ - z.re) / (y₁ - z.im)) := by
    simpa [inv_div] using Real.arctan_inv_of_pos hp1
  have hc2 : Real.arctan ((y₀ - z.im) / (x₁ - z.re)) = -(Real.pi / 2) - Real.arctan ((x₁ - z.re) / (y₀ - z.im)) := by
    simpa [inv_div] using Real.arctan_inv_of_neg hp2
  have hc3 : Real.arctan ((y₁ - z.im) / (x₀ - z.re)) = -(Real.pi / 2) - Real.arctan ((x₀ - z.re) / (y₁ - z.im)) := by
    simpa [inv_div] using Real.arctan_inv_of_neg hp3
  have hc4 : Real.arctan ((y₀ - z.im) / (x₀ - z.re)) = Real.pi / 2 - Real.arctan ((x₀ - z.re) / (y₀ - z.im)) := by
    simpa [inv_div] using Real.arctan_inv_of_pos hp4
  rw [hc1, hc2, hc3, hc4]
  push_cast
  ring

private lemma rectIntegral_div_sub {F : ℂ → ℂ} {x₀ x₁ y₀ y₁ : ℝ} {z : ℂ}
    (hx₀ : x₀ < z.re) (hx₁ : z.re < x₁) (hy₀ : y₀ < z.im) (hy₁ : z.im < y₁)
    (hF : DifferentiableOn ℂ F (Set.Icc x₀ x₁ ×ℂ Set.Icc y₀ y₁)) :
    rectIntegral (fun w => F w / (w - z)) x₀ x₁ y₀ y₁ = 2 * Real.pi * Complex.I * F z := by
  have hx : x₀ ≤ x₁ := (hx₀.trans hx₁).le
  have hy : y₀ ≤ y₁ := (hy₀.trans hy₁).le
  have hnhds : (Set.Icc x₀ x₁ ×ℂ Set.Icc y₀ y₁) ∈ 𝓝 z := by
    have hopen : IsOpen (Set.Ioo x₀ x₁ ×ℂ Set.Ioo y₀ y₁) := isOpen_Ioo.reProdIm isOpen_Ioo
    refine Filter.mem_of_superset (hopen.mem_nhds ⟨⟨hx₀, hx₁⟩, ⟨hy₀, hy₁⟩⟩) ?_
    exact fun w ⟨h1, h2⟩ => ⟨Set.Ioo_subset_Icc_self h1, Set.Ioo_subset_Icc_self h2⟩
  have hdslope : DifferentiableOn ℂ (dslope F z) (Set.uIcc x₀ x₁ ×ℂ Set.uIcc y₀ y₁) := by
    rw [Set.uIcc_of_le hx, Set.uIcc_of_le hy]
    exact (Complex.differentiableOn_dslope hnhds).mpr hF
  have hzero : rectIntegral (dslope F z) x₀ x₁ y₀ y₁ = 0 :=
    rectIntegral_eq_zero_of_differentiableOn hdslope
  have hFcont : ContinuousOn F (Set.Icc x₀ x₁ ×ℂ Set.Icc y₀ y₁) := hF.continuousOn
  have hsub_h : ∀ y ∈ ({y₀, y₁} : Set ℝ),
      (∫ x in x₀..x₁, dslope F z (x + y * Complex.I)) =
      (∫ x in x₀..x₁, F (x + y * Complex.I) / (x + y * Complex.I - z)) -
      F z * (∫ x in x₀..x₁, (x + y * Complex.I - z)⁻¹) := by
    intro y hy_mem
    have hyne : y ≠ z.im := by
      rcases hy_mem with rfl | rfl
      · exact hy₀.ne
      · exact hy₁.ne'
    have hyIcc : y ∈ Set.Icc y₀ y₁ := by
      rcases hy_mem with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
    have hne : ∀ x : ℝ, (x : ℂ) + (y : ℂ) * Complex.I ≠ z := fun x h =>
      hyne (by simpa using congrArg Complex.im h)
    have hcongr : ∀ x ∈ Set.uIcc x₀ x₁, dslope F z (x + y * Complex.I) =
        F (x + y * Complex.I) / (x + y * Complex.I - z) - F z * (x + y * Complex.I - z)⁻¹ := by
      intro x _
      rw [dslope_of_ne _ (hne x), slope_def_field]
      ring
    rw [intervalIntegral.integral_congr hcongr]
    have h1 : IntervalIntegrable (fun x : ℝ => F (x + y * Complex.I) / (x + y * Complex.I - z)) volume x₀ x₁ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hx]
      refine ContinuousOn.div (hFcont.comp (by fun_prop) fun x hx' => ⟨by simpa using hx', by simpa using hyIcc⟩)
        (by fun_prop) fun x _ => sub_ne_zero.mpr (hne x)
    have h2 : IntervalIntegrable (fun x : ℝ => F z * (x + y * Complex.I - z)⁻¹) volume x₀ x₁ := by
      refine ContinuousOn.intervalIntegrable ?_
      refine continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun x _ => sub_ne_zero.mpr (hne x))
    rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul]
  have hsub_v : ∀ x ∈ ({x₀, x₁} : Set ℝ),
      (∫ y in y₀..y₁, dslope F z (x + y * Complex.I)) =
      (∫ y in y₀..y₁, F (x + y * Complex.I) / (x + y * Complex.I - z)) -
      F z * (∫ y in y₀..y₁, (x + y * Complex.I - z)⁻¹) := by
    intro x hx_mem
    have hxne : x ≠ z.re := by
      rcases hx_mem with rfl | rfl
      · exact hx₀.ne
      · exact hx₁.ne'
    have hxIcc : x ∈ Set.Icc x₀ x₁ := by
      rcases hx_mem with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
    have hne : ∀ y : ℝ, (x : ℂ) + (y : ℂ) * Complex.I ≠ z := fun y h =>
      hxne (by simpa using congrArg Complex.re h)
    have hcongr : ∀ y ∈ Set.uIcc y₀ y₁, dslope F z (x + y * Complex.I) =
        F (x + y * Complex.I) / (x + y * Complex.I - z) - F z * (x + y * Complex.I - z)⁻¹ := by
      intro y _
      rw [dslope_of_ne _ (hne y), slope_def_field]
      ring
    rw [intervalIntegral.integral_congr hcongr]
    have h1 : IntervalIntegrable (fun y : ℝ => F (x + y * Complex.I) / (x + y * Complex.I - z)) volume y₀ y₁ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hy]
      refine ContinuousOn.div (hFcont.comp (by fun_prop) fun y hy' => ⟨by simpa using hxIcc, by simpa using hy'⟩)
        (by fun_prop) fun y _ => sub_ne_zero.mpr (hne y)
    have h2 : IntervalIntegrable (fun y : ℝ => F z * (x + y * Complex.I - z)⁻¹) volume y₀ y₁ := by
      refine ContinuousOn.intervalIntegrable ?_
      refine continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun y _ => sub_ne_zero.mpr (hne y))
    rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul]
  have hlin : rectIntegral (dslope F z) x₀ x₁ y₀ y₁ =
      rectIntegral (fun w => F w / (w - z)) x₀ x₁ y₀ y₁ -
      F z * rectIntegral (fun w => (w - z)⁻¹) x₀ x₁ y₀ y₁ := by
    unfold rectIntegral
    rw [hsub_h y₀ (by simp), hsub_h y₁ (by simp), hsub_v x₁ (by simp), hsub_v x₀ (by simp)]
    ring
  rw [hzero, rectIntegral_inv_sub hx₀ hx₁ hy₀ hy₁] at hlin
  linear_combination -hlin

/-! ### Section 2D: Removable singularity for `F1' ∈ L²(D1)` -/

private lemma rect_subset_ball {w : ℂ}
    (hw : w ∈ Set.Icc (-1 / 2 : ℝ) (7 / 8) ×ℂ Set.Icc (-1 / 4 : ℝ) (1 / 4)) :
    w ∈ Metric.ball (0 : ℂ) 1 := by
  rcases hw with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
  rw [Metric.mem_ball, dist_zero_right]
  have hsq : ‖w‖ ^ 2 < 1 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    nlinarith
  nlinarith [norm_nonneg w]

private lemma mem_D1_of_rect_of_im_ne_zero {w : ℂ}
    (hw : w ∈ Set.Icc (-1 / 2 : ℝ) (7 / 8) ×ℂ Set.Icc (-1 / 4 : ℝ) (1 / 4)) (him : w.im ≠ 0) :
    w ∈ D1 :=
  ⟨rect_subset_ball hw, fun hc => him (mem_cantorComplex_iff.mp hc).2⟩

private lemma mem_D1_of_rect_of_re_lt {w : ℂ}
    (hw : w ∈ Set.Icc (-1 / 2 : ℝ) (7 / 8) ×ℂ Set.Icc (-1 / 4 : ℝ) (1 / 4)) (hre : w.re < 1 / 4) :
    w ∈ D1 := by
  refine ⟨rect_subset_ball hw, fun hc => ?_⟩
  rcases (mem_cantorComplex_iff.mp hc).1 with ⟨ω, hω⟩
  have := (cantorMap_mem_Icc ω).1
  linarith

private lemma mem_D1_of_rect_of_re_gt {w : ℂ}
    (hw : w ∈ Set.Icc (-1 / 2 : ℝ) (7 / 8) ×ℂ Set.Icc (-1 / 4 : ℝ) (1 / 4)) (hre : 3 / 4 < w.re) :
    w ∈ D1 := by
  refine ⟨rect_subset_ball hw, fun hc => ?_⟩
  rcases (mem_cantorComplex_iff.mp hc).1 with ⟨ω, hω⟩
  have := (cantorMap_mem_Icc ω).2
  linarith

private lemma differentiableOn_rect_cauchy {F1 : ℂ → ℂ} (hF1 : DifferentiableOn ℂ F1 D1) :
    DifferentiableOn ℂ
      (fun z => (2 * Real.pi * Complex.I)⁻¹ *
        rectIntegral (fun w => F1 w / (w - z)) (-1 / 2) (7 / 8) (-1 / 4) (1 / 4))
      (Set.Ioo (-1 / 2 : ℝ) (7 / 8) ×ℂ Set.Ioo (-1 / 4 : ℝ) (1 / 4)) := by
  intro z₀ hz₀
  rcases hz₀ with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
  have hF1cont : ContinuousOn F1 D1 := hF1.continuousOn
  have hdiff_h : ∀ y : ℝ, y = -1 / 4 ∨ y = 1 / 4 →
      DifferentiableAt ℂ (fun z => ∫ x in (-1 / 2 : ℝ)..(7 / 8), F1 (x + y * Complex.I) / ((x + y * Complex.I) - z)) z₀ := by
    intro y hy
    have hmem : ∀ x ∈ Set.Icc (-1 / 2 : ℝ) (7 / 8), (x : ℂ) + (y : ℂ) * Complex.I ∈ D1 := fun x hx => by
      refine mem_D1_of_rect_of_im_ne_zero ⟨by simpa using hx, ?_⟩ ?_
      · rcases hy with rfl | rfl <;> simp <;> norm_num
      · rcases hy with rfl | rfl <;> simp
    have hcont : ContinuousOn (fun x : ℝ => F1 (x + y * Complex.I)) (Set.Icc (-1 / 2) (7 / 8)) :=
      hF1cont.comp (by fun_prop) hmem
    rcases isCompact_Icc.exists_bound_of_continuousOn hcont with ⟨M, hM⟩
    have hM0 : 0 ≤ max M 0 := le_max_right _ _
    let r : ℝ := |y - z₀.im| / 2
    have hr : 0 < r := by
      dsimp [r]
      rcases hy with rfl | rfl
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have heq : (fun z => ∫ x in (-1 / 2 : ℝ)..(7 / 8), F1 (x + y * Complex.I) / ((x + y * Complex.I) - z)) =
        (fun z => ∫ x, F1 (x + y * Complex.I) / ((x + y * Complex.I) - z) ∂(volume.restrict (Set.Ioc (-1 / 2 : ℝ) (7 / 8)))) := by
      ext z
      exact intervalIntegral.integral_of_le (by norm_num)
    rw [heq]
    have : IsFiniteMeasure (volume.restrict (Set.Ioc (-1 / 2 : ℝ) (7 / 8))) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    refine (hasDerivAt_cauchy_integral (volume.restrict (Set.Ioc (-1 / 2 : ℝ) (7 / 8)))
      (φ := fun x : ℝ => F1 (x + y * Complex.I)) (γ := fun x : ℝ => (x : ℂ) + (y : ℂ) * Complex.I)
      hr hM0
      ((hcont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      (by fun_prop) ?_ ?_).differentiableAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact (hM x (Set.Ioc_subset_Icc_self hx)).trans (le_max_left _ _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x _
      have h1 : |y - z₀.im| = |((x : ℂ) + (y : ℂ) * Complex.I - z₀).im| := by simp
      have h2 := Complex.abs_im_le_norm ((x : ℂ) + (y : ℂ) * Complex.I - z₀)
      dsimp [r]
      linarith
  have hdiff_v : ∀ x : ℝ, x = -1 / 2 ∨ x = 7 / 8 →
      DifferentiableAt ℂ (fun z => ∫ y in (-1 / 4 : ℝ)..(1 / 4), F1 (x + y * Complex.I) / ((x + y * Complex.I) - z)) z₀ := by
    intro x hx
    have hmem : ∀ y ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4), (x : ℂ) + (y : ℂ) * Complex.I ∈ D1 := fun y hy => by
      rcases hx with rfl | rfl
      · exact mem_D1_of_rect_of_re_lt ⟨by simp; norm_num, by simpa using hy⟩ (by simp; norm_num)
      · exact mem_D1_of_rect_of_re_gt ⟨by simp; norm_num, by simpa using hy⟩ (by simp; norm_num)
    have hcont : ContinuousOn (fun y : ℝ => F1 (x + y * Complex.I)) (Set.Icc (-1 / 4) (1 / 4)) :=
      hF1cont.comp (by fun_prop) hmem
    rcases isCompact_Icc.exists_bound_of_continuousOn hcont with ⟨M, hM⟩
    have hM0 : 0 ≤ max M 0 := le_max_right _ _
    let r : ℝ := |x - z₀.re| / 2
    have hr : 0 < r := by
      dsimp [r]
      rcases hx with rfl | rfl
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have heq : (fun z => ∫ y in (-1 / 4 : ℝ)..(1 / 4), F1 (x + y * Complex.I) / ((x + y * Complex.I) - z)) =
        (fun z => ∫ y, F1 (x + y * Complex.I) / ((x + y * Complex.I) - z) ∂(volume.restrict (Set.Ioc (-1 / 4 : ℝ) (1 / 4)))) := by
      ext z
      exact intervalIntegral.integral_of_le (by norm_num)
    rw [heq]
    have : IsFiniteMeasure (volume.restrict (Set.Ioc (-1 / 4 : ℝ) (1 / 4))) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    refine (hasDerivAt_cauchy_integral (volume.restrict (Set.Ioc (-1 / 4 : ℝ) (1 / 4)))
      (φ := fun y : ℝ => F1 (x + y * Complex.I)) (γ := fun y : ℝ => (x : ℂ) + (y : ℂ) * Complex.I)
      hr hM0
      ((hcont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      (by fun_prop) ?_ ?_).differentiableAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      exact (hM y (Set.Ioc_subset_Icc_self hy)).trans (le_max_left _ _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y _
      have h1 : |x - z₀.re| = |((x : ℂ) + (y : ℂ) * Complex.I - z₀).re| := by simp
      have h2 := Complex.abs_re_le_norm ((x : ℂ) + (y : ℂ) * Complex.I - z₀)
      dsimp [r]
      linarith
  have hd : DifferentiableAt ℂ (fun z => (2 * Real.pi * Complex.I)⁻¹ *
      rectIntegral (fun w => F1 w / (w - z)) (-1 / 2) (7 / 8) (-1 / 4) (1 / 4)) z₀ := by
    unfold rectIntegral
    exact (((((hdiff_h (-1 / 4) (Or.inl rfl)).sub (hdiff_h (1 / 4) (Or.inr rfl))).add
      ((hdiff_v (7 / 8) (Or.inr rfl)).const_mul Complex.I)).sub
      ((hdiff_v (-1 / 2) (Or.inl rfl)).const_mul Complex.I)).const_mul _)
  exact hd.differentiableWithinAt

private lemma rectIntegral_eq_small_box {F1 : ℂ → ℂ} (hF1 : DifferentiableOn ℂ F1 D1)
    {z : ℂ} (hz : z ∈ Set.Ioo (-1 / 2 : ℝ) (7 / 8) ×ℂ Set.Ioo (-1 / 4 : ℝ) (1 / 4))
    (hzim : z.im ≠ 0) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < min (1 / 8 : ℝ) (|z.im| / 2)) :
    rectIntegral (fun w => F1 w / (w - z)) (-1 / 2) (7 / 8) (-1 / 4) (1 / 4) -
      2 * Real.pi * Complex.I * F1 z =
      rectIntegral (fun w => F1 w / (w - z)) (1 / 8) (13 / 16) (-ε) ε := by
  rcases hz with ⟨⟨hzx0, hzx1⟩, ⟨hzy0, hzy1⟩⟩
  have hε8 : ε < 1 / 8 := lt_of_lt_of_le hε1 (min_le_left _ _)
  have hεz : ε < |z.im| / 2 := lt_of_lt_of_le hε1 (min_le_right _ _)
  let g : ℂ → ℂ := fun w => F1 w / (w - z)
  have hF1cont : ContinuousOn F1 D1 := hF1.continuousOn
  have hg_diff : ∀ S : Set ℂ, S ⊆ D1 → z ∉ S → DifferentiableOn ℂ g S := fun S hSD hzS =>
    (hF1.mono hSD).div (differentiableOn_id.sub (differentiableOn_const z))
      (fun w hw => sub_ne_zero.mpr fun h => hzS (h ▸ hw))
  have hint_v : ∀ (x y₀ y₁ : ℝ), (x = -1 / 2 ∨ x = 7 / 8) → -1 / 4 ≤ y₀ → y₀ ≤ y₁ → y₁ ≤ 1 / 4 →
      IntervalIntegrable (fun y : ℝ => g (x + y * Complex.I)) volume y₀ y₁ := by
    intro x y₀ y₁ hx hy0 hy01 hy1
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hy01]
    have hsub : (fun y : ℝ => (x : ℂ) + (y : ℂ) * Complex.I) '' Set.Icc y₀ y₁ ⊆ D1 := by
      rintro _ ⟨y, ⟨h1, h2⟩, rfl⟩
      rcases hx with rfl | rfl
      · exact mem_D1_of_rect_of_re_lt ⟨by simp; norm_num, by simp; constructor <;> linarith⟩ (by simp; norm_num)
      · exact mem_D1_of_rect_of_re_gt ⟨by simp; norm_num, by simp; constructor <;> linarith⟩ (by simp; norm_num)
    refine (hF1cont.comp (by fun_prop) fun y hy => hsub ⟨y, hy, rfl⟩).div (by fun_prop) fun y _ h => ?_
    have hre := congrArg Complex.re (sub_eq_zero.mp h)
    rcases hx with rfl | rfl <;> simp at hre <;> linarith
  have hint_h : ∀ (y x₀ x₁ : ℝ), (y = -ε ∨ y = ε) → -1 / 2 ≤ x₀ → x₀ ≤ x₁ → x₁ ≤ 7 / 8 →
      IntervalIntegrable (fun x : ℝ => g (x + y * Complex.I)) volume x₀ x₁ := by
    intro y x₀ x₁ hy hx0 hx01 hx1
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hx01]
    have hyne : y ≠ 0 := by rcases hy with rfl | rfl <;> linarith
    have hynez : y ≠ z.im := by
      intro h
      have habs : |z.im| = |y| := congrArg abs h.symm
      rcases hy with rfl | rfl
      · rw [abs_neg, abs_of_pos hε0] at habs; linarith
      · rw [abs_of_pos hε0] at habs; linarith
    have hsub : (fun x : ℝ => (x : ℂ) + (y : ℂ) * Complex.I) '' Set.Icc x₀ x₁ ⊆ D1 := by
      rintro _ ⟨x, ⟨h1, h2⟩, rfl⟩
      refine mem_D1_of_rect_of_im_ne_zero ⟨by simp; constructor <;> linarith, by simp; rcases hy with rfl | rfl <;> constructor <;> linarith⟩ (by simpa using hyne)
    refine (hF1cont.comp (by fun_prop) fun x hx => hsub ⟨x, hx, rfl⟩).div (by fun_prop) fun x _ h => ?_
    have him := congrArg Complex.im (sub_eq_zero.mp h)
    simp at him
    exact hynez him
  have hsplit1 := rectIntegral_split_y (g := g) (x₀ := -1 / 2) (x₁ := 7 / 8)
    (y₀ := -1 / 4) (ym := -ε) (y₁ := 1 / 4)
    (hint_v _ _ _ (Or.inl rfl) le_rfl (by linarith) (by linarith))
    (hint_v _ _ _ (Or.inl rfl) (by linarith) (by linarith) le_rfl)
    (hint_v _ _ _ (Or.inr rfl) le_rfl (by linarith) (by linarith))
    (hint_v _ _ _ (Or.inr rfl) (by linarith) (by linarith) le_rfl)
  have hsplit2 := rectIntegral_split_y (g := g) (x₀ := -1 / 2) (x₁ := 7 / 8)
    (y₀ := -ε) (ym := ε) (y₁ := 1 / 4)
    (hint_v _ _ _ (Or.inl rfl) (by linarith) (by linarith) (by linarith))
    (hint_v _ _ _ (Or.inl rfl) (by linarith) (by linarith) le_rfl)
    (hint_v _ _ _ (Or.inr rfl) (by linarith) (by linarith) (by linarith))
    (hint_v _ _ _ (Or.inr rfl) (by linarith) (by linarith) le_rfl)
  have hsplit3 := rectIntegral_split_x (g := g) (x₀ := -1 / 2) (xm := 1 / 8) (x₁ := 7 / 8)
    (y₀ := -ε) (y₁ := ε)
    (hint_h _ _ _ (Or.inl rfl) le_rfl (by norm_num) (by norm_num))
    (hint_h _ _ _ (Or.inl rfl) (by norm_num) (by norm_num) le_rfl)
    (hint_h _ _ _ (Or.inr rfl) le_rfl (by norm_num) (by norm_num))
    (hint_h _ _ _ (Or.inr rfl) (by norm_num) (by norm_num) le_rfl)
  have hsplit4 := rectIntegral_split_x (g := g) (x₀ := 1 / 8) (xm := 13 / 16) (x₁ := 7 / 8)
    (y₀ := -ε) (y₁ := ε)
    (hint_h _ _ _ (Or.inl rfl) (by norm_num) (by norm_num) (by norm_num))
    (hint_h _ _ _ (Or.inl rfl) (by norm_num) (by norm_num) le_rfl)
    (hint_h _ _ _ (Or.inr rfl) (by norm_num) (by norm_num) (by norm_num))
    (hint_h _ _ _ (Or.inr rfl) (by norm_num) (by norm_num) le_rfl)
  have hleft_zero : rectIntegral g (-1 / 2) (1 / 8) (-ε) ε = 0 := by
    refine rectIntegral_eq_zero_of_differentiableOn ?_
    rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by linarith)]
    refine hg_diff _ (fun w ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ =>
      mem_D1_of_rect_of_re_lt ⟨⟨hx1, by linarith⟩, ⟨by linarith, by linarith⟩⟩ (by linarith)) ?_
    rintro ⟨_, ⟨hy1, hy2⟩⟩
    have : |z.im| ≤ ε := abs_le.mpr ⟨hy1, hy2⟩
    linarith
  have hright_zero : rectIntegral g (13 / 16) (7 / 8) (-ε) ε = 0 := by
    refine rectIntegral_eq_zero_of_differentiableOn ?_
    rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by linarith)]
    refine hg_diff _ (fun w ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ =>
      mem_D1_of_rect_of_re_gt ⟨⟨by linarith, hx2⟩, ⟨by linarith, by linarith⟩⟩ (by linarith)) ?_
    rintro ⟨_, ⟨hy1, hy2⟩⟩
    have : |z.im| ≤ ε := abs_le.mpr ⟨hy1, hy2⟩
    linarith
  have htop_bot : rectIntegral g (-1 / 2) (7 / 8) (-1 / 4) (-ε) +
      rectIntegral g (-1 / 2) (7 / 8) ε (1 / 4) = 2 * Real.pi * Complex.I * F1 z := by
    rcases lt_or_gt_of_ne hzim with hlt | hgt
    · have habs : |z.im| = -z.im := abs_of_neg hlt
      have htop_zero : rectIntegral g (-1 / 2) (7 / 8) ε (1 / 4) = 0 := by
        refine rectIntegral_eq_zero_of_differentiableOn ?_
        rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by linarith)]
        refine hg_diff _ (fun w ⟨hx, ⟨hy1, hy2⟩⟩ =>
          mem_D1_of_rect_of_im_ne_zero ⟨hx, ⟨by linarith, hy2⟩⟩ (by linarith)) ?_
        rintro ⟨_, ⟨hy1, _⟩⟩; linarith
      have hbot_val : rectIntegral g (-1 / 2) (7 / 8) (-1 / 4) (-ε) = 2 * Real.pi * Complex.I * F1 z :=
        rectIntegral_div_sub hzx0 hzx1 hzy0 (by linarith)
          (hF1.mono fun w ⟨hx, ⟨hy1, hy2⟩⟩ =>
            mem_D1_of_rect_of_im_ne_zero ⟨hx, ⟨hy1, by linarith⟩⟩ (by linarith))
      rw [htop_zero, hbot_val, add_zero]
    · have habs : |z.im| = z.im := abs_of_pos hgt
      have hbot_zero : rectIntegral g (-1 / 2) (7 / 8) (-1 / 4) (-ε) = 0 := by
        refine rectIntegral_eq_zero_of_differentiableOn ?_
        rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by linarith)]
        refine hg_diff _ (fun w ⟨hx, ⟨hy1, hy2⟩⟩ =>
          mem_D1_of_rect_of_im_ne_zero ⟨hx, ⟨hy1, by linarith⟩⟩ (by linarith)) ?_
        rintro ⟨_, ⟨_, hy2⟩⟩; linarith
      have htop_val : rectIntegral g (-1 / 2) (7 / 8) ε (1 / 4) = 2 * Real.pi * Complex.I * F1 z :=
        rectIntegral_div_sub hzx0 hzx1 (by linarith) hzy1
          (hF1.mono fun w ⟨hx, ⟨hy1, hy2⟩⟩ =>
            mem_D1_of_rect_of_im_ne_zero ⟨hx, ⟨by linarith, hy2⟩⟩ (by linarith))
      rw [hbot_zero, htop_val, zero_add]
  change rectIntegral g (-1 / 2) (7 / 8) (-1 / 4) (1 / 4) - 2 * Real.pi * Complex.I * F1 z =
    rectIntegral g (1 / 8) (13 / 16) (-ε) ε
  rw [hsplit1, hsplit2, hsplit3, hsplit4, hleft_zero, hright_zero]
  linear_combination htop_bot

private lemma real_le_inv_add_mul_sq {u lam : ℝ} (hu : 0 ≤ u) (hlam : 0 < lam) :
    u ≤ lam⁻¹ + lam * u ^ 2 := by
  by_cases h : u ≤ lam⁻¹
  · linarith [mul_nonneg hlam.le (sq_nonneg u)]
  · push Not at h
    have h1 : 1 ≤ lam * u := by
      have hlt : 1 < lam * u := by
        have := mul_lt_mul_of_pos_left h hlam
        rwa [mul_inv_cancel₀ hlam.ne'] at this
      exact hlt.le
    have h2 : u ≤ lam * u ^ 2 := by
      calc u = 1 * u := (one_mul u).symm
        _ ≤ (lam * u) * u := mul_le_mul_of_nonneg_right h1 hu
        _ = lam * u ^ 2 := by ring
    linarith [inv_nonneg.mpr hlam.le]

private lemma norm_rectIntegral_small_box_bound {F1 : ℂ → ℂ} (hF1 : DifferentiableOn ℂ F1 D1)
    (hL2 : (∫⁻ w in D1, ENNReal.ofReal (‖deriv F1 w‖ ^ 2) ∂volume) < ⊤)
    {z : ℂ} (_hz : z ∈ Set.Ioo (-1 / 2 : ℝ) (7 / 8) ×ℂ Set.Ioo (-1 / 4 : ℝ) (1 / 4))
    (hzim : z.im ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε < min (1 / 8 : ℝ) (|z.im| / 2) →
      ‖rectIntegral (fun w => F1 w / (w - z)) (1 / 8) (13 / 16) (-ε) ε‖ ≤ C * Real.sqrt ε := by
  let ε₀ : ℝ := min (1 / 8 : ℝ) (|z.im| / 2)
  have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (by positivity)
  have hε₀_le8 : ε₀ ≤ 1 / 8 := min_le_left _ _
  have hε₀_lez : ε₀ ≤ |z.im| / 2 := min_le_right _ _
  let h : ℂ → ℂ := fun w => F1 w / (w - z)
  have hF1cont : ContinuousOn F1 D1 := hF1.continuousOn
  have hF1'cont : ContinuousOn (deriv F1) D1 := (hF1.deriv isOpen_D1).continuousOn
  have hdist : ∀ w : ℂ, |w.im| ≤ ε₀ → ε₀ ≤ ‖w - z‖ := fun w hw => by
    have h1 : ε₀ ≤ |w.im - z.im| := by
      have htri : |z.im| ≤ |w.im| + |w.im - z.im| := by
        calc |z.im| = |w.im - (w.im - z.im)| := by ring_nf
          _ ≤ |w.im| + |w.im - z.im| := abs_sub _ _
      linarith
    exact h1.trans (by simpa using Complex.abs_im_le_norm (w - z))
  -- Bounds on the two vertical sides x = 1/8 and x = 13/16 on [-ε₀, ε₀]
  have hcont_left : ContinuousOn (fun y : ℝ => h ((1 / 8 : ℝ) + y * Complex.I)) (Set.Icc (-ε₀) ε₀) := by
    refine (hF1cont.comp (by fun_prop) fun y hy => mem_D1_of_rect_of_re_lt
      ⟨by simp; norm_num, by simp; constructor <;> linarith [hy.1, hy.2]⟩ (by simp; norm_num)).div
      (by fun_prop) fun y hy heq => ?_
    have := hdist ((1 / 8 : ℝ) + y * Complex.I) (by simpa [abs_le] using hy)
    rw [heq, norm_zero] at this; linarith
  have hcont_right : ContinuousOn (fun y : ℝ => h ((13 / 16 : ℝ) + y * Complex.I)) (Set.Icc (-ε₀) ε₀) := by
    refine (hF1cont.comp (by fun_prop) fun y hy => mem_D1_of_rect_of_re_gt
      ⟨by simp; norm_num, by simp; constructor <;> linarith [hy.1, hy.2]⟩ (by simp; norm_num)).div
      (by fun_prop) fun y hy heq => ?_
    have := hdist ((13 / 16 : ℝ) + y * Complex.I) (by simpa [abs_le] using hy)
    rw [heq, norm_zero] at this; linarith
  rcases isCompact_Icc.exists_bound_of_continuousOn hcont_left with ⟨ML, hML⟩
  rcases isCompact_Icc.exists_bound_of_continuousOn hcont_right with ⟨MR, hMR⟩
  let M1 : ℝ := max (max ML MR) 0
  have hM1_nonneg : 0 ≤ M1 := le_max_right _ _
  -- Bound on F1(x + ε₀ * I) for x ∈ [1/8, 13/16]
  have hcont_top : ContinuousOn (fun x : ℝ => F1 (x + ε₀ * Complex.I)) (Set.Icc (1 / 8) (13 / 16)) :=
    hF1cont.comp (by fun_prop) fun x hx => mem_D1_of_rect_of_im_ne_zero
      ⟨by simp; constructor <;> linarith [hx.1, hx.2], by simp; constructor <;> linarith⟩
      (by simp [hε₀_pos.ne'])
  rcases isCompact_Icc.exists_bound_of_continuousOn hcont_top with ⟨M2raw, hM2raw⟩
  let M2 : ℝ := max M2raw 0
  have hM2_nonneg : 0 ≤ M2 := le_max_right _ _
  let I2 : ℝ := (∫⁻ w in D1, ENNReal.ofReal (‖deriv F1 w‖ ^ 2) ∂volume).toReal
  have hI2_nonneg : 0 ≤ I2 := ENNReal.toReal_nonneg
  have hI2_eq : ∫⁻ w in D1, ENNReal.ofReal (‖deriv F1 w‖ ^ 2) ∂volume = ENNReal.ofReal I2 :=
    (ENNReal.ofReal_toReal hL2.ne).symm
  -- Constant C
  let C : ℝ := 4 * M1 * Real.sqrt ε₀ +
    ε₀⁻¹ * (2 * (13 / 16 - 1 / 8) + I2) +
    2 * ε₀⁻¹ ^ 2 * Real.sqrt ε₀ * (M2 * (13 / 16 - 1 / 8) + ((13 / 16 - 1 / 8) * (2 * ε₀) + I2))
  refine ⟨C, by positivity, fun ε hε_pos hε_lt => ?_⟩
  have hε_le : ε ≤ ε₀ := hε_lt.le
  have hsqrt_le : Real.sqrt ε ≤ Real.sqrt ε₀ := Real.sqrt_le_sqrt hε_le
  have hε_eq_sq : ε = Real.sqrt ε * Real.sqrt ε := (Real.mul_self_sqrt hε_pos.le).symm
  -- Vertical sides estimate
  have hV_right : ‖Complex.I * ∫ y in (-ε)..ε, h ((13 / 16 : ℝ) + y * Complex.I)‖ ≤ 2 * ε * M1 := by
    rw [norm_mul, Complex.norm_I, one_mul]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := -ε) (b := ε) (C := M1)
      (f := fun y : ℝ => h ((13 / 16 : ℝ) + y * Complex.I)) fun y hy => by
        rw [Set.uIoc_of_le (by linarith)] at hy
        exact (hMR y ⟨by linarith [hy.1], by linarith [hy.2]⟩).trans
          ((le_max_right ML MR).trans (le_max_left _ _))
    calc ‖∫ y in (-ε)..ε, h ((13 / 16 : ℝ) + y * Complex.I)‖
        ≤ M1 * |ε - -ε| := hle
      _ = 2 * ε * M1 := by rw [show ε - -ε = 2 * ε by ring, abs_of_pos (by positivity)]; ring
  have hV_left : ‖Complex.I * ∫ y in (-ε)..ε, h ((1 / 8 : ℝ) + y * Complex.I)‖ ≤ 2 * ε * M1 := by
    rw [norm_mul, Complex.norm_I, one_mul]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := -ε) (b := ε) (C := M1)
      (f := fun y : ℝ => h ((1 / 8 : ℝ) + y * Complex.I)) fun y hy => by
        rw [Set.uIoc_of_le (by linarith)] at hy
        exact (hML y ⟨by linarith [hy.1], by linarith [hy.2]⟩).trans
          ((le_max_left ML MR).trans (le_max_left _ _))
    calc ‖∫ y in (-ε)..ε, h ((1 / 8 : ℝ) + y * Complex.I)‖
        ≤ M1 * |ε - -ε| := hle
      _ = 2 * ε * M1 := by rw [show ε - -ε = 2 * ε by ring, abs_of_pos (by positivity)]; ring
  -- Horizontal sides estimate
  have hH_cont_bot : ContinuousOn (fun x : ℝ => h (x + (-ε : ℝ) * Complex.I)) (Set.Icc (1 / 8) (13 / 16)) := by
    refine (hF1cont.comp (by fun_prop) fun x hx => mem_D1_of_rect_of_im_ne_zero
      ⟨by simp; constructor <;> linarith [hx.1, hx.2], by simp; constructor <;> linarith⟩
      (by simp [hε_pos.ne'])).div (by fun_prop) fun x _ heq => ?_
    have := hdist (x + (-ε : ℝ) * Complex.I) (by simp [abs_of_pos hε_pos, hε_le])
    rw [heq, norm_zero] at this; linarith
  have hH_cont_top : ContinuousOn (fun x : ℝ => h (x + (ε : ℝ) * Complex.I)) (Set.Icc (1 / 8) (13 / 16)) := by
    refine (hF1cont.comp (by fun_prop) fun x hx => mem_D1_of_rect_of_im_ne_zero
      ⟨by simp; constructor <;> linarith [hx.1, hx.2], by simp; constructor <;> linarith⟩
      (by simp [hε_pos.ne'])).div (by fun_prop) fun x _ heq => ?_
    have := hdist (x + (ε : ℝ) * Complex.I) (by simp [abs_of_pos hε_pos, hε_le])
    rw [heq, norm_zero] at this; linarith
  have hH_sub : (∫ x in (1 / 8 : ℝ)..(13 / 16), h (x + (-ε : ℝ) * Complex.I)) -
      (∫ x in (1 / 8 : ℝ)..(13 / 16), h (x + (ε : ℝ) * Complex.I)) =
      ∫ x in Set.Ioc (1 / 8 : ℝ) (13 / 16), (h (x + (-ε : ℝ) * Complex.I) - h (x + (ε : ℝ) * Complex.I)) := by
    rw [← intervalIntegral.integral_sub
      (hH_cont_bot.intervalIntegrable_of_Icc (by norm_num))
      (hH_cont_top.intervalIntegrable_of_Icc (by norm_num)),
      intervalIntegral.integral_of_le (by norm_num)]
  -- Pointwise bound for x ∈ Ioc (1/8) (13/16) \ cantorReal in ℝ≥0∞
  let fnorm : ℂ → ℝ≥0∞ := fun w => ENNReal.ofReal ‖deriv F1 w‖
  have hpt : ∀ x ∈ Set.Ioc (1 / 8 : ℝ) (13 / 16) \ cantorReal,
      ENNReal.ofReal ‖h (x + (-ε : ℝ) * Complex.I) - h (x + (ε : ℝ) * Complex.I)‖ ≤
      ENNReal.ofReal ε₀⁻¹ * (∫⁻ y in Set.Ioc (-ε) ε, fnorm (x + y * Complex.I) ∂volume) +
      ENNReal.ofReal (2 * ε * ε₀⁻¹ ^ 2 * M2) +
      ENNReal.ofReal (2 * ε * ε₀⁻¹ ^ 2) * (∫⁻ t in Set.Ioc (-ε₀) ε₀, fnorm (x + t * Complex.I) ∂volume) := by
    intro x ⟨hxIoc, hxC⟩
    have hxIcc : x ∈ Set.Icc (1 / 8 : ℝ) (13 / 16) := Set.Ioc_subset_Icc_self hxIoc
    have hseg_D1 : ∀ y ∈ Set.Icc (-ε₀) ε₀, (x : ℂ) + (y : ℂ) * Complex.I ∈ D1 := fun y hy => by
      refine ⟨rect_subset_ball ⟨by simp; constructor <;> linarith [hxIcc.1, hxIcc.2],
        by simp; constructor <;> linarith [hy.1, hy.2]⟩, fun hc => ?_⟩
      exact hxC (by simpa using (mem_cantorComplex_iff.mp hc).1)
    have hF_vert_deriv : ∀ y ∈ Set.Icc (-ε₀) ε₀,
        HasDerivAt (fun t : ℝ => F1 ((x : ℂ) + (t : ℂ) * Complex.I))
          (Complex.I * deriv F1 ((x : ℂ) + (y : ℂ) * Complex.I)) y := by
      intro y hy
      have hdF : HasFDerivAt F1
          ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
            (deriv F1 ((x : ℂ) + (y : ℂ) * Complex.I))).restrictScalars ℝ)
          ((x : ℂ) + (y : ℂ) * Complex.I) :=
        (hF1.differentiableAt (isOpen_D1.mem_nhds (hseg_D1 y hy))).hasDerivAt.hasFDerivAt.restrictScalars ℝ
      have hdline : HasDerivAt (fun t : ℝ => (x : ℂ) + (t : ℂ) * Complex.I) Complex.I y := by
        simpa using ((hasDerivAt_id y).ofReal_comp.mul_const Complex.I).const_add (x : ℂ)
      have hcomp := hdF.comp_hasDerivAt y hdline
      exact hcomp.congr_deriv (by simp [smul_eq_mul])
    have hF'_vert_cont : ContinuousOn (fun t : ℝ => deriv F1 ((x : ℂ) + (t : ℂ) * Complex.I)) (Set.Icc (-ε₀) ε₀) :=
      hF1'cont.comp (by fun_prop) hseg_D1
    have hF_vert_bound : ∀ y ∈ Set.Icc (-ε) ε,
        ‖F1 ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        M2 + ∫ t in (-ε₀)..ε₀, ‖deriv F1 ((x : ℂ) + (t : ℂ) * Complex.I)‖ := by
      intro y hy
      have hy0 : y ∈ Set.Icc (-ε₀) ε₀ := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hftc : (∫ t in y..ε₀, Complex.I * deriv F1 ((x : ℂ) + (t : ℂ) * Complex.I)) =
          F1 ((x : ℂ) + (ε₀ : ℂ) * Complex.I) - F1 ((x : ℂ) + (y : ℂ) * Complex.I) := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun t : ℝ => F1 ((x : ℂ) + (t : ℂ) * Complex.I)) (fun t ht => ?_) ?_
        · rw [Set.uIcc_of_le hy0.2] at ht
          exact hF_vert_deriv t ⟨by linarith [hy0.1, ht.1], ht.2⟩
        · refine (continuousOn_const.mul (hF'_vert_cont.mono ?_)).intervalIntegrable_of_Icc hy0.2
          exact fun t ht => ⟨by linarith [hy0.1, ht.1], ht.2⟩
      have hnorm_sub : ‖F1 ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
          ‖F1 ((x : ℂ) + (ε₀ : ℂ) * Complex.I)‖ + ‖∫ t in y..ε₀, Complex.I * deriv F1 ((x : ℂ) + (t : ℂ) * Complex.I)‖ := by
        have : F1 ((x : ℂ) + (y : ℂ) * Complex.I) =
            F1 ((x : ℂ) + (ε₀ : ℂ) * Complex.I) - ∫ t in y..ε₀, Complex.I * deriv F1 ((x : ℂ) + (t : ℂ) * Complex.I) := by
          rw [hftc]; ring
        rw [this]
        exact norm_sub_le _ _
      have hnorm_int : ‖∫ t in y..ε₀, Complex.I * deriv F1 ((x : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          ∫ t in (-ε₀)..ε₀, ‖deriv F1 ((x : ℂ) + (t : ℂ) * Complex.I)‖ := by
        have h1 : ‖∫ t in y..ε₀, Complex.I * deriv F1 ((x : ℂ) + (t : ℂ) * Complex.I)‖ ≤
            ∫ t in y..ε₀, ‖Complex.I * deriv F1 ((x : ℂ) + (t : ℂ) * Complex.I)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hy0.2
        have h2 : (∫ t in y..ε₀, ‖Complex.I * deriv F1 ((x : ℂ) + (t : ℂ) * Complex.I)‖) =
            ∫ t in y..ε₀, ‖deriv F1 ((x : ℂ) + (t : ℂ) * Complex.I)‖ := by
          refine intervalIntegral.integral_congr fun t _ => by simp
        rw [h2] at h1
        have h3 : (∫ t in y..ε₀, ‖deriv F1 ((x : ℂ) + (t : ℂ) * Complex.I)‖) ≤
            ∫ t in (-ε₀)..ε₀, ‖deriv F1 ((x : ℂ) + (t : ℂ) * Complex.I)‖ := by
          rw [intervalIntegral.integral_of_le hy0.2, intervalIntegral.integral_of_le (by linarith)]
          refine setIntegral_mono_set ?_ (Eventually.of_forall fun _ => norm_nonneg _)
            (Eventually.of_forall fun t ht => ⟨by linarith [hy0.1, ht.1], ht.2⟩)
          exact (hF'_vert_cont.norm.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
        exact h1.trans h3
      have htop_bd : ‖F1 ((x : ℂ) + (ε₀ : ℂ) * Complex.I)‖ ≤ M2 :=
        (hM2raw x hxIcc).trans (le_max_left _ _)
      linarith
    have hh_vert_deriv : ∀ y ∈ Set.Icc (-ε) ε,
        HasDerivAt (fun t : ℝ => h ((x : ℂ) + (t : ℂ) * Complex.I))
          (Complex.I * (deriv F1 ((x : ℂ) + (y : ℂ) * Complex.I) / ((x : ℂ) + (y : ℂ) * Complex.I - z) -
            F1 ((x : ℂ) + (y : ℂ) * Complex.I) / ((x : ℂ) + (y : ℂ) * Complex.I - z) ^ 2)) y := by
      intro y hy
      have hy0 : y ∈ Set.Icc (-ε₀) ε₀ := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hd1 := hF_vert_deriv y hy0
      have hd2 : HasDerivAt (fun t : ℝ => (x : ℂ) + (t : ℂ) * Complex.I - z) Complex.I y := by
        simpa using (((hasDerivAt_id y).ofReal_comp.mul_const Complex.I).const_add (x : ℂ)).sub_const z
      have hne : (x : ℂ) + (y : ℂ) * Complex.I - z ≠ 0 := fun heq => by
        have := hdist ((x : ℂ) + (y : ℂ) * Complex.I) (by simpa [abs_le] using hy0)
        rw [heq, norm_zero] at this; linarith
      refine (hd1.div hd2 hne).congr_deriv ?_
      field_simp [hne]
    have hh'_cont : ContinuousOn (fun y : ℝ =>
        Complex.I * (deriv F1 ((x : ℂ) + (y : ℂ) * Complex.I) / ((x : ℂ) + (y : ℂ) * Complex.I - z) -
          F1 ((x : ℂ) + (y : ℂ) * Complex.I) / ((x : ℂ) + (y : ℂ) * Complex.I - z) ^ 2)) (Set.Icc (-ε) ε) := by
      have hsub : Set.Icc (-ε) ε ⊆ Set.Icc (-ε₀) ε₀ := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hne : ∀ y ∈ Set.Icc (-ε) ε, (x : ℂ) + (y : ℂ) * Complex.I - z ≠ 0 := fun y hy heq => by
        have := hdist ((x : ℂ) + (y : ℂ) * Complex.I) (by simpa [abs_le] using hsub hy)
        rw [heq, norm_zero] at this; linarith
      refine continuousOn_const.mul (((hF'_vert_cont.mono hsub).div (by fun_prop) hne).sub
        (((hF1cont.comp (by fun_prop) fun y hy => hseg_D1 y (hsub hy)).div (by fun_prop)
          fun y hy => pow_ne_zero 2 (hne y hy))))
    have hftc_h : h ((x : ℂ) + (ε : ℂ) * Complex.I) - h ((x : ℂ) + ((-ε : ℝ) : ℂ) * Complex.I) =
        ∫ y in (-ε)..ε, Complex.I * (deriv F1 ((x : ℂ) + (y : ℂ) * Complex.I) / ((x : ℂ) + (y : ℂ) * Complex.I - z) -
          F1 ((x : ℂ) + (y : ℂ) * Complex.I) / ((x : ℂ) + (y : ℂ) * Complex.I - z) ^ 2) :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ => h ((x : ℂ) + (t : ℂ) * Complex.I))
        (fun y hy => hh_vert_deriv y (by rwa [Set.uIcc_of_le (by linarith)] at hy))
        (hh'_cont.intervalIntegrable_of_Icc (by linarith))).symm
    have hnorm_real : ‖h (x + (-ε : ℝ) * Complex.I) - h (x + (ε : ℝ) * Complex.I)‖ ≤
        ε₀⁻¹ * (∫ y in (-ε)..ε, ‖deriv F1 ((x : ℂ) + (y : ℂ) * Complex.I)‖) +
        2 * ε * ε₀⁻¹ ^ 2 * M2 +
        2 * ε * ε₀⁻¹ ^ 2 * (∫ t in (-ε₀)..ε₀, ‖deriv F1 ((x : ℂ) + (t : ℂ) * Complex.I)‖) := by
      rw [norm_sub_rev, hftc_h]
      have h1 : ‖∫ y in (-ε)..ε, Complex.I * (deriv F1 ((x : ℂ) + (y : ℂ) * Complex.I) / ((x : ℂ) + (y : ℂ) * Complex.I - z) -
            F1 ((x : ℂ) + (y : ℂ) * Complex.I) / ((x : ℂ) + (y : ℂ) * Complex.I - z) ^ 2)‖ ≤
          ∫ y in (-ε)..ε, ‖Complex.I * (deriv F1 ((x : ℂ) + (y : ℂ) * Complex.I) / ((x : ℂ) + (y : ℂ) * Complex.I - z) -
            F1 ((x : ℂ) + (y : ℂ) * Complex.I) / ((x : ℂ) + (y : ℂ) * Complex.I - z) ^ 2)‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by linarith)
      let K : ℝ := M2 + ∫ t in (-ε₀)..ε₀, ‖deriv F1 ((x : ℂ) + (t : ℂ) * Complex.I)‖
      have h2 : (∫ y in (-ε)..ε, ‖Complex.I * (deriv F1 ((x : ℂ) + (y : ℂ) * Complex.I) / ((x : ℂ) + (y : ℂ) * Complex.I - z) -
            F1 ((x : ℂ) + (y : ℂ) * Complex.I) / ((x : ℂ) + (y : ℂ) * Complex.I - z) ^ 2)‖) ≤
          ∫ y in (-ε)..ε, (ε₀⁻¹ * ‖deriv F1 ((x : ℂ) + (y : ℂ) * Complex.I)‖ + ε₀⁻¹ ^ 2 * K) := by
        refine intervalIntegral.integral_mono_on (by linarith)
          (hh'_cont.norm.intervalIntegrable_of_Icc (by linarith))
          (((continuousOn_const.mul (hF'_vert_cont.mono fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩).norm).add
            continuousOn_const).intervalIntegrable_of_Icc (by linarith)) fun y hy => ?_
        have hy0 : y ∈ Set.Icc (-ε₀) ε₀ := ⟨by linarith [hy.1], by linarith [hy.2]⟩
        have hd : ε₀ ≤ ‖(x : ℂ) + (y : ℂ) * Complex.I - z‖ :=
          hdist ((x : ℂ) + (y : ℂ) * Complex.I) (by simpa [abs_le] using hy0)
        rw [norm_mul, Complex.norm_I, one_mul]
        calc ‖deriv F1 ((x : ℂ) + (y : ℂ) * Complex.I) / ((x : ℂ) + (y : ℂ) * Complex.I - z) -
                F1 ((x : ℂ) + (y : ℂ) * Complex.I) / ((x : ℂ) + (y : ℂ) * Complex.I - z) ^ 2‖
            ≤ ‖deriv F1 ((x : ℂ) + (y : ℂ) * Complex.I) / ((x : ℂ) + (y : ℂ) * Complex.I - z)‖ +
              ‖F1 ((x : ℂ) + (y : ℂ) * Complex.I) / ((x : ℂ) + (y : ℂ) * Complex.I - z) ^ 2‖ := norm_sub_le _ _
          _ ≤ ε₀⁻¹ * ‖deriv F1 ((x : ℂ) + (y : ℂ) * Complex.I)‖ + ε₀⁻¹ ^ 2 * K := by
              rw [norm_div, norm_div, norm_pow]
              have hA : ‖deriv F1 ((x : ℂ) + (y : ℂ) * Complex.I)‖ / ‖(x : ℂ) + (y : ℂ) * Complex.I - z‖ ≤
                  ε₀⁻¹ * ‖deriv F1 ((x : ℂ) + (y : ℂ) * Complex.I)‖ := by
                rw [div_eq_inv_mul]
                exact mul_le_mul_of_nonneg_right (inv_anti₀ hε₀_pos hd) (norm_nonneg _)
              have hB : ‖F1 ((x : ℂ) + (y : ℂ) * Complex.I)‖ / ‖(x : ℂ) + (y : ℂ) * Complex.I - z‖ ^ 2 ≤
                  ε₀⁻¹ ^ 2 * K := by
                rw [div_eq_inv_mul, ← inv_pow]
                exact mul_le_mul (pow_le_pow_left₀ (by positivity) (inv_anti₀ hε₀_pos hd) 2)
                  (hF_vert_bound y hy) (norm_nonneg _) (by positivity)
              linarith
      have h3 : (∫ y in (-ε)..ε, (ε₀⁻¹ * ‖deriv F1 ((x : ℂ) + (y : ℂ) * Complex.I)‖ + ε₀⁻¹ ^ 2 * K)) =
          ε₀⁻¹ * (∫ y in (-ε)..ε, ‖deriv F1 ((x : ℂ) + (y : ℂ) * Complex.I)‖) + 2 * ε * ε₀⁻¹ ^ 2 * K := by
        have hsub_ε : Set.Icc (-ε) ε ⊆ Set.Icc (-ε₀) ε₀ := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
        have hint_a : IntervalIntegrable (fun y : ℝ => ε₀⁻¹ * ‖deriv F1 ((x : ℂ) + (y : ℂ) * Complex.I)‖) volume (-ε) ε :=
          ((hF'_vert_cont.mono hsub_ε).norm.const_mul ε₀⁻¹).intervalIntegrable_of_Icc (by linarith)
        rw [intervalIntegral.integral_add hint_a intervalIntegrable_const,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
        ring
      have hfin := (h1.trans h2).trans_eq h3
      dsimp only [K] at hfin
      linarith
    have hint_eq_ε : ENNReal.ofReal (∫ y in (-ε)..ε, ‖deriv F1 ((x : ℂ) + (y : ℂ) * Complex.I)‖) =
        ∫⁻ y in Set.Ioc (-ε) ε, fnorm (x + y * Complex.I) ∂volume := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      refine (ofReal_integral_eq_lintegral_ofReal ?_ (Eventually.of_forall fun _ => norm_nonneg _))
      have hsub_ε : Set.Icc (-ε) ε ⊆ Set.Icc (-ε₀) ε₀ := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
      exact ((hF'_vert_cont.mono hsub_ε).norm.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
    have hint_eq_ε₀ : ENNReal.ofReal (∫ t in (-ε₀)..ε₀, ‖deriv F1 ((x : ℂ) + (t : ℂ) * Complex.I)‖) =
        ∫⁻ t in Set.Ioc (-ε₀) ε₀, fnorm (x + t * Complex.I) ∂volume := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      refine (ofReal_integral_eq_lintegral_ofReal ?_ (Eventually.of_forall fun _ => norm_nonneg _))
      exact (hF'_vert_cont.norm.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
    calc ENNReal.ofReal ‖h (x + (-ε : ℝ) * Complex.I) - h (x + (ε : ℝ) * Complex.I)‖
        ≤ ENNReal.ofReal (ε₀⁻¹ * (∫ y in (-ε)..ε, ‖deriv F1 ((x : ℂ) + (y : ℂ) * Complex.I)‖) +
            2 * ε * ε₀⁻¹ ^ 2 * M2 +
            2 * ε * ε₀⁻¹ ^ 2 * (∫ t in (-ε₀)..ε₀, ‖deriv F1 ((x : ℂ) + (t : ℂ) * Complex.I)‖)) :=
          ENNReal.ofReal_le_ofReal hnorm_real
      _ = ENNReal.ofReal ε₀⁻¹ * (∫⁻ y in Set.Ioc (-ε) ε, fnorm (x + y * Complex.I) ∂volume) +
          ENNReal.ofReal (2 * ε * ε₀⁻¹ ^ 2 * M2) +
          ENNReal.ofReal (2 * ε * ε₀⁻¹ ^ 2) * (∫⁻ t in Set.Ioc (-ε₀) ε₀, fnorm (x + t * Complex.I) ∂volume) := by
          have hnn1 : 0 ≤ ∫ y in (-ε)..ε, ‖deriv F1 ((x : ℂ) + (y : ℂ) * Complex.I)‖ :=
            intervalIntegral.integral_nonneg (by linarith) fun _ _ => norm_nonneg _
          have hnn2 : 0 ≤ ∫ t in (-ε₀)..ε₀, ‖deriv F1 ((x : ℂ) + (t : ℂ) * Complex.I)‖ :=
            intervalIntegral.integral_nonneg (by linarith) fun _ _ => norm_nonneg _
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ε₀⁻¹), hint_eq_ε]
          congr 1
          rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * ε * ε₀⁻¹ ^ 2), hint_eq_ε₀]
  -- Helper to bound the 2D strip integral of fnorm by Tonelli + u ≤ λ⁻¹ + λ u²
  have hstrip : ∀ (δ lam : ℝ), 0 < δ → δ ≤ ε₀ → 0 < lam →
      (∫⁻ x in Set.Ioc (1 / 8 : ℝ) (13 / 16) \ cantorReal,
        ∫⁻ y in Set.Ioc (-δ) δ, fnorm (x + y * Complex.I) ∂volume ∂volume) ≤
      ENNReal.ofReal (lam⁻¹ * ((13 / 16 - 1 / 8) * (2 * δ)) + lam * I2) := by
    intro δ lam hδ_pos hδ_le hlam_pos
    let A : Set ℝ := Set.Ioc (1 / 8 : ℝ) (13 / 16) \ cantorReal
    let B : Set ℝ := Set.Ioc (-δ) δ
    have hA_meas : MeasurableSet A := measurableSet_Ioc.diff isCompact_cantorReal.isClosed.measurableSet
    have hB_meas : MeasurableSet B := measurableSet_Ioc
    have hAB_sub : Complex.measurableEquivRealProd.symm '' (A ×ˢ B) ⊆ D1 := by
      rintro _ ⟨⟨x, y⟩, ⟨⟨hx, hxC⟩, hy⟩, rfl⟩
      have heq : Complex.measurableEquivRealProd.symm (x, y) = (x : ℂ) + (y : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [Complex.measurableEquivRealProd]
      rw [heq]
      refine ⟨rect_subset_ball ⟨by simp; constructor <;> linarith [hx.1, hx.2],
        by simp; constructor <;> linarith [hy.1, hy.2]⟩, fun hc => ?_⟩
      exact hxC (by simpa using (mem_cantorComplex_iff.mp hc).1)
    have hfnorm_meas : AEMeasurable (fun p : ℝ × ℝ => fnorm (p.1 + p.2 * Complex.I))
        ((volume.restrict A).prod (volume.restrict B)) := by
      have hcont_p : ContinuousOn (fun p : ℝ × ℝ => deriv F1 (p.1 + p.2 * Complex.I)) (A ×ˢ B) :=
        hF1'cont.comp (by fun_prop) fun p hp => by
          have := hAB_sub ⟨p, hp, rfl⟩
          rwa [show Complex.measurableEquivRealProd.symm p = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I by
            apply Complex.ext <;> simp [Complex.measurableEquivRealProd]] at this
      rw [Measure.prod_restrict]
      exact (ENNReal.continuous_ofReal.comp_continuousOn hcont_p.norm).aemeasurable (hA_meas.prod hB_meas)
    have hprod_eq : (∫⁻ x in A, ∫⁻ y in B, fnorm (x + y * Complex.I) ∂volume ∂volume) =
        ∫⁻ w in Complex.measurableEquivRealProd.symm '' (A ×ˢ B), fnorm w ∂volume := by
      rw [← lintegral_prod (f := fun p : ℝ × ℝ => fnorm (p.1 + p.2 * Complex.I)) hfnorm_meas,
        Measure.prod_restrict]
      have hmp := Complex.volume_preserving_equiv_real_prod.symm
      rw [← hmp.setLIntegral_comp_preimage_emb Complex.measurableEquivRealProd.symm.measurableEmbedding]
      simp only [Set.preimage_image_eq _ Complex.measurableEquivRealProd.symm.injective,
        Measure.volume_eq_prod]
      refine setLIntegral_congr_fun (hA_meas.prod hB_meas) fun p _ => ?_
      congr 1
      apply Complex.ext <;> simp [Complex.measurableEquivRealProd]
    rw [hprod_eq]
    have hpt2 : ∀ w : ℂ, fnorm w ≤ ENNReal.ofReal lam⁻¹ + ENNReal.ofReal lam * ENNReal.ofReal (‖deriv F1 w‖ ^ 2) := fun w => by
      dsimp [fnorm]
      rw [← ENNReal.ofReal_mul hlam_pos.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (real_le_inv_add_mul_sq (norm_nonneg _) hlam_pos)
    calc ∫⁻ w in Complex.measurableEquivRealProd.symm '' (A ×ˢ B), fnorm w ∂volume
        ≤ ∫⁻ w in Complex.measurableEquivRealProd.symm '' (A ×ˢ B),
            (ENNReal.ofReal lam⁻¹ + ENNReal.ofReal lam * ENNReal.ofReal (‖deriv F1 w‖ ^ 2)) ∂volume :=
          lintegral_mono hpt2
      _ = ENNReal.ofReal lam⁻¹ * volume (Complex.measurableEquivRealProd.symm '' (A ×ˢ B)) +
          ENNReal.ofReal lam * (∫⁻ w in Complex.measurableEquivRealProd.symm '' (A ×ˢ B),
            ENNReal.ofReal (‖deriv F1 w‖ ^ 2) ∂volume) := by
          rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal lam⁻¹ * ENNReal.ofReal ((13 / 16 - 1 / 8) * (2 * δ)) +
          ENNReal.ofReal lam * (∫⁻ w in D1, ENNReal.ofReal (‖deriv F1 w‖ ^ 2) ∂volume) := by
          gcongr
          · have hpre_AB : Complex.measurableEquivRealProd.symm '' (A ×ˢ B) =
                Complex.measurableEquivRealProd ⁻¹' (A ×ˢ B) := by
              ext w
              constructor
              · rintro ⟨p, hp, rfl⟩; simpa using hp
              · intro hw; exact ⟨Complex.measurableEquivRealProd w, hw, by simp⟩
            rw [hpre_AB, Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv (A ×ˢ B),
              Measure.volume_eq_prod, Measure.prod_prod]
            calc volume A * volume B
                ≤ volume (Set.Ioc (1 / 8 : ℝ) (13 / 16)) * volume (Set.Ioc (-δ) δ) :=
                  mul_le_mul' (measure_mono Set.sdiff_subset) le_rfl
              _ = ENNReal.ofReal ((13 / 16 - 1 / 8) * (2 * δ)) := by
                  rw [Real.volume_Ioc, Real.volume_Ioc, ← ENNReal.ofReal_mul (by norm_num)]
                  congr 1; ring
      _ = ENNReal.ofReal (lam⁻¹ * ((13 / 16 - 1 / 8) * (2 * δ)) + lam * I2) := by
          rw [hI2_eq, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hlam_pos.le,
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
  -- Combine horizontal integral estimate
  have hH_norm : ‖(∫ x in (1 / 8 : ℝ)..(13 / 16), h (x + (-ε : ℝ) * Complex.I)) -
      (∫ x in (1 / 8 : ℝ)..(13 / 16), h (x + (ε : ℝ) * Complex.I))‖ ≤
      (ε₀⁻¹ * (2 * (13 / 16 - 1 / 8) + I2) +
        2 * ε₀⁻¹ ^ 2 * Real.sqrt ε₀ * (M2 * (13 / 16 - 1 / 8) + ((13 / 16 - 1 / 8) * (2 * ε₀) + I2))) * Real.sqrt ε := by
    rw [hH_sub]
    have hdiff_cont : ContinuousOn (fun x : ℝ => h (x + (-ε : ℝ) * Complex.I) - h (x + (ε : ℝ) * Complex.I))
        (Set.Icc (1 / 8) (13 / 16)) := hH_cont_bot.sub hH_cont_top
    have hdiff_int : IntegrableOn (fun x : ℝ => ‖h (x + (-ε : ℝ) * Complex.I) - h (x + (ε : ℝ) * Complex.I)‖)
        (Set.Ioc (1 / 8) (13 / 16)) volume :=
      (hdiff_cont.norm.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
    have h1 : ‖∫ x in Set.Ioc (1 / 8 : ℝ) (13 / 16), (h (x + (-ε : ℝ) * Complex.I) - h (x + (ε : ℝ) * Complex.I))‖ ≤
        ∫ x in Set.Ioc (1 / 8 : ℝ) (13 / 16), ‖h (x + (-ε : ℝ) * Complex.I) - h (x + (ε : ℝ) * Complex.I)‖ :=
      norm_integral_le_integral_norm _
    have h2 : ENNReal.ofReal (∫ x in Set.Ioc (1 / 8 : ℝ) (13 / 16), ‖h (x + (-ε : ℝ) * Complex.I) - h (x + (ε : ℝ) * Complex.I)‖) =
        ∫⁻ x in Set.Ioc (1 / 8 : ℝ) (13 / 16) \ cantorReal,
          ENNReal.ofReal ‖h (x + (-ε : ℝ) * Complex.I) - h (x + (ε : ℝ) * Complex.I)‖ ∂volume := by
      rw [ofReal_integral_eq_lintegral_ofReal hdiff_int (Eventually.of_forall fun _ => norm_nonneg _)]
      exact (setLIntegral_congr (sdiff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right volume_cantorReal))).symm
    have h3 : (∫⁻ x in Set.Ioc (1 / 8 : ℝ) (13 / 16) \ cantorReal,
          ENNReal.ofReal ‖h (x + (-ε : ℝ) * Complex.I) - h (x + (ε : ℝ) * Complex.I)‖ ∂volume) ≤
        ENNReal.ofReal ((ε₀⁻¹ * (2 * (13 / 16 - 1 / 8) + I2) +
          2 * ε₀⁻¹ ^ 2 * Real.sqrt ε₀ * (M2 * (13 / 16 - 1 / 8) + ((13 / 16 - 1 / 8) * (2 * ε₀) + I2))) * Real.sqrt ε) := by
      let A : Set ℝ := Set.Ioc (1 / 8 : ℝ) (13 / 16) \ cantorReal
      have hA_meas : MeasurableSet A := measurableSet_Ioc.diff isCompact_cantorReal.isClosed.measurableSet
      have hA_vol : volume A ≤ ENNReal.ofReal (13 / 16 - 1 / 8) := by
        calc volume A ≤ volume (Set.Ioc (1 / 8 : ℝ) (13 / 16)) := measure_mono Set.sdiff_subset
          _ = ENNReal.ofReal (13 / 16 - 1 / 8) := Real.volume_Ioc
      have hle1 : (∫⁻ x in A, ENNReal.ofReal ‖h (x + (-ε : ℝ) * Complex.I) - h (x + (ε : ℝ) * Complex.I)‖ ∂volume) ≤
          ∫⁻ x in A,
            (ENNReal.ofReal ε₀⁻¹ * (∫⁻ y in Set.Ioc (-ε) ε, fnorm (x + y * Complex.I) ∂volume) +
            ENNReal.ofReal (2 * ε * ε₀⁻¹ ^ 2 * M2) +
            ENNReal.ofReal (2 * ε * ε₀⁻¹ ^ 2) * (∫⁻ t in Set.Ioc (-ε₀) ε₀, fnorm (x + t * Complex.I) ∂volume)) ∂volume :=
        setLIntegral_mono_ae' hA_meas (Eventually.of_forall hpt)
      have hmeas_strip : ∀ (δ : ℝ), 0 < δ → δ ≤ ε₀ →
          AEMeasurable (fun x : ℝ => ∫⁻ y in Set.Ioc (-δ) δ, fnorm (x + y * Complex.I) ∂volume)
            (volume.restrict A) := by
        intro δ hδ_pos hδ_le
        have hcont_p : ContinuousOn (fun p : ℝ × ℝ => deriv F1 (p.1 + p.2 * Complex.I))
            (A ×ˢ Set.Ioc (-δ) δ) :=
          hF1'cont.comp (by fun_prop) fun p ⟨⟨hx, hxC⟩, hy⟩ => by
            refine ⟨rect_subset_ball ⟨by simp; constructor <;> linarith [hx.1, hx.2],
              by simp; constructor <;> linarith [hy.1, hy.2]⟩, fun hc => ?_⟩
            exact hxC (by simpa using (mem_cantorComplex_iff.mp hc).1)
        have hpm : AEMeasurable (fun p : ℝ × ℝ => fnorm (p.1 + p.2 * Complex.I))
            ((volume.restrict A).prod (volume.restrict (Set.Ioc (-δ) δ))) := by
          rw [Measure.prod_restrict]
          exact (ENNReal.continuous_ofReal.comp_continuousOn hcont_p.norm).aemeasurable
            (hA_meas.prod measurableSet_Ioc)
        exact hpm.lintegral_prod_right'
      have hsplit_int :
          (∫⁻ x in A,
            (ENNReal.ofReal ε₀⁻¹ * (∫⁻ y in Set.Ioc (-ε) ε, fnorm (x + y * Complex.I) ∂volume) +
            ENNReal.ofReal (2 * ε * ε₀⁻¹ ^ 2 * M2) +
            ENNReal.ofReal (2 * ε * ε₀⁻¹ ^ 2) * (∫⁻ t in Set.Ioc (-ε₀) ε₀, fnorm (x + t * Complex.I) ∂volume)) ∂volume) =
          ENNReal.ofReal ε₀⁻¹ * (∫⁻ x in A, ∫⁻ y in Set.Ioc (-ε) ε, fnorm (x + y * Complex.I) ∂volume ∂volume) +
          ENNReal.ofReal (2 * ε * ε₀⁻¹ ^ 2 * M2) * volume A +
          ENNReal.ofReal (2 * ε * ε₀⁻¹ ^ 2) * (∫⁻ x in A, ∫⁻ t in Set.Ioc (-ε₀) ε₀, fnorm (x + t * Complex.I) ∂volume ∂volume) := by
        rw [lintegral_add_right' _ ((hmeas_strip ε₀ hε₀_pos le_rfl).const_mul _),
          lintegral_add_right _ measurable_const,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const, Measure.restrict_apply_univ]
      have hs1 := hstrip ε (Real.sqrt ε) hε_pos hε_le (Real.sqrt_pos.mpr hε_pos)
      have hs2 := hstrip ε₀ 1 hε₀_pos le_rfl one_pos
      have hs1_simp : (Real.sqrt ε)⁻¹ * ((13 / 16 - 1 / 8) * (2 * ε)) + Real.sqrt ε * I2 =
          (2 * (13 / 16 - 1 / 8) + I2) * Real.sqrt ε := by
        have hsp : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε_pos).ne'
        have hterm : (Real.sqrt ε)⁻¹ * ((13 / 16 - 1 / 8) * (2 * ε)) = (2 * (13 / 16 - 1 / 8)) * Real.sqrt ε := by
          calc (Real.sqrt ε)⁻¹ * ((13 / 16 - 1 / 8) * (2 * ε))
              = (Real.sqrt ε)⁻¹ * ((13 / 16 - 1 / 8) * (2 * (Real.sqrt ε * Real.sqrt ε))) := by rw [← hε_eq_sq]
            _ = (2 * (13 / 16 - 1 / 8)) * Real.sqrt ε := by field_simp [hsp]
        rw [hterm]
        ring
      rw [hs1_simp] at hs1
      have hs2_simp : (1 : ℝ)⁻¹ * ((13 / 16 - 1 / 8) * (2 * ε₀)) + 1 * I2 =
          (13 / 16 - 1 / 8) * (2 * ε₀) + I2 := by ring
      rw [hs2_simp] at hs2
      calc (∫⁻ x in A, ENNReal.ofReal ‖h (x + (-ε : ℝ) * Complex.I) - h (x + (ε : ℝ) * Complex.I)‖ ∂volume)
          ≤ _ := hle1
        _ = _ := hsplit_int
        _ ≤ ENNReal.ofReal ε₀⁻¹ * ENNReal.ofReal ((2 * (13 / 16 - 1 / 8) + I2) * Real.sqrt ε) +
            ENNReal.ofReal (2 * ε * ε₀⁻¹ ^ 2 * M2) * ENNReal.ofReal (13 / 16 - 1 / 8) +
            ENNReal.ofReal (2 * ε * ε₀⁻¹ ^ 2) * ENNReal.ofReal ((13 / 16 - 1 / 8) * (2 * ε₀) + I2) := by
            gcongr
        _ = ENNReal.ofReal (ε₀⁻¹ * ((2 * (13 / 16 - 1 / 8) + I2) * Real.sqrt ε) +
            (2 * ε * ε₀⁻¹ ^ 2 * M2) * (13 / 16 - 1 / 8) +
            (2 * ε * ε₀⁻¹ ^ 2) * ((13 / 16 - 1 / 8) * (2 * ε₀) + I2)) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
        _ ≤ ENNReal.ofReal ((ε₀⁻¹ * (2 * (13 / 16 - 1 / 8) + I2) +
            2 * ε₀⁻¹ ^ 2 * Real.sqrt ε₀ * (M2 * (13 / 16 - 1 / 8) + ((13 / 16 - 1 / 8) * (2 * ε₀) + I2))) * Real.sqrt ε) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hε_le_prod : ε ≤ Real.sqrt ε₀ * Real.sqrt ε := by
              calc ε = Real.sqrt ε * Real.sqrt ε := hε_eq_sq
                _ ≤ Real.sqrt ε₀ * Real.sqrt ε := mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg _)
            have hnn_f : 0 ≤ 2 * ε₀⁻¹ ^ 2 * (M2 * (13 / 16 - 1 / 8) + ((13 / 16 - 1 / 8) * (2 * ε₀) + I2)) := by
              positivity
            have hmul_le := mul_le_mul_of_nonneg_left hε_le_prod hnn_f
            linarith
    have hnn : 0 ≤ (ε₀⁻¹ * (2 * (13 / 16 - 1 / 8) + I2) +
        2 * ε₀⁻¹ ^ 2 * Real.sqrt ε₀ * (M2 * (13 / 16 - 1 / 8) + ((13 / 16 - 1 / 8) * (2 * ε₀) + I2))) * Real.sqrt ε := by
      positivity
    have h4 : (∫ x in Set.Ioc (1 / 8 : ℝ) (13 / 16), ‖h (x + (-ε : ℝ) * Complex.I) - h (x + (ε : ℝ) * Complex.I)‖) ≤
        (ε₀⁻¹ * (2 * (13 / 16 - 1 / 8) + I2) +
        2 * ε₀⁻¹ ^ 2 * Real.sqrt ε₀ * (M2 * (13 / 16 - 1 / 8) + ((13 / 16 - 1 / 8) * (2 * ε₀) + I2))) * Real.sqrt ε := by
      rw [← ENNReal.ofReal_le_ofReal_iff hnn, h2]
      exact h3
    exact h1.trans h4
  -- Combine all 4 sides of rectIntegral
  unfold rectIntegral
  have htri : ‖(∫ x in (1 / 8 : ℝ)..(13 / 16), h (x + (-ε : ℝ) * Complex.I)) -
        (∫ x in (1 / 8 : ℝ)..(13 / 16), h (x + (ε : ℝ) * Complex.I)) +
        Complex.I * (∫ y in (-ε)..ε, h ((13 / 16 : ℝ) + y * Complex.I)) -
        Complex.I * (∫ y in (-ε)..ε, h ((1 / 8 : ℝ) + y * Complex.I))‖ ≤
      ‖(∫ x in (1 / 8 : ℝ)..(13 / 16), h (x + (-ε : ℝ) * Complex.I)) -
        (∫ x in (1 / 8 : ℝ)..(13 / 16), h (x + (ε : ℝ) * Complex.I))‖ +
      ‖Complex.I * (∫ y in (-ε)..ε, h ((13 / 16 : ℝ) + y * Complex.I))‖ +
      ‖Complex.I * (∫ y in (-ε)..ε, h ((1 / 8 : ℝ) + y * Complex.I))‖ := by
    calc _ ≤ ‖((∫ x in (1 / 8 : ℝ)..(13 / 16), h (x + (-ε : ℝ) * Complex.I)) -
              (∫ x in (1 / 8 : ℝ)..(13 / 16), h (x + (ε : ℝ) * Complex.I))) +
              Complex.I * (∫ y in (-ε)..ε, h ((13 / 16 : ℝ) + y * Complex.I))‖ +
            ‖Complex.I * (∫ y in (-ε)..ε, h ((1 / 8 : ℝ) + y * Complex.I))‖ := norm_sub_le _ _
      _ ≤ _ := by gcongr; exact norm_add_le _ _
  have hV_sum : 2 * ε * M1 + 2 * ε * M1 ≤ 4 * M1 * Real.sqrt ε₀ * Real.sqrt ε := by
    have heq : 2 * ε * M1 + 2 * ε * M1 = 4 * M1 * Real.sqrt ε * Real.sqrt ε := by
      calc 2 * ε * M1 + 2 * ε * M1 = 4 * M1 * ε := by ring
        _ = 4 * M1 * (Real.sqrt ε * Real.sqrt ε) := by rw [← hε_eq_sq]
        _ = 4 * M1 * Real.sqrt ε * Real.sqrt ε := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_le (by positivity)) (Real.sqrt_nonneg _)
  calc _ ≤ _ := htri
    _ ≤ _ := by
      dsimp only [C]
      linarith

private lemma removable_singularity_L2 {F1 : ℂ → ℂ} (hF1 : DifferentiableOn ℂ F1 D1)
    (hL2 : (∫⁻ w in D1, ENNReal.ofReal (‖deriv F1 w‖ ^ 2) ∂volume) < ⊤) :
    ∃ Ftilde : ℂ → ℂ, DifferentiableOn ℂ Ftilde (Metric.ball (0 : ℂ) 1) ∧
      ∀ z ∈ D1, Ftilde z = F1 z := by
  let Qopen : Set ℂ := Set.Ioo (-1 / 2 : ℝ) (7 / 8) ×ℂ Set.Ioo (-1 / 4 : ℝ) (1 / 4)
  have hQopen : IsOpen Qopen := isOpen_Ioo.reProdIm isOpen_Ioo
  let H : ℂ → ℂ := fun z =>
    (2 * Real.pi * Complex.I)⁻¹ *
      rectIntegral (fun w => F1 w / (w - z)) (-1 / 2) (7 / 8) (-1 / 4) (1 / 4)
  have hH_diff : DifferentiableOn ℂ H Qopen := differentiableOn_rect_cauchy hF1
  have hH_eq_im_ne : ∀ z ∈ Qopen, z.im ≠ 0 → H z = F1 z := by
    intro z hz hzim
    rcases norm_rectIntegral_small_box_bound hF1 hL2 hz hzim with ⟨C, hC0, hC⟩
    let d : ℂ := rectIntegral (fun w => F1 w / (w - z)) (-1 / 2) (7 / 8) (-1 / 4) (1 / 4) -
      2 * Real.pi * Complex.I * F1 z
    have hd_zero : d = 0 := by
      by_contra hd_ne
      have hdn : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
      let ε₀ : ℝ := min (1 / 8 : ℝ) (|z.im| / 2)
      have hε₀ : 0 < ε₀ := lt_min (by norm_num) (by positivity)
      let ε : ℝ := min (ε₀ / 2) ((‖d‖ / (2 * (C + 1))) ^ 2)
      have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
      have hε_lt : ε < ε₀ := (min_le_left _ _).trans_lt (by linarith)
      have hle1 : ‖d‖ ≤ C * Real.sqrt ε := by
        have heq := rectIntegral_eq_small_box hF1 hz hzim hε_pos hε_lt
        rw [show d = rectIntegral (fun w => F1 w / (w - z)) (1 / 8) (13 / 16) (-ε) ε from heq]
        exact hC ε hε_pos hε_lt
      have hsq_le : Real.sqrt ε ≤ ‖d‖ / (2 * (C + 1)) := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ ‖d‖ / (2 * (C + 1)))]
        exact Real.sqrt_le_sqrt (min_le_right _ _)
      have hle2 : C * Real.sqrt ε ≤ C * (‖d‖ / (2 * (C + 1))) :=
        mul_le_mul_of_nonneg_left hsq_le hC0
      have hlt3 : C * (‖d‖ / (2 * (C + 1))) < ‖d‖ := by
        have hpos : 0 < 2 * (C + 1) := by positivity
        rw [mul_div_assoc', div_lt_iff₀ hpos]
        nlinarith
      linarith
    have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have heq : rectIntegral (fun w => F1 w / (w - z)) (-1 / 2) (7 / 8) (-1 / 4) (1 / 4) =
        2 * Real.pi * Complex.I * F1 z := sub_eq_zero.mp hd_zero
    dsimp [H]
    rw [heq, inv_mul_cancel_left₀ h2pi_ne]
  have hH_eq_D1 : ∀ z ∈ Qopen ∩ D1, H z = F1 z := by
    intro z ⟨hzQ, hzD1⟩
    by_cases hzim : z.im ≠ 0
    · exact hH_eq_im_ne z hzQ hzim
    · push Not at hzim
      have hcontH : ContinuousAt H z := (hH_diff.differentiableAt (hQopen.mem_nhds hzQ)).continuousAt
      have hcontF : ContinuousAt F1 z := (hF1.differentiableAt (isOpen_D1.mem_nhds hzD1)).continuousAt
      let seq : ℕ → ℂ := fun n => z + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I
      have hseq_tend : Tendsto seq atTop (𝓝 z) := by
        have h0 : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1) : ℝ)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have h1 : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I) atTop (𝓝 0) := by
          simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp h0).mul_const Complex.I
        simpa [seq] using h1.const_add z
      have hev : ∀ᶠ n : ℕ in atTop, H (seq n) = F1 (seq n) := by
        have hQev : ∀ᶠ n : ℕ in atTop, seq n ∈ Qopen := hseq_tend (hQopen.mem_nhds hzQ)
        filter_upwards [hQev] with n hn
        refine hH_eq_im_ne (seq n) hn ?_
        simp only [seq, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
          Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, hzim, zero_add]
        positivity
      exact tendsto_nhds_unique (hcontH.tendsto.comp hseq_tend)
        ((hcontF.tendsto.comp hseq_tend).congr' (hev.mono fun _ h => h.symm))
  classical
  let Ftilde : ℂ → ℂ := fun z => if z ∈ Qopen then H z else F1 z
  refine ⟨Ftilde, ?_, ?_⟩
  · intro z hz
    by_cases hzQ : z ∈ Qopen
    · have hev : Ftilde =ᶠ[𝓝 z] H := by
        filter_upwards [hQopen.mem_nhds hzQ] with w hw
        exact if_pos hw
      exact ((hH_diff.differentiableAt (hQopen.mem_nhds hzQ)).congr_of_eventuallyEq hev).differentiableWithinAt
    · have hzD1 : z ∈ D1 := by
        refine ⟨hz, fun hc => hzQ ?_⟩
        rcases (mem_cantorComplex_iff.mp hc) with ⟨⟨ω, hω⟩, him⟩
        have hIcc := cantorMap_mem_Icc ω
        exact ⟨⟨by linarith [hIcc.1], by linarith [hIcc.2]⟩, ⟨by linarith, by linarith⟩⟩
      have hev : Ftilde =ᶠ[𝓝 z] F1 := by
        filter_upwards [isOpen_D1.mem_nhds hzD1] with w hw
        dsimp [Ftilde]
        split_ifs with hwQ
        · exact hH_eq_D1 w ⟨hwQ, hw⟩
        · rfl
      exact ((hF1.differentiableAt (isOpen_D1.mem_nhds hzD1)).congr_of_eventuallyEq hev).differentiableWithinAt
  · intro z hzD1
    dsimp [Ftilde]
    split_ifs with hzQ
    · exact hH_eq_D1 z ⟨hzQ, hzD1⟩
    · rfl

/-! ### Section 2E: Area mean-value bound and `minimalAt 1 D 0` -/

private lemma polarCoord_symm_eq_circleMap (ρ θ : ℝ) :
    Complex.polarCoord.symm (ρ, θ) = circleMap 0 ρ θ := by
  simp only [Complex.polarCoord_symm_apply, circleMap, zero_add, Complex.exp_mul_I,
    Complex.ofReal_cos, Complex.ofReal_sin, mul_comm (Complex.sin θ) Complex.I]

private lemma area_mean_value_ball {g : ℂ → ℂ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1)) :
    (∫ z in Metric.ball (0 : ℂ) r, g z) = ((Real.pi * r ^ 2 : ℝ) : ℂ) * g 0 := by
  have hsub : Metric.closedBall (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.closedBall_subset_ball hr1
  have hg_cont : ContinuousOn g (Metric.closedBall (0 : ℂ) r) := (hg.mono hsub).continuousOn
  have hcirc : ∀ ρ ∈ Set.Ioo (0 : ℝ) r,
      (∫ θ in Set.Ioo (-Real.pi) Real.pi, g (Complex.polarCoord.symm (ρ, θ))) =
      ((2 * Real.pi : ℝ) : ℂ) * g 0 := by
    intro ρ hρ
    have hρ_pos : 0 < ρ := hρ.1
    have hρ_lt1 : ρ < 1 := hρ.2.trans hr1
    have hdc : DiffContOnCl ℂ g (Metric.ball (0 : ℂ) |ρ|) := by
      rw [abs_of_pos hρ_pos]
      refine ⟨hg.mono (Metric.ball_subset_ball hρ_lt1.le),
        hg.continuousOn.mono ?_⟩
      rw [closure_ball _ hρ_pos.ne']
      exact Metric.closedBall_subset_ball hρ_lt1
    have havg : Real.circleAverage g 0 ρ = g 0 := hdc.circleAverage
    have hper : Function.Periodic (fun θ : ℝ => g (circleMap 0 ρ θ)) (2 * Real.pi) :=
      (periodic_circleMap 0 ρ).comp g
    have hshift : (∫ θ in (-Real.pi)..Real.pi, g (circleMap 0 ρ θ)) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), g (circleMap 0 ρ θ) := by
      have h1 := hper.intervalIntegral_add_eq (-Real.pi) 0
      simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using h1
    have hioo : (∫ θ in Set.Ioo (-Real.pi) Real.pi, g (Complex.polarCoord.symm (ρ, θ))) =
        ∫ θ in (-Real.pi)..Real.pi, g (circleMap 0 ρ θ) := by
      simp_rw [polarCoord_symm_eq_circleMap]
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
    rw [hioo, hshift]
    rw [Real.circleAverage_def] at havg
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have := congrArg (fun x : ℂ => ((2 * Real.pi : ℝ) : ℂ) * x) havg
    simp only [Complex.real_smul, Complex.ofReal_inv] at this
    rwa [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr h2pi), one_mul] at this
  have h1 : (∫ z in Metric.ball (0 : ℂ) r, g z) =
      ∫ z, (Metric.ball (0 : ℂ) r).indicator g z := (integral_indicator Metric.isOpen_ball.measurableSet).symm
  rw [h1, ← Complex.integral_comp_polarCoord_symm]
  have htarget_eq : (∫ p in polarCoord.target, p.1 • (Metric.ball (0 : ℂ) r).indicator g (Complex.polarCoord.symm p)) =
      ∫ p in Set.Ioo (0 : ℝ) r ×ˢ Set.Ioo (-Real.pi) Real.pi, p.1 • g (Complex.polarCoord.symm p) := by
    have hptgt : polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := rfl
    rw [hptgt, ← integral_indicator (measurableSet_Ioi.prod measurableSet_Ioo),
      ← integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
    congr 1; ext ⟨ρ, θ⟩
    by_cases hmem : (ρ, θ) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi
    · have hρ0 : 0 < ρ := hmem.1
      have hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi := hmem.2
      have hnorm : ‖Complex.polarCoord.symm (ρ, θ)‖ = ρ := by
        rw [Complex.norm_polarCoord_symm, abs_of_pos hρ0]
      by_cases hρr : ρ < r
      · have h1' : (ρ, θ) ∈ Set.Ioo (0 : ℝ) r ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨⟨hρ0, hρr⟩, hθ⟩
        have h2' : Complex.polarCoord.symm (ρ, θ) ∈ Metric.ball (0 : ℂ) r := by
          rw [Metric.mem_ball, dist_zero_right, hnorm]; exact hρr
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem h1', Set.indicator_of_mem h2']
      · have h1' : (ρ, θ) ∉ Set.Ioo (0 : ℝ) r ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h => hρr h.1.2
        have h2' : Complex.polarCoord.symm (ρ, θ) ∉ Metric.ball (0 : ℂ) r := by
          rw [Metric.mem_ball, dist_zero_right, hnorm]; exact hρr
        rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem h1', Set.indicator_of_notMem h2', smul_zero]
    · have h1' : (ρ, θ) ∉ Set.Ioo (0 : ℝ) r ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h => hmem ⟨h.1.1, h.2⟩
      rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem h1']
  rw [htarget_eq]
  have hcont_polar : Continuous (fun p : ℝ × ℝ => Complex.polarCoord.symm p) := by
    have heq : (fun p : ℝ × ℝ => Complex.polarCoord.symm p) =
        fun p => (p.1 : ℂ) * ((Real.cos p.2 : ℂ) + (Real.sin p.2 : ℂ) * Complex.I) := by
      ext p; exact Complex.polarCoord_symm_apply p
    rw [heq]; fun_prop
  have hint_prod : IntegrableOn (fun p : ℝ × ℝ => p.1 • g (Complex.polarCoord.symm p))
      (Set.Ioo (0 : ℝ) r ×ˢ Set.Ioo (-Real.pi) Real.pi) volume := by
    have hcont : ContinuousOn (fun p : ℝ × ℝ => p.1 • g (Complex.polarCoord.symm p))
        (Set.Icc (0 : ℝ) r ×ˢ Set.Icc (-Real.pi) Real.pi) := by
      refine continuousOn_fst.smul (hg_cont.comp hcont_polar.continuousOn fun p hp => ?_)
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_nonneg hp.1.1]
      exact hp.1.2
    exact (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hint_prod
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hint_prod]
  have hinner : ∀ ρ ∈ Set.Ioo (0 : ℝ) r,
      (∫ θ in Set.Ioo (-Real.pi) Real.pi, ρ • g (Complex.polarCoord.symm (ρ, θ))) =
      ((ρ * (2 * Real.pi) : ℝ) : ℂ) * g 0 := by
    intro ρ hρ
    rw [integral_smul, hcirc ρ hρ, Complex.real_smul]
    push_cast
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo hinner, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hr0.le]
  have hmul : (∫ ρ in (0 : ℝ)..r, ((ρ * (2 * Real.pi) : ℝ) : ℂ) * g 0) =
      ((∫ ρ in (0 : ℝ)..r, ρ * (2 * Real.pi) : ℝ) : ℂ) * g 0 := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal]
  rw [hmul, intervalIntegral.integral_mul_const, integral_id]
  push_cast
  ring

private lemma area_mean_value_bound {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1)) (hg0 : g 0 = 1) :
    ENNReal.ofReal Real.pi ≤ ∫⁻ z in Metric.ball (0 : ℂ) 1, ENNReal.ofReal (‖g z‖ ^ 2) ∂volume := by
  have hfor_r : ∀ r : ℝ, 0 < r → r < 1 →
      ENNReal.ofReal (Real.pi * r ^ 2) ≤
      ∫⁻ z in Metric.ball (0 : ℂ) 1, ENNReal.ofReal (‖g z‖ ^ 2) ∂volume := by
    intro r hr0 hr1
    have hsub : Metric.closedBall (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) 1 := Metric.closedBall_subset_ball hr1
    have hcont : ContinuousOn g (Metric.closedBall (0 : ℂ) r) := (hg.mono hsub).continuousOn
    have hint_g : IntegrableOn g (Metric.ball (0 : ℂ) r) volume :=
      (hcont.integrableOn_compact (isCompact_closedBall 0 r)).mono_set Metric.ball_subset_closedBall
    have hint_re : IntegrableOn (fun z => 2 * (g z).re - 1) (Metric.ball (0 : ℂ) r) volume :=
      ((Complex.reCLM.integrable_comp hint_g).const_mul 2).sub
        (integrableOn_const (by rw [Complex.volume_ball]; exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top))
    have hint_sq : IntegrableOn (fun z => ‖g z‖ ^ 2) (Metric.ball (0 : ℂ) r) volume :=
      ((hcont.norm.pow 2).integrableOn_compact (isCompact_closedBall 0 r)).mono_set Metric.ball_subset_closedBall
    have hpt : ∀ z : ℂ, 2 * (g z).re - 1 ≤ ‖g z‖ ^ 2 := fun z => by
      have : 0 ≤ ‖g z - 1‖ ^ 2 := sq_nonneg _
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at this ⊢
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at this
      nlinarith
    have hvol_r : (volume (Metric.ball (0 : ℂ) r)).toReal = Real.pi * r ^ 2 := by
      rw [Complex.volume_ball, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
        ← ENNReal.ofReal_pow hr0.le, ← ENNReal.ofReal_mul (sq_nonneg r),
        ENNReal.toReal_ofReal (by positivity)]
      ring
    have hre_int : (∫ z in Metric.ball (0 : ℂ) r, (g z).re) = Real.pi * r ^ 2 := by
      have h1 := Complex.reCLM.integral_comp_comm hint_g
      have h2 := area_mean_value_ball hr0 hr1 hg
      rw [hg0, mul_one] at h2
      rw [h2] at h1
      simpa [← Complex.ofReal_pow, ← Complex.ofReal_mul] using h1
    have hineq : Real.pi * r ^ 2 ≤ ∫ z in Metric.ball (0 : ℂ) r, ‖g z‖ ^ 2 := by
      have hmono := setIntegral_mono hint_re hint_sq hpt
      have hlhs : (∫ z in Metric.ball (0 : ℂ) r, (2 * (g z).re - 1)) = Real.pi * r ^ 2 := by
        change (∫ z in Metric.ball (0 : ℂ) r, (2 * Complex.reCLM (g z) - (1 : ℝ))) = Real.pi * r ^ 2
        rw [integral_sub ((Complex.reCLM.integrable_comp hint_g).const_mul 2)
          (integrableOn_const (by rw [Complex.volume_ball]; exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top)),
          integral_const_mul, setIntegral_const, smul_eq_mul, mul_one]
        change 2 * (∫ z in Metric.ball (0 : ℂ) r, (g z).re) - (volume (Metric.ball (0 : ℂ) r)).toReal = Real.pi * r ^ 2
        rw [hre_int, hvol_r]
        ring
      linarith
    calc ENNReal.ofReal (Real.pi * r ^ 2)
        ≤ ENNReal.ofReal (∫ z in Metric.ball (0 : ℂ) r, ‖g z‖ ^ 2) := ENNReal.ofReal_le_ofReal hineq
      _ = ∫⁻ z in Metric.ball (0 : ℂ) r, ENNReal.ofReal (‖g z‖ ^ 2) ∂volume :=
          ofReal_integral_eq_lintegral_ofReal hint_sq (Eventually.of_forall fun _ => sq_nonneg _)
      _ ≤ ∫⁻ z in Metric.ball (0 : ℂ) 1, ENNReal.ofReal (‖g z‖ ^ 2) ∂volume :=
          lintegral_mono_set (Metric.ball_subset_ball hr1.le)
  have htend : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.pi * (1 - 1 / ((n : ℝ) + 2)) ^ 2))
      atTop (𝓝 (ENNReal.ofReal Real.pi)) := by
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    have h0 : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 2) : ℝ)) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine this.congr fun n => ?_
      dsimp; push_cast; ring_nf
    have h1 : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2) : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub h0
    simpa using (h1.pow 2).const_mul Real.pi
  refine le_of_tendsto htend (Eventually.of_forall fun n => ?_)
  have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hlt1 : 1 / ((n : ℝ) + 2) < 1 := by rw [div_lt_one hpos]; linarith
  have hpos2 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  exact hfor_r (1 - 1 / ((n : ℝ) + 2)) (by linarith) (by linarith)

private lemma minimalAt_D : OMA.S_mo_65121.minimalAt 1 D (0 : OMA.S_mo_65121.CSpace 1) := by
  intro E F hbih hdet
  by_cases hEtop : volume E = ⊤
  · rw [hEtop]; exact le_top
  have hElt : volume E < ⊤ := lt_top_iff_ne_top.mpr hEtop
  rcases hbih with ⟨hEopen, _hEconn, hFdiff, hFmaps, G, _hGdiff, hGmaps, hGF, hFG⟩
  let e : (Fin 1 → ℂ) ≃L[ℂ] ℂ := ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ
  let E1 : Set ℂ := e '' E
  let F1 : ℂ → ℂ := fun w => F (fun _ => w) 0
  have he_pre : E = MeasurableEquiv.funUnique (Fin 1) ℂ ⁻¹' E1 := by
    ext x
    constructor
    · intro hx; exact ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, hxy⟩
      have : y = x := by ext i; fin_cases i; exact hxy
      rwa [← this]
  have hvolE : volume E = volume E1 := by
    rw [he_pre]
    exact (volume_preserving_funUnique (Fin 1) ℂ).measure_preimage_equiv E1
  have hF1_diff : DifferentiableOn ℂ F1 D1 := by
    intro w hw
    have hwD : (fun _ : Fin 1 => w) ∈ D := hw
    have hFd : DifferentiableAt ℂ F (fun _ : Fin 1 => w) :=
      hFdiff.differentiableAt (isOpen_D.mem_nhds hwD)
    have hcomp : DifferentiableAt ℂ (fun u : ℂ => e (F (e.symm u))) w :=
      e.differentiableAt.comp _ (hFd.comp w e.symm.differentiableAt)
    exact hcomp.differentiableWithinAt
  have hF1_img : F1 '' D1 = E1 := by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨F (fun _ => w), hFmaps hw, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨G y 0, hGmaps hy, ?_⟩
      have hGy : (fun _ : Fin 1 => G y 0) = G y := by ext i; fin_cases i; rfl
      change F (fun _ => G y 0) 0 = y 0
      rw [hGy, hFG y hy]
  have hF1_inj : Set.InjOn F1 D1 := by
    intro w₁ hw₁ w₂ hw₂ hEq
    have h1 : F (fun _ : Fin 1 => w₁) = F (fun _ : Fin 1 => w₂) := by
      ext i; fin_cases i; exact hEq
    have h2 : G (F (fun _ : Fin 1 => w₁)) = G (F (fun _ : Fin 1 => w₂)) := congrArg G h1
    rw [hGF _ hw₁, hGF _ hw₂] at h2
    exact congrFun h2 0
  have hF1_deriv0 : deriv F1 0 = 1 := by
    have hFd0 : DifferentiableAt ℂ F (0 : OMA.S_mo_65121.CSpace 1) :=
      hFdiff.differentiableAt (isOpen_D.mem_nhds zero_mem_D)
    have hd := det_fderiv_fin1 hFd0
    rw [hdet] at hd
    exact hd.symm
  have hcov : volume E1 = ∫⁻ w in D1, ENNReal.ofReal (‖deriv F1 w‖ ^ 2) ∂volume := by
    rw [← hF1_img]
    have hderiv_real : ∀ w ∈ D1, HasFDerivWithinAt F1
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv F1 w)).restrictScalars ℝ) D1 w := by
      intro w hw
      exact ((hF1_diff.differentiableAt (isOpen_D1.mem_nhds hw)).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
    have h1 := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume isOpen_D1.measurableSet
      hderiv_real hF1_inj (fun _ => (1 : ℝ≥0∞))
    simp only [lintegral_const, Measure.restrict_apply_univ, one_mul, mul_one] at h1
    rw [h1]
    refine setLIntegral_congr_fun isOpen_D1.measurableSet fun w _ => ?_
    rw [det_smulRight_real, abs_of_nonneg (sq_nonneg _)]
  have hL2 : (∫⁻ w in D1, ENNReal.ofReal (‖deriv F1 w‖ ^ 2) ∂volume) < ⊤ := by
    rwa [← hcov, ← hvolE]
  rcases removable_singularity_L2 hF1_diff hL2 with ⟨Ftilde, hFt_diff, hFt_eq⟩
  have hderiv_eq : ∀ w ∈ D1, deriv Ftilde w = deriv F1 w := by
    intro w hw
    have hev : Ftilde =ᶠ[𝓝 w] F1 := by
      filter_upwards [isOpen_D1.mem_nhds hw] with u hu
      exact hFt_eq u hu
    exact hev.deriv_eq
  have hg_diff : DifferentiableOn ℂ (deriv Ftilde) (Metric.ball (0 : ℂ) 1) :=
    hFt_diff.deriv Metric.isOpen_ball
  have hg0 : deriv Ftilde 0 = 1 := by
    rw [hderiv_eq 0 zero_mem_D1, hF1_deriv0]
  have hbound := area_mean_value_bound hg_diff hg0
  have hball_eq_D1 : (∫⁻ w in Metric.ball (0 : ℂ) 1, ENNReal.ofReal (‖deriv Ftilde w‖ ^ 2) ∂volume) =
      ∫⁻ w in D1, ENNReal.ofReal (‖deriv F1 w‖ ^ 2) ∂volume := by
    have hae : (D1 : Set ℂ) =ᵐ[volume] Metric.ball (0 : ℂ) 1 :=
      sdiff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right volume_cantorComplex)
    rw [← setLIntegral_congr hae]
    exact setLIntegral_congr_fun isOpen_D1.measurableSet fun w hw => by rw [hderiv_eq w hw]
  rw [volume_D, hvolE, hcov, ← hball_eq_D1]
  exact hbound


/-! ### Section 3: Cantor measure, Cauchy transform, and disproof of `reproducingSection` -/

private noncomputable def fairCoin : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

private lemma isProbabilityMeasure_fairCoin : IsProbabilityMeasure fairCoin := by
  constructor
  simp [fairCoin, ENNReal.inv_two_add_inv_two]

private lemma fairCoin_singleton (b : Bool) : fairCoin {b} = (1 / 2 : ℝ≥0∞) := by
  cases b <;> simp [fairCoin]

private noncomputable def cantorMeasure : Measure Omega :=
  Measure.infinitePi (fun _ : ℕ => fairCoin)

private lemma isProbabilityMeasure_cantorMeasure : IsProbabilityMeasure cantorMeasure := by
  constructor
  have h : (Set.univ : Set Omega) = Set.pi (∅ : Finset ℕ) (fun _ => Set.univ) := by simp
  rw [h, cantorMeasure, @Measure.infinitePi_pi ℕ (fun _ => Bool) _ (fun _ => fairCoin)
    (fun _ => isProbabilityMeasure_fairCoin) _ _ (fun _ _ => MeasurableSet.univ)]
  simp

private lemma cantorMeasure_singleton (ω : Omega) : cantorMeasure {ω} = 0 := by
  refine le_antisymm ?_ bot_le
  have hle : ∀ n : ℕ, cantorMeasure {ω} ≤ (1 / 2 : ℝ≥0∞) ^ n := by
    intro n
    have hsub : ({ω} : Set Omega) ⊆ Set.pi (Finset.range n) (fun k => {ω k}) := by
      intro x hx k _
      rcases Set.mem_singleton_iff.mp hx with rfl
      exact Set.mem_singleton _
    calc cantorMeasure {ω}
        ≤ cantorMeasure (Set.pi (Finset.range n) (fun k => {ω k})) := measure_mono hsub
      _ = ∏ k ∈ Finset.range n, fairCoin {ω k} :=
          @Measure.infinitePi_pi ℕ (fun _ => Bool) _ (fun _ => fairCoin)
            (fun _ => isProbabilityMeasure_fairCoin) _ _ (fun k _ => measurableSet_singleton _)
      _ = (1 / 2 : ℝ≥0∞) ^ n := by
          simp [fairCoin_singleton]
  have htend : Tendsto (fun n : ℕ => (1 / 2 : ℝ≥0∞) ^ n) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  exact ge_of_tendsto htend (Eventually.of_forall hle)

private lemma cantorMap_sep {ω₁ ω₂ : Omega} {m : ℕ}
    (hpre : ∀ k < m, ω₁ k = ω₂ k) (hdiff : ω₁ m ≠ ω₂ m) :
    (1 / 2 : ℝ) * (3 : ℝ)⁻¹ ^ (m + 1) ≤ |cantorMap ω₁ - cantorMap ω₂| := by
  unfold cantorMap
  have hsub : (1 / 4 + ∑' k : ℕ, cantorTerm ω₁ k) - (1 / 4 + ∑' k : ℕ, cantorTerm ω₂ k) =
      ∑' k : ℕ, (cantorTerm ω₁ k - cantorTerm ω₂ k) := by
    rw [add_sub_add_left_eq_sub, ← (summable_cantorTerm ω₁).tsum_sub (summable_cantorTerm ω₂)]
  rw [hsub]
  have hsum : Summable (fun k : ℕ => cantorTerm ω₁ k - cantorTerm ω₂ k) :=
    (summable_cantorTerm ω₁).sub (summable_cantorTerm ω₂)
  rw [← hsum.sum_add_tsum_nat_add (m + 1), Finset.sum_range_succ]
  have hzero : ∑ k ∈ Finset.range m, (cantorTerm ω₁ k - cantorTerm ω₂ k) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    simp [cantorTerm, hpre k (Finset.mem_range.mp hk)]
  rw [hzero, zero_add]
  have hm_abs : |cantorTerm ω₁ m - cantorTerm ω₂ m| = (3 : ℝ)⁻¹ ^ (m + 1) := by
    unfold cantorTerm
    cases h1 : ω₁ m <;> cases h2 : ω₂ m
    · exact (hdiff (h1.trans h2.symm)).elim
    · simp [abs_of_pos]
    · simp [abs_of_pos]
    · exact (hdiff (h1.trans h2.symm)).elim
  have htail_abs : |∑' k : ℕ, (cantorTerm ω₁ (k + (m + 1)) - cantorTerm ω₂ (k + (m + 1)))| ≤
      (1 / 2 : ℝ) * (3 : ℝ)⁻¹ ^ (m + 1) := by
    have hsum_tail : Summable (fun k : ℕ => cantorTerm ω₁ (k + (m + 1)) - cantorTerm ω₂ (k + (m + 1))) :=
      hsum.comp_injective (add_left_injective (m + 1))
    have hdom_sum : Summable (fun k : ℕ => (3 : ℝ)⁻¹ ^ ((m + 1) + k + 1)) := by
      have : (fun k : ℕ => (3 : ℝ)⁻¹ ^ ((m + 1) + k + 1)) = fun k => (3 : ℝ)⁻¹ ^ (k + (m + 1) + 1) := by
        ext k; congr 1; omega
      rw [this]
      exact summable_inv_three_succ.comp_injective (add_left_injective (m + 1))
    have hpt : ∀ k : ℕ, ‖cantorTerm ω₁ (k + (m + 1)) - cantorTerm ω₂ (k + (m + 1))‖ ≤
        (3 : ℝ)⁻¹ ^ ((m + 1) + k + 1) := fun k => by
      rw [Real.norm_eq_abs, abs_le]
      have h10 := cantorTerm_nonneg ω₁ (k + (m + 1))
      have h20 := cantorTerm_nonneg ω₂ (k + (m + 1))
      have h1u : cantorTerm ω₁ (k + (m + 1)) ≤ (3 : ℝ)⁻¹ ^ ((m + 1) + k + 1) := by
        simpa [add_comm k (m + 1)] using cantorTerm_le ω₁ (k + (m + 1))
      have h2u : cantorTerm ω₂ (k + (m + 1)) ≤ (3 : ℝ)⁻¹ ^ ((m + 1) + k + 1) := by
        simpa [add_comm k (m + 1)] using cantorTerm_le ω₂ (k + (m + 1))
      constructor <;> linarith
    have h1 := norm_tsum_le_tsum_norm hsum_tail.norm
    have h2 := hsum_tail.norm.tsum_le_tsum hpt hdom_sum
    rw [Real.norm_eq_abs] at h1
    rw [tsum_tail_inv_three] at h2
    exact h1.trans h2
  have htri := abs_sub_abs_le_abs_add (cantorTerm ω₁ m - cantorTerm ω₂ m)
    (∑' k : ℕ, (cantorTerm ω₁ (k + (m + 1)) - cantorTerm ω₂ (k + (m + 1))))
  linarith

private lemma sqrt_pow_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    Real.sqrt (x ^ n) = (Real.sqrt x) ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hx k), ih]

private lemma cantorMeasure_energy_bound (ω₁ : Omega) :
    (∫⁻ ω₂, ENNReal.ofReal (Real.sqrt |cantorMap ω₁ - cantorMap ω₂|)⁻¹ ∂cantorMeasure) ≤
      ENNReal.ofReal (Real.sqrt 2 * (Real.sqrt 3 / 2 / (1 - Real.sqrt 3 / 2))) := by
  let A : ℕ → Set Omega := fun m =>
    Set.pi (Finset.range (m + 1)) (fun k => if k < m then {ω₁ k} else {!ω₁ m})
  have hA_meas : ∀ m, MeasurableSet (A m) := fun m =>
    MeasurableSet.pi (Finset.countable_toSet _) fun k _ => by
      split_ifs <;> exact measurableSet_singleton _
  have hA_vol : ∀ m, cantorMeasure (A m) = (1 / 2 : ℝ≥0∞) ^ (m + 1) := fun m => by
    rw [cantorMeasure, @Measure.infinitePi_pi ℕ (fun _ => Bool) _ (fun _ => fairCoin)
      (fun _ => isProbabilityMeasure_fairCoin) _ _ (fun k _ => by split_ifs <;> exact measurableSet_singleton _)]
    calc ∏ k ∈ Finset.range (m + 1), fairCoin (if k < m then {ω₁ k} else {!ω₁ m})
        = ∏ _k ∈ Finset.range (m + 1), (1 / 2 : ℝ≥0∞) := by
            refine Finset.prod_congr rfl fun k _ => ?_
            split_ifs <;> exact fairCoin_singleton _
      _ = (1 / 2 : ℝ≥0∞) ^ (m + 1) := by simp
  have hcover : (Set.univ \ {ω₁} : Set Omega) ⊆ ⋃ m : ℕ, A m := by
    intro ω₂ ⟨_, hne⟩
    have hex : ∃ k : ℕ, ω₁ k ≠ ω₂ k := by
      by_contra h
      push Not at h
      exact hne (Set.mem_singleton_iff.mpr (funext fun k => (h k).symm))
    classical
    let m := Nat.find hex
    have hm_diff : ω₁ m ≠ ω₂ m := Nat.find_spec hex
    have hm_pre : ∀ k < m, ω₁ k = ω₂ k := fun k hk => by
      by_contra h
      exact Nat.find_min hex hk h
    refine Set.mem_iUnion.mpr ⟨m, ?_⟩
    intro k hk
    have hk_lt : k < m + 1 := Finset.mem_range.mp hk
    dsimp only
    split_ifs with hlt
    · exact Set.mem_singleton_iff.mpr (hm_pre k hlt).symm
    · have hkm : k = m := by omega
      subst hkm
      rw [Set.mem_singleton_iff]
      cases h1 : ω₁ m <;> cases h2 : ω₂ m
      · exact (hm_diff (h1.trans h2.symm)).elim
      · rfl
      · rfl
      · exact (hm_diff (h1.trans h2.symm)).elim
  have hle_sum : (∫⁻ ω₂, ENNReal.ofReal (Real.sqrt |cantorMap ω₁ - cantorMap ω₂|)⁻¹ ∂cantorMeasure) ≤
      ∑' m : ℕ, ENNReal.ofReal (Real.sqrt 2 * (Real.sqrt 3 / 2) ^ (m + 1)) := by
    have hae : (Set.univ \ {ω₁} : Set Omega) =ᵐ[cantorMeasure] Set.univ :=
      sdiff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right (cantorMeasure_singleton ω₁))
    calc (∫⁻ ω₂, ENNReal.ofReal (Real.sqrt |cantorMap ω₁ - cantorMap ω₂|)⁻¹ ∂cantorMeasure)
        = ∫⁻ ω₂ in Set.univ \ {ω₁}, ENNReal.ofReal (Real.sqrt |cantorMap ω₁ - cantorMap ω₂|)⁻¹ ∂cantorMeasure := by
            rw [setLIntegral_congr hae, Measure.restrict_univ]
      _ ≤ ∫⁻ ω₂ in ⋃ m : ℕ, A m, ENNReal.ofReal (Real.sqrt |cantorMap ω₁ - cantorMap ω₂|)⁻¹ ∂cantorMeasure :=
            lintegral_mono_set hcover
      _ ≤ ∑' m : ℕ, ∫⁻ ω₂ in A m, ENNReal.ofReal (Real.sqrt |cantorMap ω₁ - cantorMap ω₂|)⁻¹ ∂cantorMeasure :=
            lintegral_iUnion_le _ _
      _ ≤ ∑' m : ℕ, ENNReal.ofReal (Real.sqrt 2 * (Real.sqrt 3 / 2) ^ (m + 1)) := by
            refine ENNReal.tsum_le_tsum fun m => ?_
            have hpt : ∀ ω₂ ∈ A m,
                ENNReal.ofReal (Real.sqrt |cantorMap ω₁ - cantorMap ω₂|)⁻¹ ≤
                ENNReal.ofReal (Real.sqrt 2 * (Real.sqrt 3) ^ (m + 1)) := by
              intro ω₂ hω₂
              have hpre : ∀ k < m, ω₁ k = ω₂ k := fun k hk => by
                have hmem := hω₂ k (Finset.mem_range.mpr (by omega))
                dsimp only at hmem
                rw [if_pos hk, Set.mem_singleton_iff] at hmem
                exact hmem.symm
              have hdiff : ω₁ m ≠ ω₂ m := by
                have hmem := hω₂ m (Finset.mem_range.mpr (Nat.lt_succ_self m))
                dsimp only at hmem
                rw [if_neg (lt_irrefl m), Set.mem_singleton_iff] at hmem
                intro heq
                rw [← heq] at hmem
                cases h : ω₁ m <;> simp [h] at hmem
              have hsep := cantorMap_sep hpre hdiff
              refine ENNReal.ofReal_le_ofReal ?_
              have hsq : Real.sqrt ((1 / 2 : ℝ) * (3 : ℝ)⁻¹ ^ (m + 1)) ≤ Real.sqrt |cantorMap ω₁ - cantorMap ω₂| :=
                Real.sqrt_le_sqrt hsep
              have hpos_lhs : 0 < Real.sqrt ((1 / 2 : ℝ) * (3 : ℝ)⁻¹ ^ (m + 1)) :=
                Real.sqrt_pos.mpr (by positivity)
              have hinv := inv_anti₀ hpos_lhs hsq
              refine hinv.trans_eq ?_
              rw [Real.sqrt_mul (by norm_num), sqrt_pow_nonneg (by norm_num), one_div,
                Real.sqrt_inv, Real.sqrt_inv, mul_inv, inv_inv, inv_pow, inv_inv]
            calc ∫⁻ ω₂ in A m, ENNReal.ofReal (Real.sqrt |cantorMap ω₁ - cantorMap ω₂|)⁻¹ ∂cantorMeasure
                ≤ ∫⁻ _ω₂ in A m, ENNReal.ofReal (Real.sqrt 2 * (Real.sqrt 3) ^ (m + 1)) ∂cantorMeasure :=
                  setLIntegral_mono_ae' (hA_meas m) (Eventually.of_forall hpt)
              _ = ENNReal.ofReal (Real.sqrt 2 * (Real.sqrt 3) ^ (m + 1)) * cantorMeasure (A m) := by
                  rw [lintegral_const, Measure.restrict_apply_univ]
              _ = ENNReal.ofReal (Real.sqrt 2 * (Real.sqrt 3 / 2) ^ (m + 1)) := by
                  have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
                    rw [ENNReal.ofReal_div_of_pos zero_lt_two]; simp
                  rw [hA_vol m, hhalf, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
                  congr 1
                  rw [div_pow, div_pow]
                  ring
  have hratio_lt : Real.sqrt 3 / 2 < 1 := by
    rw [div_lt_one (by norm_num : (0 : ℝ) < 2)]
    have h1 : Real.sqrt 3 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h2 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hsum_real : Summable (fun m : ℕ => Real.sqrt 2 * (Real.sqrt 3 / 2) ^ (m + 1)) := by
    have : (fun m : ℕ => Real.sqrt 2 * (Real.sqrt 3 / 2) ^ (m + 1)) =
        fun m => (Real.sqrt 2 * (Real.sqrt 3 / 2)) * (Real.sqrt 3 / 2) ^ m := by
      ext m; ring
    rw [this]
    exact (summable_geometric_of_lt_one (by positivity) hratio_lt).mul_left _
  have htsum_eq : (∑' m : ℕ, ENNReal.ofReal (Real.sqrt 2 * (Real.sqrt 3 / 2) ^ (m + 1))) =
      ENNReal.ofReal (Real.sqrt 2 * (Real.sqrt 3 / 2 / (1 - Real.sqrt 3 / 2))) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum_real]
    congr 1
    have : (fun m : ℕ => Real.sqrt 2 * (Real.sqrt 3 / 2) ^ (m + 1)) =
        fun m => (Real.sqrt 2 * (Real.sqrt 3 / 2)) * (Real.sqrt 3 / 2) ^ m := by
      ext m; ring
    rw [this, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hratio_lt]
    ring
  exact hle_sum.trans_eq htsum_eq

private lemma inv_mul_inv_le_sqrt_bound {z x y : ℂ} (hx : z ≠ x) (hy : z ≠ y) (hxy : x ≠ y) :
    (‖z - x‖ * ‖z - y‖)⁻¹ ≤
      (Real.sqrt 2 / Real.sqrt ‖x - y‖) *
        ((‖z - x‖ * Real.sqrt ‖z - x‖)⁻¹ + (‖z - y‖ * Real.sqrt ‖z - y‖)⁻¹) := by
  set a : ℝ := ‖z - x‖
  set b : ℝ := ‖z - y‖
  set d : ℝ := ‖x - y‖
  have ha : 0 < a := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hb : 0 < b := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have htri : d ≤ a + b := by
    have : x - y = (z - y) - (z - x) := by ring
    calc d = ‖(z - y) - (z - x)‖ := by rw [← this]
      _ ≤ ‖z - y‖ + ‖z - x‖ := norm_sub_le _ _
      _ = a + b := by ring
  have haux : ∀ {u v : ℝ}, 0 < u → 0 < v → d ≤ u + v → u ≤ v →
      (u * v)⁻¹ ≤ (Real.sqrt 2 / Real.sqrt d) * (u * Real.sqrt u)⁻¹ := by
    intro u v hu hv hduv huv
    have hv1 : d / 2 ≤ v := by linarith
    have hv_sq : (d / 2) * u ≤ v ^ 2 := by
      calc (d / 2) * u ≤ v * v := mul_le_mul hv1 huv hu.le hv.le
        _ = v ^ 2 := (sq v).symm
    have hsqrt_le : Real.sqrt (d / 2) * Real.sqrt u ≤ v := by
      rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ d / 2), ← Real.sqrt_sq hv.le]
      exact Real.sqrt_le_sqrt hv_sq
    have hmul : (Real.sqrt d / Real.sqrt 2) * (u * Real.sqrt u) ≤ u * v := by
      have hdiv : Real.sqrt (d / 2) = Real.sqrt d / Real.sqrt 2 := Real.sqrt_div hd.le 2
      rw [hdiv] at hsqrt_le
      calc (Real.sqrt d / Real.sqrt 2) * (u * Real.sqrt u)
          = u * ((Real.sqrt d / Real.sqrt 2) * Real.sqrt u) := by ring
        _ ≤ u * v := mul_le_mul_of_nonneg_left hsqrt_le hu.le
    have hpos_lhs : 0 < (Real.sqrt d / Real.sqrt 2) * (u * Real.sqrt u) := by positivity
    have hinv := inv_anti₀ hpos_lhs hmul
    refine hinv.trans_eq ?_
    rw [mul_inv, inv_div]
  rcases le_total a b with hab | hba
  · have h1 := haux ha hb htri hab
    have h2 : 0 ≤ (Real.sqrt 2 / Real.sqrt d) * (b * Real.sqrt b)⁻¹ := by positivity
    linarith
  · have h1 := haux hb ha (by linarith) hba
    have h2 : 0 ≤ (Real.sqrt 2 / Real.sqrt d) * (a * Real.sqrt a)⁻¹ := by positivity
    rw [mul_comm a b]
    linarith

private lemma lintegral_ball_norm_mul_sqrt_inv (x : ℂ) (hx : ‖x‖ < 1) :
    (∫⁻ z in Metric.ball (0 : ℂ) 1, ENNReal.ofReal (‖z - x‖ * Real.sqrt ‖z - x‖)⁻¹ ∂volume) ≤
      ENNReal.ofReal (4 * Real.pi * Real.sqrt 2) := by
  have hsub : Metric.ball (0 : ℂ) 1 ⊆ Metric.ball x 2 := fun z hz => by
    rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
    rw [sub_zero] at hz
    calc ‖z - x‖ ≤ ‖z‖ + ‖x‖ := norm_sub_le _ _
      _ < 1 + 1 := add_lt_add hz hx
      _ = 2 := by norm_num
  have hshift : (∫⁻ z in Metric.ball x 2, ENNReal.ofReal (‖z - x‖ * Real.sqrt ‖z - x‖)⁻¹ ∂volume) =
      ∫⁻ w in Metric.ball (0 : ℂ) 2, ENNReal.ofReal (‖w‖ * Real.sqrt ‖w‖)⁻¹ ∂volume := by
    have hpre : Metric.ball x 2 = (fun z : ℂ => z - x) ⁻¹' Metric.ball (0 : ℂ) 2 := by
      ext z; simp [Metric.mem_ball, dist_eq_norm]
    rw [hpre]
    exact (measurePreserving_sub_right volume x).setLIntegral_comp_preimage_emb
      (measurableEmbedding_subRight x) (fun w => ENNReal.ofReal (‖w‖ * Real.sqrt ‖w‖)⁻¹)
      (Metric.ball (0 : ℂ) 2)
  calc (∫⁻ z in Metric.ball (0 : ℂ) 1, ENNReal.ofReal (‖z - x‖ * Real.sqrt ‖z - x‖)⁻¹ ∂volume)
      ≤ ∫⁻ z in Metric.ball x 2, ENNReal.ofReal (‖z - x‖ * Real.sqrt ‖z - x‖)⁻¹ ∂volume :=
        lintegral_mono_set hsub
    _ = ∫⁻ w in Metric.ball (0 : ℂ) 2, ENNReal.ofReal (‖w‖ * Real.sqrt ‖w‖)⁻¹ ∂volume := hshift
    _ = ENNReal.ofReal (4 * Real.pi * Real.sqrt 2) := by
        rw [← lintegral_indicator Metric.isOpen_ball.measurableSet, ← Complex.lintegral_comp_polarCoord_symm]
        have hrew : (∫⁻ p in polarCoord.target,
              ENNReal.ofReal p.1 • (Metric.ball (0 : ℂ) 2).indicator
                (fun w => ENNReal.ofReal (‖w‖ * Real.sqrt ‖w‖)⁻¹) (Complex.polarCoord.symm p)) =
            ∫⁻ p in Set.Ioo (0 : ℝ) 2 ×ˢ Set.Ioo (-Real.pi) Real.pi,
              ENNReal.ofReal (Real.sqrt p.1)⁻¹ ∂volume := by
          have hptgt : polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := rfl
          rw [hptgt, ← lintegral_indicator (measurableSet_Ioi.prod measurableSet_Ioo),
            ← lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
          congr 1; ext ⟨ρ, θ⟩
          by_cases hmem : (ρ, θ) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi
          · have hρ0 : 0 < ρ := hmem.1
            have hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi := hmem.2
            have hnorm : ‖Complex.polarCoord.symm (ρ, θ)‖ = ρ := by
              rw [Complex.norm_polarCoord_symm, abs_of_pos hρ0]
            by_cases hρ2 : ρ < 2
            · have h1' : (ρ, θ) ∈ Set.Ioo (0 : ℝ) 2 ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨⟨hρ0, hρ2⟩, hθ⟩
              have h2' : Complex.polarCoord.symm (ρ, θ) ∈ Metric.ball (0 : ℂ) 2 := by
                rw [Metric.mem_ball, dist_zero_right, hnorm]; exact hρ2
              simp only [Set.indicator_of_mem hmem, Set.indicator_of_mem h1', Set.indicator_of_mem h2',
                hnorm, smul_eq_mul, ← ENNReal.ofReal_mul hρ0.le]
              congr 1
              have hρne : ρ ≠ 0 := hρ0.ne'
              field_simp [hρne]
            · have h1' : (ρ, θ) ∉ Set.Ioo (0 : ℝ) 2 ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h => hρ2 h.1.2
              have h2' : Complex.polarCoord.symm (ρ, θ) ∉ Metric.ball (0 : ℂ) 2 := by
                rw [Metric.mem_ball, dist_zero_right, hnorm]; exact hρ2
              rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem h1', Set.indicator_of_notMem h2', smul_zero]
          · have h1' : (ρ, θ) ∉ Set.Ioo (0 : ℝ) 2 ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h => hmem ⟨h.1.1, h.2⟩
            rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem h1']
        rw [hrew, Measure.volume_eq_prod, ← Measure.prod_restrict,
          lintegral_prod _ (by fun_prop)]
        simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo,
          show Real.pi - -Real.pi = 2 * Real.pi by ring]
        rw [lintegral_mul_const _ (by fun_prop)]
        have hsqrt_int : (∫⁻ ρ in Set.Ioo (0 : ℝ) 2, ENNReal.ofReal (Real.sqrt ρ)⁻¹ ∂volume) =
            ENNReal.ofReal (2 * Real.sqrt 2) := by
          have hstep : ∀ δ : ℝ, 0 < δ → δ < 2 →
              (∫⁻ ρ in Set.Ioo δ 2, ENNReal.ofReal (Real.sqrt ρ)⁻¹ ∂volume) =
              ENNReal.ofReal (2 * Real.sqrt 2 - 2 * Real.sqrt δ) := by
            intro δ hδ0 hδ2
            have hcont : ContinuousOn (fun ρ : ℝ => (Real.sqrt ρ)⁻¹) (Set.Icc δ 2) :=
              ContinuousOn.inv₀ Real.continuous_sqrt.continuousOn fun ρ hρ =>
                (Real.sqrt_pos.mpr (by linarith [hρ.1])).ne'
            have hint : IntegrableOn (fun ρ : ℝ => (Real.sqrt ρ)⁻¹) (Set.Ioo δ 2) volume :=
              (hcont.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
            rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => by positivity),
              ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hδ2.le]
            congr 1
            have hderiv : ∀ ρ ∈ Set.uIcc δ 2, HasDerivAt (fun t : ℝ => 2 * Real.sqrt t) (Real.sqrt ρ)⁻¹ ρ := by
              intro ρ hρ
              rw [Set.uIcc_of_le hδ2.le] at hρ
              have hρpos : 0 < ρ := by linarith [hρ.1]
              have hd := (Real.hasDerivAt_sqrt hρpos.ne').const_mul 2
              refine hd.congr_deriv ?_
              have hsqne : Real.sqrt ρ ≠ 0 := (Real.sqrt_pos.mpr hρpos).ne'
              field_simp [hsqne]
            exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
              (hcont.intervalIntegrable_of_Icc hδ2.le)
          have hsup : Set.Ioo (0 : ℝ) 2 = ⋃ n : ℕ, Set.Ioo (1 / ((n : ℝ) + 1)) 2 := by
            ext ρ
            constructor
            · rintro ⟨h0, h2⟩
              rcases exists_nat_one_div_lt h0 with ⟨n, hn⟩
              exact Set.mem_iUnion.mpr ⟨n, hn, h2⟩
            · rintro ⟨_, ⟨n, rfl⟩, ⟨h1, h2⟩⟩
              exact ⟨lt_trans (by positivity) h1, h2⟩
          have hmono : Monotone (fun n : ℕ =>
              (Set.Ioo (1 / ((n : ℝ) + 1)) 2).indicator (fun ρ : ℝ => ENNReal.ofReal (Real.sqrt ρ)⁻¹)) := by
            intro m n hmn ρ
            dsimp only
            by_cases h : ρ ∈ Set.Ioo (1 / ((m : ℝ) + 1)) 2
            · have h' : ρ ∈ Set.Ioo (1 / ((n : ℝ) + 1)) 2 :=
                ⟨lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by gcongr)) h.1, h.2⟩
              rw [Set.indicator_of_mem h, Set.indicator_of_mem h']
            · rw [Set.indicator_of_notMem h]
              exact bot_le
          have hsup_fn : (Set.Ioo (0 : ℝ) 2).indicator (fun ρ : ℝ => ENNReal.ofReal (Real.sqrt ρ)⁻¹) =
              fun ρ => ⨆ n : ℕ, (Set.Ioo (1 / ((n : ℝ) + 1)) 2).indicator (fun ρ : ℝ => ENNReal.ofReal (Real.sqrt ρ)⁻¹) ρ := by
            ext ρ
            by_cases h : ρ ∈ Set.Ioo (0 : ℝ) 2
            · rw [Set.indicator_of_mem h]
              rcases exists_nat_one_div_lt h.1 with ⟨n0, hn0⟩
              apply le_antisymm
              · refine le_iSup_of_le n0 ?_
                have hmem_n0 : ρ ∈ Set.Ioo (1 / ((n0 : ℝ) + 1)) 2 := ⟨hn0, h.2⟩
                rw [Set.indicator_of_mem hmem_n0]
              · refine iSup_le fun n => ?_
                by_cases hn : ρ ∈ Set.Ioo (1 / ((n : ℝ) + 1)) 2
                · rw [Set.indicator_of_mem hn]
                · rw [Set.indicator_of_notMem hn]; exact bot_le
            · rw [Set.indicator_of_notMem h]
              symm
              refine iSup_eq_bot.mpr fun n => ?_
              have hn : ρ ∉ Set.Ioo (1 / ((n : ℝ) + 1)) 2 := fun hx => h ⟨lt_trans (by positivity) hx.1, hx.2⟩
              rw [Set.indicator_of_notMem hn]; rfl
          have hmeas_ind : ∀ n : ℕ, Measurable
              ((Set.Ioo (1 / ((n : ℝ) + 1)) 2).indicator (fun ρ : ℝ => ENNReal.ofReal (Real.sqrt ρ)⁻¹)) := fun n =>
            (ENNReal.measurable_ofReal.comp Real.continuous_sqrt.measurable.inv).indicator measurableSet_Ioo
          rw [← lintegral_indicator measurableSet_Ioo, hsup_fn,
            lintegral_iSup hmeas_ind hmono]
          have heq : ∀ n : ℕ, (∫⁻ ρ, (Set.Ioo (1 / ((n : ℝ) + 1)) 2).indicator (fun ρ : ℝ => ENNReal.ofReal (Real.sqrt ρ)⁻¹) ρ ∂volume) =
              ENNReal.ofReal (2 * Real.sqrt 2 - 2 * Real.sqrt (1 / ((n : ℝ) + 1))) := fun n => by
            rw [lintegral_indicator measurableSet_Ioo]
            refine hstep (1 / ((n : ℝ) + 1)) (by positivity) ?_
            have : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
            linarith
          simp_rw [heq]
          apply le_antisymm
          · refine iSup_le fun n => ENNReal.ofReal_le_ofReal ?_
            linarith [Real.sqrt_nonneg (1 / ((n : ℝ) + 1))]
          · have htend : Tendsto (fun n : ℕ => ENNReal.ofReal (2 * Real.sqrt 2 - 2 * Real.sqrt (1 / ((n : ℝ) + 1))))
                atTop (𝓝 (ENNReal.ofReal (2 * Real.sqrt 2))) := by
              refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
              have h0 : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1) : ℝ)) atTop (𝓝 0) :=
                tendsto_one_div_add_atTop_nhds_zero_nat
              have h1 : Tendsto (fun n : ℕ => 2 * Real.sqrt (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
                simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp h0).const_mul 2
              simpa using tendsto_const_nhds.sub h1
            exact le_of_tendsto htend (Eventually.of_forall fun n => le_iSup
              (fun k : ℕ => ENNReal.ofReal (2 * Real.sqrt 2 - 2 * Real.sqrt (1 / ((k : ℝ) + 1)))) n)
        rw [hsqrt_int, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

private lemma lintegral_ball_norm_inv (x : ℂ) (hx : ‖x‖ < 1) :
    (∫⁻ z in Metric.ball (0 : ℂ) 1, ENNReal.ofReal ‖z - x‖⁻¹ ∂volume) ≤
      ENNReal.ofReal (4 * Real.pi) := by
  have hsub : Metric.ball (0 : ℂ) 1 ⊆ Metric.ball x 2 := fun z hz => by
    rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
    rw [sub_zero] at hz
    calc ‖z - x‖ ≤ ‖z‖ + ‖x‖ := norm_sub_le _ _
      _ < 1 + 1 := add_lt_add hz hx
      _ = 2 := by norm_num
  have hshift : (∫⁻ z in Metric.ball x 2, ENNReal.ofReal ‖z - x‖⁻¹ ∂volume) =
      ∫⁻ w in Metric.ball (0 : ℂ) 2, ENNReal.ofReal ‖w‖⁻¹ ∂volume := by
    have hpre : Metric.ball x 2 = (fun z : ℂ => z - x) ⁻¹' Metric.ball (0 : ℂ) 2 := by
      ext z; simp [Metric.mem_ball, dist_eq_norm]
    rw [hpre]
    exact (measurePreserving_sub_right volume x).setLIntegral_comp_preimage_emb
      (measurableEmbedding_subRight x) (fun w => ENNReal.ofReal ‖w‖⁻¹)
      (Metric.ball (0 : ℂ) 2)
  calc (∫⁻ z in Metric.ball (0 : ℂ) 1, ENNReal.ofReal ‖z - x‖⁻¹ ∂volume)
      ≤ ∫⁻ z in Metric.ball x 2, ENNReal.ofReal ‖z - x‖⁻¹ ∂volume := lintegral_mono_set hsub
    _ = ∫⁻ w in Metric.ball (0 : ℂ) 2, ENNReal.ofReal ‖w‖⁻¹ ∂volume := hshift
    _ = ENNReal.ofReal (4 * Real.pi) := by
        rw [← lintegral_indicator Metric.isOpen_ball.measurableSet, ← Complex.lintegral_comp_polarCoord_symm]
        have hrew : (∫⁻ p in polarCoord.target,
              ENNReal.ofReal p.1 • (Metric.ball (0 : ℂ) 2).indicator
                (fun w => ENNReal.ofReal ‖w‖⁻¹) (Complex.polarCoord.symm p)) =
            ∫⁻ _p in Set.Ioo (0 : ℝ) 2 ×ˢ Set.Ioo (-Real.pi) Real.pi, (1 : ℝ≥0∞) ∂volume := by
          have hptgt : polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := rfl
          rw [hptgt, ← lintegral_indicator (measurableSet_Ioi.prod measurableSet_Ioo),
            ← lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
          congr 1; ext ⟨ρ, θ⟩
          by_cases hmem : (ρ, θ) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi
          · have hρ0 : 0 < ρ := hmem.1
            have hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi := hmem.2
            have hnorm : ‖Complex.polarCoord.symm (ρ, θ)‖ = ρ := by
              rw [Complex.norm_polarCoord_symm, abs_of_pos hρ0]
            by_cases hρ2 : ρ < 2
            · have h1' : (ρ, θ) ∈ Set.Ioo (0 : ℝ) 2 ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨⟨hρ0, hρ2⟩, hθ⟩
              have h2' : Complex.polarCoord.symm (ρ, θ) ∈ Metric.ball (0 : ℂ) 2 := by
                rw [Metric.mem_ball, dist_zero_right, hnorm]; exact hρ2
              simp only [Set.indicator_of_mem hmem, Set.indicator_of_mem h1', Set.indicator_of_mem h2',
                hnorm, smul_eq_mul, ← ENNReal.ofReal_mul hρ0.le, mul_inv_cancel₀ hρ0.ne', ENNReal.ofReal_one]
            · have h1' : (ρ, θ) ∉ Set.Ioo (0 : ℝ) 2 ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h => hρ2 h.1.2
              have h2' : Complex.polarCoord.symm (ρ, θ) ∉ Metric.ball (0 : ℂ) 2 := by
                rw [Metric.mem_ball, dist_zero_right, hnorm]; exact hρ2
              rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem h1', Set.indicator_of_notMem h2', smul_zero]
          · have h1' : (ρ, θ) ∉ Set.Ioo (0 : ℝ) 2 ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h => hmem ⟨h.1.1, h.2⟩
            rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem h1']
        rw [hrew, lintegral_const, Measure.restrict_apply_univ, Measure.volume_eq_prod,
          Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo, one_mul,
          ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring

private noncomputable def cauchyCantor (z : ℂ) : ℂ :=
  ∫ ω : Omega, (z - (cantorMap ω : ℂ))⁻¹ ∂cantorMeasure

private lemma differentiableOn_cauchyCantor : DifferentiableOn ℂ cauchyCantor D1 := by
  have : IsProbabilityMeasure cantorMeasure := isProbabilityMeasure_cantorMeasure
  intro z₀ hz₀
  have hopen : IsOpen (cantorComplexᶜ) := isClosed_cantorComplex.isOpen_compl
  rcases Metric.isOpen_iff.mp hopen z₀ hz₀.2 with ⟨R, hR, hball⟩
  let r : ℝ := R / 2
  have hr : 0 < r := by positivity
  have hrew : cauchyCantor = fun z => ∫ ω : Omega, (-1 : ℂ) / ((cantorMap ω : ℂ) - z) ∂cantorMeasure := by
    ext z
    unfold cauchyCantor
    congr 1; ext ω
    rw [div_eq_mul_inv, neg_one_mul, ← inv_neg, neg_sub]
  rw [hrew]
  refine (hasDerivAt_cauchy_integral cantorMeasure hr zero_le_one
    aestronglyMeasurable_const
    (Complex.continuous_ofReal.comp continuous_cantorMap).aestronglyMeasurable
    (Eventually.of_forall fun _ => by simp)
    (Eventually.of_forall fun ω => ?_)).differentiableAt.differentiableWithinAt
  have hnot : (cantorMap ω : ℂ) ∉ Metric.ball z₀ R := fun hmem =>
    hball hmem ⟨cantorMap ω, ⟨ω, rfl⟩, rfl⟩
  rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnot
  dsimp [r]
  linarith

private lemma lintegral_swap_g3 :
    (∫⁻ z in D1, ∫⁻ ω₁ : Omega, ∫⁻ ω₂ : Omega,
        ENNReal.ofReal (‖z - (cantorMap ω₁ : ℂ)‖ * ‖z - (cantorMap ω₂ : ℂ)‖)⁻¹ ∂cantorMeasure ∂cantorMeasure ∂volume) =
      ∫⁻ ω₁ : Omega, ∫⁻ ω₂ : Omega, ∫⁻ z in D1,
        ENNReal.ofReal (‖z - (cantorMap ω₁ : ℂ)‖ * ‖z - (cantorMap ω₂ : ℂ)‖)⁻¹ ∂volume ∂cantorMeasure ∂cantorMeasure := by
  have : IsProbabilityMeasure cantorMeasure := isProbabilityMeasure_cantorMeasure
  have hmc : Measurable (fun ω : Omega => (cantorMap ω : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp continuous_cantorMap.measurable
  have hm3 : Measurable (fun p : (ℂ × Omega) × Omega =>
      ENNReal.ofReal (‖p.1.1 - (cantorMap p.1.2 : ℂ)‖ * ‖p.1.1 - (cantorMap p.2 : ℂ)‖)⁻¹) :=
    ENNReal.measurable_ofReal.comp
      (((measurable_fst.fst.sub (hmc.comp measurable_fst.snd)).norm.mul
        (measurable_fst.fst.sub (hmc.comp measurable_snd)).norm).inv)
  have h1 : (∫⁻ z in D1, ∫⁻ ω₁ : Omega, ∫⁻ ω₂ : Omega,
        ENNReal.ofReal (‖z - (cantorMap ω₁ : ℂ)‖ * ‖z - (cantorMap ω₂ : ℂ)‖)⁻¹ ∂cantorMeasure ∂cantorMeasure ∂volume) =
      ∫⁻ ω₁ : Omega, ∫⁻ z in D1, ∫⁻ ω₂ : Omega,
        ENNReal.ofReal (‖z - (cantorMap ω₁ : ℂ)‖ * ‖z - (cantorMap ω₂ : ℂ)‖)⁻¹ ∂cantorMeasure ∂volume ∂cantorMeasure :=
    lintegral_lintegral_swap (μ := volume.restrict D1) (ν := cantorMeasure)
      (hm3.lintegral_prod_right').aemeasurable
  rw [h1]
  refine lintegral_congr fun ω₁ => ?_
  have hm2 : Measurable (fun p : ℂ × Omega =>
      ENNReal.ofReal (‖p.1 - (cantorMap ω₁ : ℂ)‖ * ‖p.1 - (cantorMap p.2 : ℂ)‖)⁻¹) :=
    ENNReal.measurable_ofReal.comp
      (((measurable_fst.sub measurable_const).norm.mul
        (measurable_fst.sub (hmc.comp measurable_snd)).norm).inv)
  exact lintegral_lintegral_swap (μ := volume.restrict D1) (ν := cantorMeasure) hm2.aemeasurable

private lemma integrable_sq_cauchyCantor :
    Integrable (fun z : ℂ => ‖cauchyCantor z‖ ^ 2) (volume.restrict D1) := by
  have : IsProbabilityMeasure cantorMeasure := isProbabilityMeasure_cantorMeasure
  have hmc : Measurable (fun ω : Omega => (cantorMap ω : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp continuous_cantorMap.measurable
  have hmeas : AEStronglyMeasurable (fun z : ℂ => ‖cauchyCantor z‖ ^ 2) (volume.restrict D1) :=
    ((differentiableOn_cauchyCantor.continuousOn.norm.pow 2).aestronglyMeasurable isOpen_D1.measurableSet)
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)]
  have hpt : ∀ z ∈ D1, ENNReal.ofReal (‖cauchyCantor z‖ ^ 2) ≤
      ∫⁻ ω₁ : Omega, ∫⁻ ω₂ : Omega,
        ENNReal.ofReal (‖z - (cantorMap ω₁ : ℂ)‖ * ‖z - (cantorMap ω₂ : ℂ)‖)⁻¹ ∂cantorMeasure ∂cantorMeasure := by
    intro z hz
    have hnorm_le : ‖cauchyCantor z‖ ≤ ∫ ω : Omega, ‖(z - (cantorMap ω : ℂ))⁻¹‖ ∂cantorMeasure :=
      norm_integral_le_integral_norm _
    have hcont : Continuous (fun ω : Omega => ‖(z - (cantorMap ω : ℂ))⁻¹‖) := by
      refine Continuous.norm (Continuous.inv₀ (continuous_const.sub (Complex.continuous_ofReal.comp continuous_cantorMap)) fun ω heq => ?_)
      exact hz.2 ⟨cantorMap ω, ⟨ω, rfl⟩, (sub_eq_zero.mp heq).symm⟩
    have hint : Integrable (fun ω : Omega => ‖(z - (cantorMap ω : ℂ))⁻¹‖) cantorMeasure :=
      hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hofReal : ENNReal.ofReal (∫ ω : Omega, ‖(z - (cantorMap ω : ℂ))⁻¹‖ ∂cantorMeasure) =
        ∫⁻ ω : Omega, ENNReal.ofReal ‖z - (cantorMap ω : ℂ)‖⁻¹ ∂cantorMeasure := by
      simp_rw [← norm_inv]
      exact ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => norm_nonneg _)
    have hsq_le : ENNReal.ofReal (‖cauchyCantor z‖ ^ 2) ≤
        (∫⁻ ω : Omega, ENNReal.ofReal ‖z - (cantorMap ω : ℂ)‖⁻¹ ∂cantorMeasure) ^ 2 := by
      rw [ENNReal.ofReal_pow (norm_nonneg _), ← hofReal]
      exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal hnorm_le) 2
    refine hsq_le.trans_eq ?_
    rw [sq]
    have hmeas1 : Measurable (fun ω : Omega => ENNReal.ofReal ‖z - (cantorMap ω : ℂ)‖⁻¹) :=
      ENNReal.measurable_ofReal.comp ((measurable_const.sub hmc).norm.inv)
    calc (∫⁻ ω₁ : Omega, ENNReal.ofReal ‖z - (cantorMap ω₁ : ℂ)‖⁻¹ ∂cantorMeasure) *
          (∫⁻ ω₂ : Omega, ENNReal.ofReal ‖z - (cantorMap ω₂ : ℂ)‖⁻¹ ∂cantorMeasure)
        = ∫⁻ ω₁ : Omega, (ENNReal.ofReal ‖z - (cantorMap ω₁ : ℂ)‖⁻¹ *
            ∫⁻ ω₂ : Omega, ENNReal.ofReal ‖z - (cantorMap ω₂ : ℂ)‖⁻¹ ∂cantorMeasure) ∂cantorMeasure :=
          (lintegral_mul_const _ hmeas1).symm
      _ = ∫⁻ ω₁ : Omega, ∫⁻ ω₂ : Omega,
            ENNReal.ofReal (‖z - (cantorMap ω₁ : ℂ)‖ * ‖z - (cantorMap ω₂ : ℂ)‖)⁻¹ ∂cantorMeasure ∂cantorMeasure := by
          refine lintegral_congr fun ω₁ => ?_
          rw [← lintegral_const_mul _ hmeas1]
          refine lintegral_congr fun ω₂ => ?_
          rw [← ENNReal.ofReal_mul (by positivity), mul_inv]
  let g3 : ℂ → Omega → Omega → ℝ≥0∞ := fun z ω₁ ω₂ =>
    ENNReal.ofReal (‖z - (cantorMap ω₁ : ℂ)‖ * ‖z - (cantorMap ω₂ : ℂ)‖)⁻¹
  have hswap : (∫⁻ z in D1, ∫⁻ ω₁ : Omega, ∫⁻ ω₂ : Omega, g3 z ω₁ ω₂ ∂cantorMeasure ∂cantorMeasure ∂volume) =
      ∫⁻ ω₁ : Omega, ∫⁻ ω₂ : Omega, ∫⁻ z in D1, g3 z ω₁ ω₂ ∂volume ∂cantorMeasure ∂cantorMeasure :=
    lintegral_swap_g3
  have hinner_bd : ∀ ω₁ ω₂ : Omega, ω₁ ≠ ω₂ →
      (∫⁻ z in D1, g3 z ω₁ ω₂ ∂volume) ≤
      ENNReal.ofReal (16 * Real.pi) * ENNReal.ofReal (Real.sqrt |cantorMap ω₁ - cantorMap ω₂|)⁻¹ := by
    intro ω₁ ω₂ hne
    have hcx_ne : (cantorMap ω₁ : ℂ) ≠ (cantorMap ω₂ : ℂ) := by
      intro heq
      have hreal : cantorMap ω₁ = cantorMap ω₂ := Complex.ofReal_injective heq
      have hex : ∃ k : ℕ, ω₁ k ≠ ω₂ k := by
        by_contra h
        push Not at h
        exact hne (funext h)
      classical
      let m := Nat.find hex
      have hsep := cantorMap_sep (fun k hk => by by_contra h; exact Nat.find_min hex hk h) (Nat.find_spec hex)
      rw [hreal, sub_self, abs_zero] at hsep
      have : (0 : ℝ) < (1 / 2 : ℝ) * (3 : ℝ)⁻¹ ^ (m + 1) := by positivity
      linarith
    have hnorm_diff : ‖(cantorMap ω₁ : ℂ) - (cantorMap ω₂ : ℂ)‖ = |cantorMap ω₁ - cantorMap ω₂| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hpt_z : ∀ z ∈ D1, g3 z ω₁ ω₂ ≤
        ENNReal.ofReal (Real.sqrt 2 / Real.sqrt |cantorMap ω₁ - cantorMap ω₂|) *
          (ENNReal.ofReal (‖z - (cantorMap ω₁ : ℂ)‖ * Real.sqrt ‖z - (cantorMap ω₁ : ℂ)‖)⁻¹ +
           ENNReal.ofReal (‖z - (cantorMap ω₂ : ℂ)‖ * Real.sqrt ‖z - (cantorMap ω₂ : ℂ)‖)⁻¹) := by
      intro z hz
      have hzx : z ≠ (cantorMap ω₁ : ℂ) := fun h => hz.2 ⟨cantorMap ω₁, ⟨ω₁, rfl⟩, h.symm⟩
      have hzy : z ≠ (cantorMap ω₂ : ℂ) := fun h => hz.2 ⟨cantorMap ω₂, ⟨ω₂, rfl⟩, h.symm⟩
      dsimp [g3]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← hnorm_diff]
      exact inv_mul_inv_le_sqrt_bound hzx hzy hcx_ne
    have hnorm1 : ‖(cantorMap ω₁ : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [(cantorMap_mem_Icc ω₁).1])]
      linarith [(cantorMap_mem_Icc ω₁).2]
    have hnorm2 : ‖(cantorMap ω₂ : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [(cantorMap_mem_Icc ω₂).1])]
      linarith [(cantorMap_mem_Icc ω₂).2]
    calc ∫⁻ z in D1, g3 z ω₁ ω₂ ∂volume
        ≤ ∫⁻ z in D1, ENNReal.ofReal (Real.sqrt 2 / Real.sqrt |cantorMap ω₁ - cantorMap ω₂|) *
            (ENNReal.ofReal (‖z - (cantorMap ω₁ : ℂ)‖ * Real.sqrt ‖z - (cantorMap ω₁ : ℂ)‖)⁻¹ +
             ENNReal.ofReal (‖z - (cantorMap ω₂ : ℂ)‖ * Real.sqrt ‖z - (cantorMap ω₂ : ℂ)‖)⁻¹) ∂volume :=
          setLIntegral_mono_ae' isOpen_D1.measurableSet (Eventually.of_forall hpt_z)
      _ = ENNReal.ofReal (Real.sqrt 2 / Real.sqrt |cantorMap ω₁ - cantorMap ω₂|) *
          ((∫⁻ z in D1, ENNReal.ofReal (‖z - (cantorMap ω₁ : ℂ)‖ * Real.sqrt ‖z - (cantorMap ω₁ : ℂ)‖)⁻¹ ∂volume) +
           (∫⁻ z in D1, ENNReal.ofReal (‖z - (cantorMap ω₂ : ℂ)‖ * Real.sqrt ‖z - (cantorMap ω₂ : ℂ)‖)⁻¹ ∂volume)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (by fun_prop)]
      _ ≤ ENNReal.ofReal (Real.sqrt 2 / Real.sqrt |cantorMap ω₁ - cantorMap ω₂|) *
          (ENNReal.ofReal (4 * Real.pi * Real.sqrt 2) + ENNReal.ofReal (4 * Real.pi * Real.sqrt 2)) := by
          gcongr
          · exact (lintegral_mono_set Set.sdiff_subset).trans (lintegral_ball_norm_mul_sqrt_inv _ hnorm1)
          · exact (lintegral_mono_set Set.sdiff_subset).trans (lintegral_ball_norm_mul_sqrt_inv _ hnorm2)
      _ = ENNReal.ofReal (16 * Real.pi) * ENNReal.ofReal (Real.sqrt |cantorMap ω₁ - cantorMap ω₂|)⁻¹ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
          rw [div_eq_mul_inv]
          calc Real.sqrt 2 * (Real.sqrt |cantorMap ω₁ - cantorMap ω₂|)⁻¹ * (4 * Real.pi * Real.sqrt 2 + 4 * Real.pi * Real.sqrt 2)
              = 8 * Real.pi * (Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt |cantorMap ω₁ - cantorMap ω₂|)⁻¹ := by ring
            _ = 16 * Real.pi * (Real.sqrt |cantorMap ω₁ - cantorMap ω₂|)⁻¹ := by rw [hsq2]; ring
  let E0 : ℝ := Real.sqrt 2 * (Real.sqrt 3 / 2 / (1 - Real.sqrt 3 / 2))
  have htot : (∫⁻ z in D1, ENNReal.ofReal (‖cauchyCantor z‖ ^ 2) ∂volume) ≤
      ENNReal.ofReal (16 * Real.pi) * ENNReal.ofReal E0 := by
    calc (∫⁻ z in D1, ENNReal.ofReal (‖cauchyCantor z‖ ^ 2) ∂volume)
        ≤ ∫⁻ z in D1, ∫⁻ ω₁ : Omega, ∫⁻ ω₂ : Omega, g3 z ω₁ ω₂ ∂cantorMeasure ∂cantorMeasure ∂volume :=
          setLIntegral_mono_ae' isOpen_D1.measurableSet (Eventually.of_forall hpt)
      _ = ∫⁻ ω₁ : Omega, ∫⁻ ω₂ : Omega, ∫⁻ z in D1, g3 z ω₁ ω₂ ∂volume ∂cantorMeasure ∂cantorMeasure := hswap
      _ ≤ ∫⁻ ω₁ : Omega, (ENNReal.ofReal (16 * Real.pi) * ENNReal.ofReal E0) ∂cantorMeasure := by
          refine lintegral_mono fun ω₁ => ?_
          have hae : ∀ᵐ ω₂ ∂cantorMeasure, ω₁ ≠ ω₂ := by
            have h0 : cantorMeasure {ω₁} = 0 := cantorMeasure_singleton ω₁
            rw [ae_iff]
            have : {ω₂ : Omega | ¬ ω₁ ≠ ω₂} = {ω₁} := by ext ω₂; simp [eq_comm]
            rw [this]
            exact h0
          calc ∫⁻ ω₂ : Omega, ∫⁻ z in D1, g3 z ω₁ ω₂ ∂volume ∂cantorMeasure
              ≤ ∫⁻ ω₂ : Omega, ENNReal.ofReal (16 * Real.pi) *
                  ENNReal.ofReal (Real.sqrt |cantorMap ω₁ - cantorMap ω₂|)⁻¹ ∂cantorMeasure :=
                lintegral_mono_ae (hae.mono fun ω₂ hne => hinner_bd ω₁ ω₂ hne)
            _ = ENNReal.ofReal (16 * Real.pi) *
                ∫⁻ ω₂ : Omega, ENNReal.ofReal (Real.sqrt |cantorMap ω₁ - cantorMap ω₂|)⁻¹ ∂cantorMeasure :=
                lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
            _ ≤ ENNReal.ofReal (16 * Real.pi) * ENNReal.ofReal E0 := by
                gcongr
                exact cantorMeasure_energy_bound ω₁
      _ = ENNReal.ofReal (16 * Real.pi) * ENNReal.ofReal E0 := by
          rw [lintegral_const, measure_univ, mul_one]
  exact lt_of_le_of_lt htot (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

private lemma integral_ball_inv_sub (w : ℝ) (hw0 : 0 < w) (hw1 : w < 1) :
    (∫ z in Metric.ball (0 : ℂ) 1, (z - (w : ℂ))⁻¹) = -((Real.pi * w : ℝ) : ℂ) := by
  have hcont_polar : Continuous (fun p : ℝ × ℝ => Complex.polarCoord.symm p) := by
    have heq : (fun p : ℝ × ℝ => Complex.polarCoord.symm p) =
        fun p => (p.1 : ℂ) * ((Real.cos p.2 : ℂ) + (Real.sin p.2 : ℂ) * Complex.I) := by
      ext p; exact Complex.polarCoord_symm_apply p
    rw [heq]; fun_prop
  have hint_z : IntegrableOn (fun z : ℂ => (z - (w : ℂ))⁻¹) (Metric.ball (0 : ℂ) 1) volume := by
    refine ⟨(aemeasurable_id.sub aemeasurable_const).inv.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    simp_rw [← ofReal_norm, norm_inv]
    have hnormw : ‖(w : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hw0.le]; exact hw1
    exact lt_of_le_of_lt (lintegral_ball_norm_inv (w : ℂ) hnormw) ENNReal.ofReal_lt_top
  have hint_polar : IntegrableOn (fun p : ℝ × ℝ => p.1 • (Complex.polarCoord.symm p - (w : ℂ))⁻¹)
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi) volume := by
    refine ⟨(measurable_fst.smul ((hcont_polar.measurable.sub measurable_const).inv)).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    simp_rw [← ofReal_norm]
    have hnormw : ‖(w : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hw0.le]; exact hw1
    have heq : (∫⁻ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal ‖p.1 • (Complex.polarCoord.symm p - (w : ℂ))⁻¹‖ ∂volume) =
        ∫⁻ z in Metric.ball (0 : ℂ) 1, ENNReal.ofReal ‖z - (w : ℂ)‖⁻¹ ∂volume := by
      have hptgt : polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := rfl
      rw [← lintegral_indicator Metric.isOpen_ball.measurableSet, ← Complex.lintegral_comp_polarCoord_symm,
        hptgt, ← lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
        ← lintegral_indicator (measurableSet_Ioi.prod measurableSet_Ioo)]
      congr 1; ext ⟨ρ, θ⟩
      by_cases hmem : (ρ, θ) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi
      · have hρ0 : 0 < ρ := hmem.1
        have hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi := hmem.2
        have hnorm : ‖Complex.polarCoord.symm (ρ, θ)‖ = ρ := by
          rw [Complex.norm_polarCoord_symm, abs_of_pos hρ0]
        by_cases hρ1 : ρ < 1
        · have h1' : (ρ, θ) ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨⟨hρ0, hρ1⟩, hθ⟩
          have h2' : Complex.polarCoord.symm (ρ, θ) ∈ Metric.ball (0 : ℂ) 1 := by
            rw [Metric.mem_ball, dist_zero_right, hnorm]; exact hρ1
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem h1', Set.indicator_of_mem h2',
            norm_smul, Real.norm_of_nonneg hρ0.le, norm_inv, smul_eq_mul, ENNReal.ofReal_mul hρ0.le]
        · have h1' : (ρ, θ) ∉ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h => hρ1 h.1.2
          have h2' : Complex.polarCoord.symm (ρ, θ) ∉ Metric.ball (0 : ℂ) 1 := by
            rw [Metric.mem_ball, dist_zero_right, hnorm]; exact hρ1
          rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem h1', Set.indicator_of_notMem h2', smul_zero]
      · have h1' : (ρ, θ) ∉ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h => hmem ⟨h.1.1, h.2⟩
        rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem h1']
    rw [heq]
    exact lt_of_le_of_lt (lintegral_ball_norm_inv (w : ℂ) hnormw) ENNReal.ofReal_lt_top
  have h1 : (∫ z in Metric.ball (0 : ℂ) 1, (z - (w : ℂ))⁻¹) =
      ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi, p.1 • (Complex.polarCoord.symm p - (w : ℂ))⁻¹ := by
    have hptgt : polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := rfl
    rw [← integral_indicator Metric.isOpen_ball.measurableSet, ← Complex.integral_comp_polarCoord_symm,
      hptgt, ← integral_indicator (measurableSet_Ioi.prod measurableSet_Ioo),
      ← integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
    congr 1; ext ⟨ρ, θ⟩
    by_cases hmem : (ρ, θ) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi
    · have hρ0 : 0 < ρ := hmem.1
      have hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi := hmem.2
      have hnorm : ‖Complex.polarCoord.symm (ρ, θ)‖ = ρ := by
        rw [Complex.norm_polarCoord_symm, abs_of_pos hρ0]
      by_cases hρ1 : ρ < 1
      · have h1' : (ρ, θ) ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨⟨hρ0, hρ1⟩, hθ⟩
        have h2' : Complex.polarCoord.symm (ρ, θ) ∈ Metric.ball (0 : ℂ) 1 := by
          rw [Metric.mem_ball, dist_zero_right, hnorm]; exact hρ1
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem h1', Set.indicator_of_mem h2']
      · have h1' : (ρ, θ) ∉ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h => hρ1 h.1.2
        have h2' : Complex.polarCoord.symm (ρ, θ) ∉ Metric.ball (0 : ℂ) 1 := by
          rw [Metric.mem_ball, dist_zero_right, hnorm]; exact hρ1
        rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem h1', Set.indicator_of_notMem h2', smul_zero]
    · have h1' : (ρ, θ) ∉ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h => hmem ⟨h.1.1, h.2⟩
      rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem h1']
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hint_polar
  rw [h1, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hint_polar]
  have hinner_lt : ∀ ρ ∈ Set.Ioo (0 : ℝ) w,
      (∫ θ in Set.Ioo (-Real.pi) Real.pi, ρ • (Complex.polarCoord.symm (ρ, θ) - (w : ℂ))⁻¹) =
      ((ρ * (2 * Real.pi) : ℝ) : ℂ) * (-((w : ℂ)⁻¹)) := by
    intro ρ ⟨hρ0, hρw⟩
    rw [integral_smul]
    let g : ℂ → ℂ := fun z => (z - (w : ℂ))⁻¹
    have hne : ∀ z ∈ Metric.closedBall (0 : ℂ) ρ, z - (w : ℂ) ≠ 0 := fun z hz heq => by
      have hz' : ‖z‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have hzw : z = (w : ℂ) := sub_eq_zero.mp heq
      rw [hzw, Complex.norm_real, Real.norm_of_nonneg hw0.le] at hz'
      linarith
    have hdc : DiffContOnCl ℂ g (Metric.ball (0 : ℂ) |ρ|) := by
      rw [abs_of_pos hρ0]
      refine ⟨(differentiableOn_id.sub (differentiableOn_const _)).inv fun z hz => hne z (Metric.ball_subset_closedBall hz),
        (continuousOn_id.sub continuousOn_const).inv₀ fun z hz => ?_⟩
      rw [closure_ball _ hρ0.ne'] at hz
      exact hne z hz
    have havg : Real.circleAverage g 0 ρ = -((w : ℂ)⁻¹) := by
      simpa [g] using hdc.circleAverage
    have hper : Function.Periodic (fun θ : ℝ => g (circleMap 0 ρ θ)) (2 * Real.pi) :=
      (periodic_circleMap 0 ρ).comp g
    have hshift : (∫ θ in (-Real.pi)..Real.pi, g (circleMap 0 ρ θ)) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), g (circleMap 0 ρ θ) := by
      have := hper.intervalIntegral_add_eq (-Real.pi) 0
      simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using this
    have hioo : (∫ θ in Set.Ioo (-Real.pi) Real.pi, (Complex.polarCoord.symm (ρ, θ) - (w : ℂ))⁻¹) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), g (circleMap 0 ρ θ) := by
      simp_rw [polarCoord_symm_eq_circleMap]
      rw [← hshift, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
    rw [hioo]
    rw [Real.circleAverage_def] at havg
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hmul := congrArg (fun x : ℂ => ((2 * Real.pi : ℝ) : ℂ) * x) havg
    simp only [Complex.real_smul, Complex.ofReal_inv] at hmul
    rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr h2pi), one_mul] at hmul
    rw [hmul, Complex.real_smul]
    push_cast
    ring
  have hinner_gt : ∀ ρ ∈ Set.Ioo w 1,
      (∫ θ in Set.Ioo (-Real.pi) Real.pi, ρ • (Complex.polarCoord.symm (ρ, θ) - (w : ℂ))⁻¹) = 0 := by
    intro ρ ⟨hwρ, hρ1⟩
    have hρ0 : 0 < ρ := hw0.trans hwρ
    rw [integral_smul]
    let h : ℂ → ℂ := fun z => z / (((ρ ^ 2 : ℝ) : ℂ) - (w : ℂ) * z)
    have hne : ∀ z ∈ Metric.closedBall (0 : ℂ) ρ, ((ρ ^ 2 : ℝ) : ℂ) - (w : ℂ) * z ≠ 0 := fun z hz heq => by
      have hz' : ‖z‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have h1 : ((ρ ^ 2 : ℝ) : ℂ) = (w : ℂ) * z := sub_eq_zero.mp heq
      have h2 := congrArg norm h1
      rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ρ), norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hw0.le] at h2
      nlinarith
    have hdc : DiffContOnCl ℂ h (Metric.ball (0 : ℂ) |ρ|) := by
      rw [abs_of_pos hρ0]
      refine ⟨differentiableOn_id.div ((differentiableOn_const _).sub ((differentiableOn_const _).mul differentiableOn_id))
          fun z hz => hne z (Metric.ball_subset_closedBall hz),
        continuousOn_id.div (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) fun z hz => ?_⟩
      rw [closure_ball _ hρ0.ne'] at hz
      exact hne z hz
    have havg : Real.circleAverage h 0 ρ = 0 := by
      simpa [h] using hdc.circleAverage
    have hper : Function.Periodic (fun θ : ℝ => h (circleMap 0 ρ θ)) (2 * Real.pi) :=
      (periodic_circleMap 0 ρ).comp h
    have hshift : (∫ θ in (-Real.pi)..Real.pi, h (circleMap 0 ρ θ)) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), h (circleMap 0 ρ θ) := by
      have := hper.intervalIntegral_add_eq (-Real.pi) 0
      simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using this
    have hint_h_zero : (∫ θ in Set.Ioo (-Real.pi) Real.pi, h (circleMap 0 ρ θ)) = 0 := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), hshift]
      rw [Real.circleAverage_def] at havg
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hmul := congrArg (fun x : ℂ => ((2 * Real.pi : ℝ) : ℂ) * x) havg
      simp only [Complex.real_smul, Complex.ofReal_inv, mul_zero] at hmul
      rwa [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr h2pi), one_mul] at hmul
    have hconj_eq : ∀ θ : ℝ, (Complex.polarCoord.symm (ρ, θ) - (w : ℂ))⁻¹ =
        Complex.conjCLE (h (circleMap 0 ρ θ)) := by
      intro θ
      rw [polarCoord_symm_eq_circleMap]
      set z := circleMap 0 ρ θ
      have hz_norm : ‖z‖ = ρ := by simp [z, abs_of_pos hρ0]
      have hz_mul_conj : z * (starRingEnd ℂ) z = ((ρ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz_norm]
      have hz_ne : z ≠ 0 := fun h0 => by rw [h0, norm_zero] at hz_norm; linarith
      have hzw_ne : z - (w : ℂ) ≠ 0 := fun h0 => by
        have := congrArg norm (sub_eq_zero.mp h0)
        rw [hz_norm, Complex.norm_real, Real.norm_of_nonneg hw0.le] at this
        linarith
      have hden_ne : ((ρ ^ 2 : ℝ) : ℂ) - (w : ℂ) * (starRingEnd ℂ) z ≠ 0 := by
        have h1 : z * (((ρ ^ 2 : ℝ) : ℂ) - (w : ℂ) * (starRingEnd ℂ) z) = ((ρ ^ 2 : ℝ) : ℂ) * (z - (w : ℂ)) := by
          calc z * (((ρ ^ 2 : ℝ) : ℂ) - (w : ℂ) * (starRingEnd ℂ) z)
              = ((ρ ^ 2 : ℝ) : ℂ) * z - (w : ℂ) * (z * (starRingEnd ℂ) z) := by ring
            _ = ((ρ ^ 2 : ℝ) : ℂ) * (z - (w : ℂ)) := by rw [hz_mul_conj]; ring
        intro h0
        rw [h0, mul_zero] at h1
        have hρ2_ne : ((ρ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hρ0.ne')
        exact mul_ne_zero hρ2_ne hzw_ne h1.symm
      simp only [h, Complex.conjCLE_apply, map_div₀, map_sub, map_mul, Complex.conj_ofReal]
      rw [← one_div, div_eq_div_iff hzw_ne hden_ne]
      calc 1 * (((ρ ^ 2 : ℝ) : ℂ) - (w : ℂ) * (starRingEnd ℂ) z)
          = ((ρ ^ 2 : ℝ) : ℂ) - (w : ℂ) * (starRingEnd ℂ) z := one_mul _
        _ = z * (starRingEnd ℂ) z - (w : ℂ) * (starRingEnd ℂ) z := by rw [hz_mul_conj]
        _ = (starRingEnd ℂ) z * (z - (w : ℂ)) := by ring
    have hcont_h : Continuous (fun θ : ℝ => h (circleMap 0 ρ θ)) := by
      refine (continuous_circleMap 0 ρ).div (continuous_const.sub (continuous_const.mul (continuous_circleMap 0 ρ)))
        fun θ => hne (circleMap 0 ρ θ) (by simp [Metric.mem_closedBall, dist_zero_right, abs_of_pos hρ0])
    have hint_h : IntegrableOn (fun θ : ℝ => h (circleMap 0 ρ θ)) (Set.Ioo (-Real.pi) Real.pi) volume :=
      (hcont_h.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
    have hcomm := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hint_h
    simp_rw [hconj_eq]
    change ρ • (∫ a in Set.Ioo (-Real.pi) Real.pi, Complex.conjCLE.toContinuousLinearMap (h (circleMap 0 ρ a))) = 0
    rw [hcomm, hint_h_zero, map_zero, smul_zero]
  let S_split : Set ℝ := Set.Ioo (0 : ℝ) w ∪ Set.Ioo w 1
  have hsplit : (Set.Ioo (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] S_split := by
    have h1' : S_split = Set.Ioo (0 : ℝ) 1 \ {w} := by
      ext ρ; constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨⟨h1, h2.trans hw1⟩, h2.ne⟩
        · exact ⟨⟨hw0.trans h1, h2⟩, h1.ne'⟩
      · rintro ⟨⟨h1, h2⟩, hne⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨h1, hlt⟩
        · exact Or.inr ⟨hgt, h2⟩
    rw [h1']
    exact (sdiff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right (Real.volume_singleton))).symm
  have hint_outer : IntegrableOn
      (fun ρ : ℝ => ∫ θ in Set.Ioo (-Real.pi) Real.pi, ρ • (Complex.polarCoord.symm (ρ, θ) - (w : ℂ))⁻¹)
      (Set.Ioo (0 : ℝ) 1) volume := hint_polar.integral_prod_left
  rw [setIntegral_congr_set hsplit]
  dsimp only [S_split]
  rw [setIntegral_union (Set.disjoint_left.mpr fun ρ h1 h2 => by linarith [h1.2, h2.1])
    measurableSet_Ioo (hint_outer.mono_set (Set.Ioo_subset_Ioo_right hw1.le))
    (hint_outer.mono_set (Set.Ioo_subset_Ioo_left hw0.le))]
  rw [setIntegral_congr_fun measurableSet_Ioo hinner_lt, setIntegral_congr_fun measurableSet_Ioo hinner_gt,
    integral_zero, add_zero, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hw0.le]
  have hcalc : (∫ ρ in (0 : ℝ)..w, ((ρ * (2 * Real.pi) : ℝ) : ℂ) * (-((w : ℂ)⁻¹))) =
      ((∫ ρ in (0 : ℝ)..w, ρ * (2 * Real.pi) : ℝ) : ℂ) * (-((w : ℂ)⁻¹)) := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal]
  rw [hcalc, intervalIntegral.integral_mul_const, integral_id]
  have hwne : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw0.ne'
  push_cast
  field_simp [hwne]
  ring

private lemma not_reproducingSection_D :
    ¬ OMA.S_mo_65121.reproducingSection 1 D (0 : OMA.S_mo_65121.CSpace 1)
        (fun _ => 1 / Complex.ofReal (volume D).toReal) := by
  intro ⟨_, hrep⟩
  have : IsProbabilityMeasure cantorMeasure := isProbabilityMeasure_cantorMeasure
  let f : OMA.S_mo_65121.CSpace 1 → ℂ := fun z => cauchyCantor (z 0)
  have hf_bergman : OMA.S_mo_65121.bergmanSpace 1 D f := by
    refine ⟨?_, ?_⟩
    · intro z hz
      exact ((differentiableOn_cauchyCantor.differentiableAt (isOpen_D1.mem_nhds hz)).comp z
        (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).differentiableAt).differentiableWithinAt
    · have hpre : D = MeasurableEquiv.funUnique (Fin 1) ℂ ⁻¹' D1 := rfl
      rw [hpre]
      exact (volume_preserving_funUnique (Fin 1) ℂ).integrableOn_comp_preimage
        (MeasurableEquiv.funUnique (Fin 1) ℂ).measurableEmbedding |>.mpr integrable_sq_cauchyCantor
  have hEq := hrep f hf_bergman
  have hpre : D = MeasurableEquiv.funUnique (Fin 1) ℂ ⁻¹' D1 := rfl
  have hEq1 : (∫ z in D1, cauchyCantor z * star (1 / Complex.ofReal Real.pi)) = cauchyCantor 0 := by
    rw [toReal_volume_D, hpre] at hEq
    have hmp := (volume_preserving_funUnique (Fin 1) ℂ).setIntegral_preimage_emb
      (MeasurableEquiv.funUnique (Fin 1) ℂ).measurableEmbedding
      (fun z : ℂ => cauchyCantor z * star (1 / Complex.ofReal Real.pi)) D1
    simpa [f] using hmp.symm.trans hEq
  have hstar : star (1 / Complex.ofReal Real.pi) = ((Real.pi⁻¹ : ℝ) : ℂ) := by
    simp
  rw [hstar, integral_mul_const] at hEq1
  -- Compute ∫ z in D1, cauchyCantor z by Fubini
  have hmc : Measurable (fun ω : Omega => (cantorMap ω : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp continuous_cantorMap.measurable
  have hint_prod : Integrable (fun p : ℂ × Omega => (p.1 - (cantorMap p.2 : ℂ))⁻¹)
      ((volume.restrict (Metric.ball (0 : ℂ) 1)).prod cantorMeasure) := by
    refine ⟨((measurable_fst.sub (hmc.comp measurable_snd)).inv).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    simp_rw [← ofReal_norm]
    have hmeas_norm : Measurable (fun p : ℂ × Omega => ENNReal.ofReal ‖(p.1 - (cantorMap p.2 : ℂ))⁻¹‖) :=
      ENNReal.measurable_ofReal.comp ((measurable_fst.sub (hmc.comp measurable_snd)).inv.norm)
    rw [lintegral_prod_symm _ hmeas_norm.aemeasurable]
    have hbd : ∀ ω : Omega,
        (∫⁻ z in Metric.ball (0 : ℂ) 1, ENNReal.ofReal ‖(z - (cantorMap ω : ℂ))⁻¹‖ ∂volume) ≤
        ENNReal.ofReal (4 * Real.pi) := fun ω => by
      simp_rw [norm_inv]
      refine lintegral_ball_norm_inv (cantorMap ω : ℂ) ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [(cantorMap_mem_Icc ω).1])]
      linarith [(cantorMap_mem_Icc ω).2]
    calc (∫⁻ ω : Omega, ∫⁻ z in Metric.ball (0 : ℂ) 1, ENNReal.ofReal ‖(z - (cantorMap ω : ℂ))⁻¹‖ ∂volume ∂cantorMeasure)
        ≤ ∫⁻ _ω : Omega, ENNReal.ofReal (4 * Real.pi) ∂cantorMeasure := lintegral_mono hbd
      _ = ENNReal.ofReal (4 * Real.pi) := by rw [lintegral_const, measure_univ, mul_one]
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hD1_eq_ball : (∫ z in D1, cauchyCantor z) = ∫ z in Metric.ball (0 : ℂ) 1, cauchyCantor z := by
    refine setIntegral_congr_set ?_
    exact sdiff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right volume_cantorComplex)
  have hfubini : (∫ z in D1, cauchyCantor z) = -((Real.pi : ℝ) : ℂ) * ∫ ω : Omega, (cantorMap ω : ℂ) ∂cantorMeasure := by
    rw [hD1_eq_ball]
    unfold cauchyCantor
    rw [integral_integral_swap hint_prod]
    have hinner : ∀ ω : Omega, (∫ z in Metric.ball (0 : ℂ) 1, (z - (cantorMap ω : ℂ))⁻¹) =
        -((Real.pi : ℝ) : ℂ) * (cantorMap ω : ℂ) := fun ω => by
      have hIcc := cantorMap_mem_Icc ω
      rw [integral_ball_inv_sub (cantorMap ω) (by linarith [hIcc.1]) (by linarith [hIcc.2])]
      push_cast; ring
    simp_rw [hinner, integral_const_mul]
  rw [hfubini] at hEq1
  have hlhs_simp : (-((Real.pi : ℝ) : ℂ) * ∫ ω : Omega, (cantorMap ω : ℂ) ∂cantorMeasure) * ((Real.pi⁻¹ : ℝ) : ℂ) =
      -(∫ ω : Omega, (cantorMap ω : ℂ) ∂cantorMeasure) := by
    have hpi : ((Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    calc (-((Real.pi : ℝ) : ℂ) * ∫ ω : Omega, (cantorMap ω : ℂ) ∂cantorMeasure) * ((Real.pi⁻¹ : ℝ) : ℂ)
        = -((((Real.pi : ℝ) : ℂ) * ((Real.pi⁻¹ : ℝ) : ℂ)) * ∫ ω : Omega, (cantorMap ω : ℂ) ∂cantorMeasure) := by ring
      _ = -(∫ ω : Omega, (cantorMap ω : ℂ) ∂cantorMeasure) := by
          rw [← Complex.ofReal_mul, mul_inv_cancel₀ Real.pi_ne_zero, Complex.ofReal_one, one_mul]
  rw [hlhs_simp] at hEq1
  -- Compare real parts!
  have hre_eq := congrArg Complex.re hEq1
  have hint_c : Integrable cantorMap cantorMeasure :=
    continuous_cantorMap.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_cinv : Integrable (fun ω : Omega => (cantorMap ω)⁻¹) cantorMeasure := by
    refine (continuous_cantorMap.inv₀ fun ω => by linarith [(cantorMap_mem_Icc ω).1]).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hlhs_re : (-(∫ ω : Omega, (cantorMap ω : ℂ) ∂cantorMeasure)).re = -(∫ ω : Omega, cantorMap ω ∂cantorMeasure) := by
    rw [Complex.neg_re]
    have hcomm := Complex.ofRealCLM.integral_comp_comm hint_c
    simp only [Complex.ofRealCLM_apply] at hcomm
    have : (∫ ω : Omega, (cantorMap ω : ℂ) ∂cantorMeasure) = ((∫ ω : Omega, cantorMap ω ∂cantorMeasure : ℝ) : ℂ) := by
      simpa using hcomm
    rw [this, Complex.ofReal_re]
  have hrhs_re : (cauchyCantor 0).re = -(∫ ω : Omega, (cantorMap ω)⁻¹ ∂cantorMeasure) := by
    unfold cauchyCantor
    have hrew : (fun ω : Omega => ((0 : ℂ) - (cantorMap ω : ℂ))⁻¹) =
        fun ω => -((cantorMap ω)⁻¹ : ℂ) := by
      ext ω; simp [inv_neg]
    rw [hrew, integral_neg, Complex.neg_re]
    have hcomm := Complex.ofRealCLM.integral_comp_comm hint_cinv
    simp only [Complex.ofRealCLM_apply] at hcomm
    have : (∫ ω : Omega, ((cantorMap ω)⁻¹ : ℂ) ∂cantorMeasure) = ((∫ ω : Omega, (cantorMap ω)⁻¹ ∂cantorMeasure : ℝ) : ℂ) := by
      simpa using hcomm
    rw [this, Complex.ofReal_re]
  rw [hlhs_re, hrhs_re] at hre_eq
  have hle1 : (∫ ω : Omega, cantorMap ω ∂cantorMeasure) ≤ 3 / 4 := by
    calc ∫ ω : Omega, cantorMap ω ∂cantorMeasure
        ≤ ∫ _ω : Omega, (3 / 4 : ℝ) ∂cantorMeasure :=
          integral_mono hint_c (integrable_const _) fun ω => (cantorMap_mem_Icc ω).2
      _ = 3 / 4 := by simp
  have hge2 : (4 / 3 : ℝ) ≤ ∫ ω : Omega, (cantorMap ω)⁻¹ ∂cantorMeasure := by
    calc (4 / 3 : ℝ) = ∫ _ω : Omega, (4 / 3 : ℝ) ∂cantorMeasure := by simp
      _ ≤ ∫ ω : Omega, (cantorMap ω)⁻¹ ∂cantorMeasure := by
          refine integral_mono (integrable_const _) hint_cinv fun ω => ?_
          have hIcc := cantorMap_mem_Icc ω
          have hpos : (0 : ℝ) < cantorMap ω := by linarith [hIcc.1]
          rw [show (4 / 3 : ℝ) = (3 / 4 : ℝ)⁻¹ by norm_num]
          exact inv_anti₀ hpos hIcc.2
  linarith

end Mo65121Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_65121.main) := by
  intro hmain
  have hiff := hmain 1 Mo65121Disproof.D 0 Nat.zero_lt_one
    Mo65121Disproof.isOpen_D Mo65121Disproof.isConnected_D
    Mo65121Disproof.isBounded_D Mo65121Disproof.zero_mem_D
  exact Mo65121Disproof.not_reproducingSection_D (hiff.mp Mo65121Disproof.minimalAt_D)
