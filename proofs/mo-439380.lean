import OMAStatements.S_mo_439380
-- Credit: @dynamicwebpaige
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace Mo439380Proof

open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped BigOperators NNReal ENNReal Real

noncomputable abbrev stdGauss : Measure ℝ := gaussianReal 0 1

noncomputable abbrev lawInf : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ => stdGauss)

noncomputable def revPoly (n : ℕ) (ω : ℕ → ℝ) (w : ℂ) : ℂ :=
  1 + ∑ j ∈ Finset.range n, (ω j : ℂ) * w ^ (j + 1)

noncomputable def revSeries (ω : ℕ → ℝ) (w : ℂ) : ℂ :=
  1 + ∑' j : ℕ, (ω j : ℂ) * w ^ (j + 1)

def revRootFree (n : ℕ) (ω : ℕ → ℝ) : Prop :=
  ∀ w : ℂ, ‖w‖ < (1 : ℝ) / 2 → revPoly n ω w ≠ 0

def limitRootFree (ω : ℕ → ℝ) : Prop :=
  ∀ w : ℂ, ‖w‖ < (1 : ℝ) / 2 → revSeries ω w ≠ 0

def projRev (n : ℕ) (ω : ℕ → ℝ) : Fin n → ℝ :=
  fun k => ω (n - 1 - k.val)

/-! ### Part 1: Reversal equivalence, measurability, and coupling -/

private lemma revPoly_eq_mul_monicPoly (n : ℕ) (ω : ℕ → ℝ) {w : ℂ} (hw : w ≠ 0) :
    revPoly n ω w = w ^ n * OMA.S_mo_439380.monicPoly n (projRev n ω) w⁻¹ := by
  unfold revPoly OMA.S_mo_439380.monicPoly projRev
  rw [mul_add, ← mul_pow, mul_inv_cancel₀ hw, one_pow, Finset.mul_sum]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun j => (ω j : ℂ) * w ^ (j + 1)) n]
  refine Finset.sum_equiv (Fin.revPerm (n := n)) (by simp) (fun k _ => ?_)
  simp only [Fin.revPerm_apply, Fin.val_rev]
  have hk : k.val < n := k.isLt
  have hsub : n - 1 - (n - (k.val + 1)) = k.val := by omega
  rw [hsub]
  have hpow : w ^ n * (w⁻¹) ^ (n - (k.val + 1)) = w ^ (k.val + 1) := by
    rw [inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ hw), ← pow_add]
    congr 1
    omega
  calc
    (ω k.val : ℂ) * w ^ (k.val + 1)
        = (ω k.val : ℂ) * (w ^ n * (w⁻¹) ^ (n - (k.val + 1))) := by rw [hpow]
    _ = w ^ n * ((ω k.val : ℂ) * (w⁻¹) ^ (n - (k.val + 1))) := by ring

private lemma rootBound_projRev_iff (n : ℕ) (ω : ℕ → ℝ) :
    OMA.S_mo_439380.rootBound n (projRev n ω) ↔ revRootFree n ω := by
  constructor
  · intro h w hw hzero
    by_cases hw0 : w = 0
    · subst hw0
      simp [revPoly] at hzero
    · have hmon : OMA.S_mo_439380.monicPoly n (projRev n ω) w⁻¹ = 0 := by
        rw [revPoly_eq_mul_monicPoly n ω hw0] at hzero
        exact (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero n hw0)
      have hle : ‖w⁻¹‖ ≤ 2 := h w⁻¹ hmon
      rw [norm_inv] at hle
      have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have h1 : 1 ≤ 2 * ‖w‖ := by
        have := mul_le_mul_of_nonneg_right hle hwpos.le
        rwa [inv_mul_cancel₀ hwpos.ne'] at this
      linarith
  · intro h z hz
    by_contra hgt
    push Not at hgt
    have hz0 : z ≠ 0 := by
      intro h0
      subst h0
      simp only [norm_zero] at hgt
      linarith
    have hwinv : ‖z⁻¹‖ < (1 : ℝ) / 2 := by
      rw [norm_inv]
      have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      rw [inv_lt_comm₀ hzpos (by norm_num)]
      linarith
    have hzero : revPoly n ω z⁻¹ = 0 := by
      rw [revPoly_eq_mul_monicPoly n ω (inv_ne_zero hz0), inv_inv, hz, mul_zero]
    exact h z⁻¹ hwinv hzero

private lemma isClosed_exists_zero_compact {X : Type*} [TopologicalSpace X]
    {K : Set ℂ} (hK : IsCompact K) {S : Set X} (hS : IsClosed S)
    {F : X → ℂ → ℂ} (hF : ContinuousOn (fun p : X × ℂ => F p.1 p.2) (S ×ˢ K)) :
    IsClosed {x : X | x ∈ S ∧ ∃ w ∈ K, F x w = 0} := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let g : X × K → X × ℂ := fun p => (p.1, p.2.1)
  have hg_cont : Continuous g := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  let Z : Set (X × K) := {p | p.1 ∈ S ∧ F p.1 p.2.1 = 0}
  have hZ : IsClosed Z := by
    have hsub : Z = (S ×ˢ (Set.univ : Set K)) ∩ {p : X × K | F p.1 p.2.1 = 0} := by
      ext p; simp [Z]
    have hclosed_dom : IsClosed (S ×ˢ (Set.univ : Set K)) := hS.prod isClosed_univ
    have hcont_on : ContinuousOn (fun p : X × K => F p.1 p.2.1) (S ×ˢ (Set.univ : Set K)) := by
      refine hF.comp hg_cont.continuousOn (fun p hp => ⟨hp.1, p.2.2⟩)
    rw [hsub]
    exact hcont_on.preimage_isClosed_of_isClosed hclosed_dom isClosed_singleton
  have himg : Prod.fst '' Z = {x : X | x ∈ S ∧ ∃ w ∈ K, F x w = 0} := by
    ext x
    simp only [mem_image, Z, mem_ofPred_eq, Prod.exists, Subtype.exists]
    constructor
    · rintro ⟨x', w, hw, ⟨hxS, hzero⟩, rfl⟩
      exact ⟨hxS, w, hw, hzero⟩
    · rintro ⟨hxS, w, hw, hzero⟩
      exact ⟨x, w, hw, ⟨hxS, hzero⟩, rfl⟩
  rw [← himg]
  exact isClosedMap_fst_of_compactSpace Z hZ

private lemma measurableSet_rootBound (n : ℕ) :
    MeasurableSet {a : Fin n → ℝ | OMA.S_mo_439380.rootBound n a} := by
  have hcompl :
      {a : Fin n → ℝ | ¬ OMA.S_mo_439380.rootBound n a} =
        ⋃ k : ℕ, {a : Fin n → ℝ |
          a ∈ (Set.univ : Set (Fin n → ℝ)) ∧
          ∃ z ∈ closedBall (0 : ℂ) (k + 3 : ℝ) \ ball (0 : ℂ) (2 + 1 / (k + 1 : ℝ)),
            OMA.S_mo_439380.monicPoly n a z = 0} := by
    ext a
    simp only [mem_ofPred_eq, OMA.S_mo_439380.rootBound, not_forall, not_le, mem_iUnion,
      mem_univ, true_and, Set.mem_sdiff, mem_closedBall, dist_zero_right, mem_ball, not_lt]
    constructor
    · rintro ⟨z, hz0, hzgt⟩
      obtain ⟨k₁, hk₁⟩ := exists_nat_gt (1 / (‖z‖ - 2))
      obtain ⟨k₂, hk₂⟩ := exists_nat_gt ‖z‖
      let k := max k₁ k₂
      refine ⟨k, z, ⟨?_, ?_⟩, hz0⟩
      · have h2 : (k₂ : ℝ) ≤ k := Nat.cast_le.mpr (le_max_right _ _)
        linarith
      · have hpos : 0 < ‖z‖ - 2 := sub_pos.mpr hzgt
        have h1 : (k₁ : ℝ) ≤ k := Nat.cast_le.mpr (le_max_left _ _)
        have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hlt : 1 / (‖z‖ - 2) < (k : ℝ) + 1 := by linarith
        have hdiv : 1 / ((k : ℝ) + 1) < ‖z‖ - 2 := by
          rw [div_lt_iff₀ hkpos]
          rw [div_lt_iff₀ hpos] at hlt
          linarith
        linarith
    · rintro ⟨k, z, ⟨_, hzge⟩, hz0⟩
      have hkpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      exact ⟨z, hz0, by linarith⟩
  have hmeas_compl : MeasurableSet {a : Fin n → ℝ | ¬ OMA.S_mo_439380.rootBound n a} := by
    rw [hcompl]
    refine MeasurableSet.iUnion fun k => ?_
    have hK : IsCompact (closedBall (0 : ℂ) (k + 3 : ℝ) \ ball (0 : ℂ) (2 + 1 / (k + 1 : ℝ))) :=
      (isCompact_closedBall (0 : ℂ) (k + 3 : ℝ)).diff isOpen_ball
    have hcont : Continuous (fun p : (Fin n → ℝ) × ℂ => OMA.S_mo_439380.monicPoly n p.1 p.2) := by
      unfold OMA.S_mo_439380.monicPoly
      refine (continuous_snd.pow n).add (continuous_finsetSum _ fun j _ => ?_)
      exact (Complex.continuous_ofReal.comp ((continuous_apply j).comp continuous_fst)).mul
        (continuous_snd.pow j.val)
    exact (isClosed_exists_zero_compact hK isClosed_univ hcont.continuousOn).measurableSet
  simpa only [Set.compl_ofPred, not_not] using hmeas_compl.compl

private lemma measurePreserving_projRev (n : ℕ) :
    MeasurePreserving (projRev n) lawInf (OMA.S_mo_439380.coeffLaw n) := by
  let I : Finset ℕ := Finset.range n
  let eIdx : I ≃ Fin n :=
    { toFun := fun j => ⟨n - 1 - j.1, by
        have hj : j.1 < n := Finset.mem_range.mp j.2
        omega⟩
      invFun := fun k => ⟨n - 1 - k.val, Finset.mem_range.mpr (by omega)⟩
      left_inv := fun j => by
        ext
        have hj : j.1 < n := Finset.mem_range.mp j.2
        dsimp
        omega
      right_inv := fun k => by
        ext
        dsimp
        omega }
  have hcomp : projRev n =
      (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) eIdx) ∘ I.restrict := by
    ext ω k
    simp only [projRev, Function.comp_apply, MeasurableEquiv.coe_piCongrLeft,
      Equiv.piCongrLeft_apply_eq_cast, cast_eq, eIdx, Equiv.coe_fn_symm_mk]
    rfl
  rw [hcomp]
  have h1 : MeasurePreserving I.restrict lawInf (Measure.pi (fun _ : I => stdGauss)) :=
    ⟨Finset.measurable_restrict I, Measure.infinitePi_map_restrict (μ := fun _ : ℕ => stdGauss)⟩
  have h2 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) eIdx)
      (Measure.pi (fun _ : I => stdGauss)) (OMA.S_mo_439380.coeffLaw n) := by
    simpa [OMA.S_mo_439380.coeffLaw] using
      MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin n => stdGauss) eIdx
  exact h2.comp h1

private lemma measurableSet_revRootFree (n : ℕ) :
    MeasurableSet {ω : ℕ → ℝ | revRootFree n ω} := by
  have heq : {ω : ℕ → ℝ | revRootFree n ω} =
      projRev n ⁻¹' {a : Fin n → ℝ | OMA.S_mo_439380.rootBound n a} := by
    ext ω
    exact (rootBound_projRev_iff n ω).symm
  rw [heq]
  exact (measurableSet_rootBound n).preimage (measurePreserving_projRev n).measurable

private lemma probBound_eq_lawInf (n : ℕ) :
    OMA.S_mo_439380.probBound n = (lawInf {ω : ℕ → ℝ | revRootFree n ω}).toReal := by
  unfold OMA.S_mo_439380.probBound
  congr 1
  have hpre : {ω : ℕ → ℝ | revRootFree n ω} =
      projRev n ⁻¹' {a : Fin n → ℝ | OMA.S_mo_439380.rootBound n a} := by
    ext ω
    exact (rootBound_projRev_iff n ω).symm
  rw [hpre]
  exact ((measurePreserving_projRev n).measure_preimage
    (measurableSet_rootBound n).nullMeasurableSet).symm

/-! ### Part 2: First absolute moment of standard normal and lower bound -/

private lemma integrable_abs_stdGauss : Integrable (fun x : ℝ => |x|) stdGauss := by
  have h1 : Integrable id stdGauss := (memLp_id_gaussianReal (1 : ℝ≥0)).integrable le_rfl
  exact h1.norm

private lemma integrable_abs_mul_exp_neg_sq_div_two :
    Integrable (fun x : ℝ => |x| * Real.exp (-x ^ 2 / 2)) volume := by
  have hpdf : Integrable (fun x : ℝ => gaussianPDFReal 0 1 x * |x|) volume := by
    have h := integrable_abs_stdGauss
    rw [stdGauss, gaussianReal_of_var_ne_zero 0 one_ne_zero] at h
    rw [integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)] at h
    refine h.congr (ae_of_all _ fun x => ?_)
    simp only [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 x), mul_comm]
  have hconst := hpdf.const_mul (Real.sqrt (2 * Real.pi))
  refine hconst.congr (ae_of_all _ fun x => ?_)
  have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  field_simp [hpi]

private lemma integral_Ioi_mul_exp_neg_sq_div_two :
    ∫ x in Ioi (0 : ℝ), x * Real.exp (-x ^ 2 / 2) = 1 := by
  have hderiv : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ => -Real.exp (-t ^ 2 / 2)) (x * Real.exp (-x ^ 2 / 2)) x := by
    intro x _
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have h1 : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-x) x := by
      have h' := (hsq.neg).div_const 2
      have heq : -(2 * x) / 2 = -x := by ring
      rwa [heq] at h'
    have h2 : HasDerivAt (fun t : ℝ => -Real.exp (-t ^ 2 / 2))
        (-(Real.exp (-x ^ 2 / 2) * (-x))) x := h1.exp.neg
    have heq : -(Real.exp (-x ^ 2 / 2) * (-x)) = x * Real.exp (-x ^ 2 / 2) := by ring
    rwa [heq] at h2
  have htend : Tendsto (fun t : ℝ => -Real.exp (-t ^ 2 / 2)) atTop (𝓝 0) := by
    have hneg : Tendsto (fun t : ℝ => -t ^ 2 / 2) atTop atBot := by
      have hsq : Tendsto (fun t : ℝ => t ^ 2) atTop atTop :=
        tendsto_pow_atTop (by norm_num : 2 ≠ 0)
      have hdiv : Tendsto (fun t : ℝ => t ^ 2 / 2) atTop atTop :=
        hsq.atTop_div_const (by norm_num : (0 : ℝ) < 2)
      have h' : Tendsto (fun t : ℝ => -(t ^ 2 / 2)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp hdiv
      refine h'.congr fun t => ?_
      ring
    simpa using (Real.tendsto_exp_atBot.comp hneg).neg
  have hint : IntegrableOn (fun x : ℝ => x * Real.exp (-x ^ 2 / 2)) (Ioi 0) := by
    refine integrable_abs_mul_exp_neg_sq_div_two.integrableOn.congr_fun (fun x hx => ?_)
      measurableSet_Ioi
    simp [abs_of_pos (mem_Ioi.mp hx)]
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  simpa using hftc

private lemma integral_abs_stdGauss :
    ∫ x, |x| ∂stdGauss = Real.sqrt (2 / Real.pi) := by
  rw [stdGauss, integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  have hsplit :
      (∫ x : ℝ, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) * |x|) =
        (Real.sqrt (2 * Real.pi))⁻¹ * ∫ x : ℝ, |x| * Real.exp (-x ^ 2 / 2) := by
    rw [← integral_const_mul]
    congr 1; ext x; ring
  rw [hsplit]
  have hint : Integrable (fun x : ℝ => |x| * Real.exp (-x ^ 2 / 2)) volume :=
    integrable_abs_mul_exp_neg_sq_div_two
  have hunion : (∫ x : ℝ, |x| * Real.exp (-x ^ 2 / 2)) =
      (∫ x in Iic (0 : ℝ), |x| * Real.exp (-x ^ 2 / 2)) +
      (∫ x in Ioi (0 : ℝ), |x| * Real.exp (-x ^ 2 / 2)) := by
    have hdisj : Disjoint (Iic (0 : ℝ)) (Ioi (0 : ℝ)) := Iic_disjoint_Ioi le_rfl
    rw [← setIntegral_union hdisj measurableSet_Ioi hint.integrableOn hint.integrableOn,
      Iic_union_Ioi, setIntegral_univ]
  have hpos : (∫ x in Ioi (0 : ℝ), |x| * Real.exp (-x ^ 2 / 2)) = 1 := by
    have hcongr : (∫ x in Ioi (0 : ℝ), |x| * Real.exp (-x ^ 2 / 2)) =
        ∫ x in Ioi (0 : ℝ), x * Real.exp (-x ^ 2 / 2) :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx => by simp [abs_of_pos (mem_Ioi.mp hx)]
    rw [hcongr]
    exact integral_Ioi_mul_exp_neg_sq_div_two
  have hneg : (∫ x in Iic (0 : ℝ), |x| * Real.exp (-x ^ 2 / 2)) = 1 := by
    have h1 : (∫ x in Iic (0 : ℝ), |x| * Real.exp (-x ^ 2 / 2)) =
        ∫ x in Iio (0 : ℝ), |x| * Real.exp (-x ^ 2 / 2) :=
      integral_Iic_eq_integral_Iio
    rw [h1]
    have h2 : (∫ x in Iio (0 : ℝ), |x| * Real.exp (-x ^ 2 / 2)) =
        ∫ x in Ioi (0 : ℝ), |-x| * Real.exp (-(-x) ^ 2 / 2) := by
      have hneg_pre : Neg.neg ⁻¹' Iio (0 : ℝ) = Ioi (0 : ℝ) := by ext x; simp
      have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
      rw [← hneg_pre]
      exact (hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
        (fun x : ℝ => |x| * Real.exp (-x ^ 2 / 2)) (Iio 0)).symm
    simp only [abs_neg, neg_sq] at h2
    rw [h2, hpos]
  rw [hunion, hneg, hpos]
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [show (1 : ℝ) + 1 = 2 by norm_num]
  have hsq : ((Real.sqrt (2 * Real.pi))⁻¹ * 2) ^ 2 = 2 / Real.pi := by
    rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
    field_simp [hpi.ne']
  rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (Real.sqrt (2 * Real.pi))⁻¹ * 2), hsq]

private lemma sum_half_pow (n : ℕ) :
    ∑ j ∈ Finset.range n, ((1 : ℝ) / 2) ^ (j + 1) = 1 - 1 / (2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, one_div_pow, pow_succ]
    ring

private lemma probBound_lower (n : ℕ) :
    1 - Real.sqrt (2 / Real.pi) * (1 - 1 / (2 : ℝ) ^ n) ≤ OMA.S_mo_439380.probBound n := by
  rw [probBound_eq_lawInf]
  let S : (ℕ → ℝ) → ℝ := fun ω => ∑ j ∈ Finset.range n, |ω j| * ((1 : ℝ) / 2) ^ (j + 1)
  have hS_nonneg : ∀ ω, 0 ≤ S ω := fun ω =>
    Finset.sum_nonneg fun j _ => by positivity
  have hS_sub : {ω : ℕ → ℝ | S ω < 1} ⊆ {ω : ℕ → ℝ | revRootFree n ω} := by
    intro ω hlt w hw hzero
    have hsum : ‖∑ j ∈ Finset.range n, (ω j : ℂ) * w ^ (j + 1)‖ < 1 := by
      calc
        ‖∑ j ∈ Finset.range n, (ω j : ℂ) * w ^ (j + 1)‖
            ≤ ∑ j ∈ Finset.range n, ‖(ω j : ℂ) * w ^ (j + 1)‖ := norm_sum_le _ _
        _ = ∑ j ∈ Finset.range n, |ω j| * ‖w‖ ^ (j + 1) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
        _ ≤ ∑ j ∈ Finset.range n, |ω j| * ((1 : ℝ) / 2) ^ (j + 1) := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw.le _) (abs_nonneg _)
        _ < 1 := hlt
    have h1 : (1 : ℂ) = -(∑ j ∈ Finset.range n, (ω j : ℂ) * w ^ (j + 1)) :=
      eq_neg_of_add_eq_zero_left hzero
    have hnorm : (1 : ℝ) = ‖∑ j ∈ Finset.range n, (ω j : ℂ) * w ^ (j + 1)‖ := by
      simpa using congrArg norm h1
    linarith
  have hS_int : Integrable S lawInf := by
    refine integrable_finsetSum _ fun j _ => ?_
    have hm : MeasurePreserving (Function.eval j) lawInf stdGauss :=
      measurePreserving_eval_infinitePi (fun _ : ℕ => stdGauss) j
    exact (hm.integrable_comp_of_integrable integrable_abs_stdGauss).mul_const _
  have hS_exp : ∫ ω, S ω ∂lawInf = Real.sqrt (2 / Real.pi) * (1 - 1 / (2 : ℝ) ^ n) := by
    calc
      ∫ ω, S ω ∂lawInf
          = ∑ j ∈ Finset.range n, ∫ ω, |ω j| * ((1 : ℝ) / 2) ^ (j + 1) ∂lawInf := by
        refine integral_finsetSum _ fun j _ => ?_
        have hm := measurePreserving_eval_infinitePi (fun _ : ℕ => stdGauss) j
        exact (hm.integrable_comp_of_integrable integrable_abs_stdGauss).mul_const _
      _ = ∑ j ∈ Finset.range n, (∫ ω, |ω j| ∂lawInf) * ((1 : ℝ) / 2) ^ (j + 1) := by
        refine Finset.sum_congr rfl fun j _ => integral_mul_const _ _
      _ = ∑ j ∈ Finset.range n, Real.sqrt (2 / Real.pi) * ((1 : ℝ) / 2) ^ (j + 1) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hmap : lawInf.map (fun ω : ℕ → ℝ => ω j) = stdGauss :=
          Measure.infinitePi_map_eval (fun _ : ℕ => stdGauss) j
        have hint_abs : ∫ ω : ℕ → ℝ, |ω j| ∂lawInf = ∫ x : ℝ, |x| ∂stdGauss := by
          rw [← hmap, integral_map (measurable_pi_apply j).aemeasurable
            (by rw [hmap]; exact integrable_abs_stdGauss.aestronglyMeasurable)]
        rw [hint_abs, integral_abs_stdGauss]
      _ = Real.sqrt (2 / Real.pi) * ∑ j ∈ Finset.range n, ((1 : ℝ) / 2) ^ (j + 1) := by
        rw [← Finset.mul_sum]
      _ = Real.sqrt (2 / Real.pi) * (1 - 1 / (2 : ℝ) ^ n) := by rw [sum_half_pow]
  have hmarkov : (lawInf {ω : ℕ → ℝ | 1 ≤ S ω}).toReal ≤ ∫ ω, S ω ∂lawInf := by
    have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hS_nonneg) hS_int 1
    simpa [one_mul, Measure.real_def] using h
  have hmeas_lt : MeasurableSet {ω : ℕ → ℝ | S ω < 1} :=
    measurableSet_lt (Finset.measurable_sum _ fun j _ =>
      ((measurable_pi_apply j).abs).mul_const _) measurable_const
  have hcompl_eq : {ω : ℕ → ℝ | S ω < 1}ᶜ = {ω : ℕ → ℝ | 1 ≤ S ω} := by
    ext ω; simp
  have hprob_add : (lawInf {ω : ℕ → ℝ | S ω < 1}).toReal + (lawInf {ω : ℕ → ℝ | 1 ≤ S ω}).toReal = 1 := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ← hcompl_eq, measure_add_measure_compl hmeas_lt, measure_univ, ENNReal.toReal_one]
  have hmono : (lawInf {ω : ℕ → ℝ | S ω < 1}).toReal ≤ (lawInf {ω : ℕ → ℝ | revRootFree n ω}).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hS_sub)
  linarith

/-! ### Part 3: Gaussian linear combination and upper bound -/

private lemma lawInf_map_linearCombo (c : ℕ → ℝ) (n : ℕ) :
    lawInf.map (fun ω => ∑ j ∈ Finset.range n, c j * ω j) =
      gaussianReal 0 (∑ j ∈ Finset.range n, Real.toNNReal ((c j) ^ 2)) := by
  have hindep : iIndepFun (fun i (ω : ℕ → ℝ) => c i * ω i) lawInf :=
    iIndepFun_infinitePi (P := fun _ : ℕ => stdGauss)
      (X := fun i x => c i * x) (fun i => measurable_const.mul measurable_id)
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, gaussianReal_zero_var]
    rw [Measure.map_const, measure_univ, one_smul]
  | succ k ih =>
    have hsplit : (fun ω : ℕ → ℝ => ∑ j ∈ Finset.range (k + 1), c j * ω j) =
        (fun ω => (∑ j ∈ Finset.range k, c j * ω j) + c k * ω k) := by
      ext ω
      exact Finset.sum_range_succ _ k
    rw [hsplit, Finset.sum_range_succ]
    have hind : IndepFun (fun ω => ∑ j ∈ Finset.range k, c j * ω j)
        (fun ω => c k * ω k) lawInf := by
      have h := hindep.indepFun_finsetSum_of_notMem (s := Finset.range k) (i := k)
        (fun i => measurable_const.mul (measurable_pi_apply i)) Finset.notMem_range_self
      simpa [Finset.sum_fn] using h
    have hlaw_k : lawInf.map (fun ω => c k * ω k) =
        gaussianReal 0 (Real.toNNReal ((c k) ^ 2)) := by
      have hcomp : (fun ω : ℕ → ℝ => c k * ω k) = (fun x => c k * x) ∘ (Function.eval k) := rfl
      rw [hcomp, ← Measure.map_map (measurable_const_mul (c k)) (measurable_pi_apply k),
        Measure.infinitePi_map_eval, stdGauss, gaussianReal_map_const_mul]
      simp only [mul_zero, mul_one]
      congr 1
      ext
      simp [Real.coe_toNNReal _ (sq_nonneg _)]
    have hadd := gaussianReal_add_gaussianReal_of_indepFun hind ih hlaw_k
    simpa [Pi.add_def] using hadd

private lemma sum_quarter_pow (n : ℕ) :
    ∑ j ∈ Finset.range n, (((- ((1 : ℝ) / 2) ^ (j + 1)) ^ 2)) = (1 - 1 / (4 : ℝ) ^ n) / 3 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hterm : (-((1 : ℝ) / 2) ^ (k + 1)) ^ 2 = 1 / (4 : ℝ) ^ (k + 1) := by
      rw [neg_sq, one_div_pow, div_pow, one_pow, ← pow_mul, mul_comm (k + 1) 2, pow_mul]
      norm_num
    rw [hterm, pow_succ]
    ring

private lemma probBound_upper (n : ℕ) (hn : 0 < n) :
    OMA.S_mo_439380.probBound n ≤
      OMA.S_mo_439380.normalCDF (Real.sqrt (3 / (1 - 1 / (4 : ℝ) ^ n))) := by
  rw [probBound_eq_lawInf]
  let c : ℕ → ℝ := fun j => - ((1 : ℝ) / 2) ^ (j + 1)
  let Y : (ℕ → ℝ) → ℝ := fun ω => ∑ j ∈ Finset.range n, c j * ω j
  have hsub : {ω : ℕ → ℝ | revRootFree n ω} ⊆ {ω : ℕ → ℝ | Y ω ≤ 1} := by
    intro ω hfree
    by_contra hgt
    have hgt' : 1 < Y ω := by
      simpa [mem_ofPred_eq] using hgt
    let f : ℝ → ℝ := fun t => 1 + ∑ j ∈ Finset.range n, ω j * t ^ (j + 1)
    have hf_cont : Continuous f :=
      continuous_const.add (continuous_finsetSum _ fun j _ =>
        continuous_const.mul (continuous_pow (j + 1)))
    have hf0 : f 0 = 1 := by simp [f]
    have hfhalf : f ((1 : ℝ) / 2) < 0 := by
      have heq : f ((1 : ℝ) / 2) = 1 - Y ω := by
        simp only [f, Y, c, neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add]
        congr 1; refine Finset.sum_congr rfl fun j _ => by ring
      linarith
    have hmem : (0 : ℝ) ∈ Icc (f ((1 : ℝ) / 2)) (f 0) := ⟨hfhalf.le, by linarith⟩
    obtain ⟨t, htIcc, hft⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1 / 2)
      hf_cont.continuousOn hmem
    have ht_lt : t < (1 : ℝ) / 2 := by
      rcases lt_or_eq_of_le htIcc.2 with h | rfl
      · exact h
      · linarith
    have ht_norm : ‖(t : ℂ)‖ < (1 : ℝ) / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg htIcc.1]
      exact ht_lt
    have hzero : revPoly n ω (t : ℂ) = 0 := by
      have hcast : revPoly n ω (t : ℂ) = (f t : ℂ) := by
        simp [revPoly, f]
      rw [hcast, hft, Complex.ofReal_zero]
    exact hfree (t : ℂ) ht_norm hzero
  set v : ℝ := (1 - 1 / (4 : ℝ) ^ n) / 3 with hv_def
  have hv_pos : 0 < v := by
    have h4 : (1 : ℝ) < (4 : ℝ) ^ n := one_lt_pow₀ (by norm_num : (1 : ℝ) < 4) hn.ne'
    have hdiv : 1 / (4 : ℝ) ^ n < 1 := (div_lt_one (by positivity)).mpr h4
    linarith
  have hlawY : lawInf.map Y = gaussianReal 0 (Real.toNNReal v) := by
    have h := lawInf_map_linearCombo c n
    convert h using 2
    ext
    simp only [Real.coe_toNNReal v hv_pos.le, NNReal.coe_sum, Real.coe_toNNReal _ (sq_nonneg _)]
    exact (sum_quarter_pow n).symm
  set σ : ℝ := Real.sqrt v with hσ_def
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hv_pos
  have hlaw_norm : lawInf.map (fun ω => Y ω / σ) = stdGauss := by
    have hY_meas : Measurable Y :=
      Finset.measurable_sum _ fun j _ => measurable_const.mul (measurable_pi_apply j)
    have hcomp : (fun ω => Y ω / σ) = (fun x => x / σ) ∘ Y := rfl
    rw [hcomp, ← Measure.map_map (measurable_div_const σ) hY_meas, hlawY,
      gaussianReal_map_div_const, stdGauss]
    congr 1
    · exact zero_div σ
    · ext
      simp only [NNReal.coe_div, NNReal.coe_one, Real.coe_toNNReal v hv_pos.le,
        hσ_def, Real.sq_sqrt hv_pos.le]
      exact div_self hv_pos.ne'
  have hinv_eq : 1 / σ = Real.sqrt (3 / (1 - 1 / (4 : ℝ) ^ n)) := by
    rw [hσ_def, hv_def, one_div, ← Real.sqrt_inv, inv_div]
  have hpre : {ω : ℕ → ℝ | Y ω ≤ 1} = (fun ω => Y ω / σ) ⁻¹' Iic (1 / σ) := by
    ext ω
    simp only [mem_ofPred_eq, mem_preimage, mem_Iic, div_le_div_iff_of_pos_right hσ_pos]
  have hmeas_div : Measurable (fun ω => Y ω / σ) :=
    (Finset.measurable_sum _ fun j _ => measurable_const.mul (measurable_pi_apply j)).div_const σ
  have heq_prob : lawInf {ω : ℕ → ℝ | Y ω ≤ 1} =
      stdGauss (Iic (Real.sqrt (3 / (1 - 1 / (4 : ℝ) ^ n)))) := by
    rw [hpre, ← hinv_eq, ← Measure.map_apply hmeas_div measurableSet_Iic, hlaw_norm]
  unfold OMA.S_mo_439380.normalCDF
  rw [← heq_prob]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)

/-! ### Part 4: Growth boxes, uniform convergence, continuity, and analyticity -/

def goodBox (M : ℕ) : Set (ℕ → ℝ) :=
  {ω | ∀ j : ℕ, |ω j| ≤ (M : ℝ) * ((3 : ℝ) / 2) ^ j}

def goodSet : Set (ℕ → ℝ) := ⋃ M : ℕ, goodBox M

private lemma isClosed_goodBox (M : ℕ) : IsClosed (goodBox M) := by
  have heq : goodBox M = ⋂ j : ℕ, {ω : ℕ → ℝ | |ω j| ≤ (M : ℝ) * ((3 : ℝ) / 2) ^ j} := by
    ext ω; simp [goodBox]
  rw [heq]
  exact isClosed_iInter fun j =>
    isClosed_le ((continuous_apply j).abs) continuous_const

private lemma measurableSet_goodSet : MeasurableSet goodSet :=
  MeasurableSet.iUnion fun M => (isClosed_goodBox M).measurableSet

private lemma ae_mem_goodSet : ∀ᵐ ω ∂lawInf, ω ∈ goodSet := by
  let f : ℕ → (ℕ → ℝ) → ℝ≥0∞ := fun j ω => ENNReal.ofReal (|ω j| * ((2 : ℝ) / 3) ^ j)
  have hf_meas : ∀ j, Measurable (f j) := fun j =>
    ENNReal.measurable_ofReal.comp (((measurable_pi_apply j).abs).mul_const _)
  have hlint : ∫⁻ ω, ∑' j : ℕ, f j ω ∂lawInf < ⊤ := by
    rw [lintegral_tsum (fun j => (hf_meas j).aemeasurable)]
    have hterm : ∀ j : ℕ, ∫⁻ ω, f j ω ∂lawInf =
        ENNReal.ofReal (Real.sqrt (2 / Real.pi) * ((2 : ℝ) / 3) ^ j) := by
      intro j
      have hm := measurePreserving_eval_infinitePi (fun _ : ℕ => stdGauss) j
      have hint : Integrable (fun ω : ℕ → ℝ => |ω j| * ((2 : ℝ) / 3) ^ j) lawInf :=
        (hm.integrable_comp_of_integrable integrable_abs_stdGauss).mul_const _
      rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ω => by positivity)]
      have hmap : lawInf.map (fun ω : ℕ → ℝ => ω j) = stdGauss :=
        Measure.infinitePi_map_eval (fun _ : ℕ => stdGauss) j
      have hint_abs : ∫ ω : ℕ → ℝ, |ω j| ∂lawInf = ∫ x : ℝ, |x| ∂stdGauss := by
        rw [← hmap, integral_map (measurable_pi_apply j).aemeasurable
          (by rw [hmap]; exact integrable_abs_stdGauss.aestronglyMeasurable)]
      rw [integral_mul_const, hint_abs, integral_abs_stdGauss]
    simp_rw [hterm]
    have hsum : Summable (fun j : ℕ => Real.sqrt (2 / Real.pi) * ((2 : ℝ) / 3) ^ j) :=
      (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hsum]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top (Measurable.tsum hf_meas) hlint.ne] with ω hω
  refine mem_iUnion.mpr ⟨⌈(∑' j : ℕ, f j ω).toReal⌉₊, fun j => ?_⟩
  have hle : f j ω ≤ ∑' k : ℕ, f k ω := ENNReal.le_tsum j
  have hle_real : |ω j| * ((2 : ℝ) / 3) ^ j ≤ (∑' k : ℕ, f k ω).toReal := by
    have h1 := ENNReal.toReal_mono hω.ne hle
    rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  have hceil : (∑' k : ℕ, f k ω).toReal ≤ (⌈(∑' k : ℕ, f k ω).toReal⌉₊ : ℝ) := Nat.le_ceil _
  have hmul := le_trans hle_real hceil
  have hpow_pos : (0 : ℝ) < ((2 : ℝ) / 3) ^ j := by positivity
  have hmul' := mul_le_mul_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ ((3 : ℝ) / 2) ^ j)
  have hcancel : ((2 : ℝ) / 3) ^ j * ((3 : ℝ) / 2) ^ j = 1 := by
    rw [← mul_pow]; norm_num
  calc
    |ω j| = |ω j| * (((2 : ℝ) / 3) ^ j * ((3 : ℝ) / 2) ^ j) := by rw [hcancel, mul_one]
    _ = |ω j| * ((2 : ℝ) / 3) ^ j * ((3 : ℝ) / 2) ^ j := by ring
    _ ≤ (⌈(∑' k : ℕ, f k ω).toReal⌉₊ : ℝ) * ((3 : ℝ) / 2) ^ j := hmul'

private lemma term_bound_of_goodBox {M : ℕ} {ω : ℕ → ℝ} (hω : ω ∈ goodBox M)
    {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) ((5 : ℝ) / 8)) (j : ℕ) :
    ‖(ω j : ℂ) * w ^ (j + 1)‖ ≤ ((M : ℝ) * 5 / 8) * ((15 : ℝ) / 16) ^ j := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
  have hwle : ‖w‖ ≤ (5 : ℝ) / 8 := by simpa [mem_closedBall, dist_zero_right] using hw
  have hpow : ‖w‖ ^ (j + 1) ≤ ((5 : ℝ) / 8) ^ (j + 1) :=
    pow_le_pow_left₀ (norm_nonneg w) hwle (j + 1)
  calc
    |ω j| * ‖w‖ ^ (j + 1)
        ≤ ((M : ℝ) * ((3 : ℝ) / 2) ^ j) * ((5 : ℝ) / 8) ^ (j + 1) :=
      mul_le_mul (hω j) hpow (by positivity) (by positivity)
    _ = ((M : ℝ) * 5 / 8) * ((15 : ℝ) / 16) ^ j := by
      rw [pow_succ]
      have h15 : ((3 : ℝ) / 2) ^ j * ((5 : ℝ) / 8) ^ j = ((15 : ℝ) / 16) ^ j := by
        rw [← mul_pow]; norm_num
      calc
        ((M : ℝ) * ((3 : ℝ) / 2) ^ j) * (((5 : ℝ) / 8) ^ j * ((5 : ℝ) / 8))
            = ((M : ℝ) * (5 / 8)) * (((3 : ℝ) / 2) ^ j * ((5 : ℝ) / 8) ^ j) := by ring
        _ = ((M : ℝ) * 5 / 8) * ((15 : ℝ) / 16) ^ j := by rw [h15]; ring

private lemma summable_bound_goodBox (M : ℕ) :
    Summable (fun j : ℕ => ((M : ℝ) * 5 / 8) * ((15 : ℝ) / 16) ^ j) :=
  (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _

private lemma tendstoUniformlyOn_revPoly {M : ℕ} {ω : ℕ → ℝ} (hω : ω ∈ goodBox M) :
    TendstoUniformlyOn (fun n w => revPoly n ω w) (revSeries ω) atTop
      (closedBall (0 : ℂ) ((5 : ℝ) / 8)) := by
  have hsum := tendstoUniformlyOn_tsum_nat (summable_bound_goodBox M)
    (fun j w hw => term_bound_of_goodBox hω hw j)
  rw [Metric.tendstoUniformlyOn_iff] at hsum ⊢
  intro ε hε
  filter_upwards [hsum ε hε] with n hn w hw
  simpa [revPoly, revSeries, dist_eq_norm] using hn w hw

private lemma continuousOn_revSeries_joint (M : ℕ) :
    ContinuousOn (fun p : (ℕ → ℝ) × ℂ => revSeries p.1 p.2)
      (goodBox M ×ˢ closedBall (0 : ℂ) ((5 : ℝ) / 8)) := by
  have hsum : ContinuousOn (fun p : (ℕ → ℝ) × ℂ => ∑' j : ℕ, (p.1 j : ℂ) * p.2 ^ (j + 1))
      (goodBox M ×ˢ closedBall (0 : ℂ) ((5 : ℝ) / 8)) := by
    refine continuousOn_tsum (fun j => ?_) (summable_bound_goodBox M) (fun j p hp => ?_)
    · exact ((Complex.continuous_ofReal.comp ((continuous_apply j).comp continuous_fst)).mul
        (continuous_snd.pow (j + 1))).continuousOn
    · exact term_bound_of_goodBox hp.1 hp.2 j
  exact continuousOn_const.add hsum

private lemma continuousOn_revSeries {ω : ℕ → ℝ} (hω : ω ∈ goodSet) :
    ContinuousOn (revSeries ω) (closedBall (0 : ℂ) ((5 : ℝ) / 8)) := by
  obtain ⟨M, hM⟩ := mem_iUnion.mp hω
  exact (continuousOn_revSeries_joint M).comp (continuous_const.prodMk continuous_id).continuousOn
    (fun w hw => ⟨hM, hw⟩)

private lemma analyticOnNhd_revSeries {ω : ℕ → ℝ} (hω : ω ∈ goodSet) :
    AnalyticOnNhd ℂ (revSeries ω) (ball (0 : ℂ) ((5 : ℝ) / 8)) := by
  obtain ⟨M, hM⟩ := mem_iUnion.mp hω
  have hdiff_sum : DifferentiableOn ℂ (fun w : ℂ => ∑' j : ℕ, (ω j : ℂ) * w ^ (j + 1))
      (ball (0 : ℂ) ((5 : ℝ) / 8)) := by
    refine Complex.differentiableOn_tsum_of_summable_norm (summable_bound_goodBox M)
      (fun j => (differentiable_const _ |>.mul (differentiable_pow (j + 1))).differentiableOn)
      isOpen_ball (fun j w hw => term_bound_of_goodBox hM (ball_subset_closedBall hw) j)
  have hdiff : DifferentiableOn ℂ (revSeries ω) (ball (0 : ℂ) ((5 : ℝ) / 8)) :=
    (differentiableOn_const 1).add hdiff_sum
  exact hdiff.analyticOnNhd isOpen_ball

private lemma revSeries_conj {ω : ℕ → ℝ} (hω : ω ∈ goodSet) {w : ℂ}
    (hw : w ∈ closedBall (0 : ℂ) ((5 : ℝ) / 8)) :
    revSeries ω ((starRingEnd ℂ) w) = (starRingEnd ℂ) (revSeries ω w) := by
  obtain ⟨M, hM⟩ := mem_iUnion.mp hω
  have hs : Summable (fun j : ℕ => (ω j : ℂ) * w ^ (j + 1)) :=
    Summable.of_norm_bounded (summable_bound_goodBox M) (term_bound_of_goodBox hM hw)
  unfold revSeries
  rw [map_add, map_one, Complex.conj_tsum]
  congr 1
  refine tsum_congr fun j => ?_
  simp [Complex.conj_ofReal]

/-! ### Part 5: Splitting off first two coordinates and boundary zeros have probability 0 -/

private def split2Fun (ω : ℕ → ℝ) : (ℝ × ℝ) × (ℕ → ℝ) :=
  ((ω 0, ω 1), fun j => ω (j + 2))

private def split2Inv (p : (ℝ × ℝ) × (ℕ → ℝ)) : ℕ → ℝ
  | 0 => p.1.1
  | 1 => p.1.2
  | j + 2 => p.2 j

private def split2Equiv : (ℕ → ℝ) ≃ᵐ ((ℝ × ℝ) × (ℕ → ℝ)) where
  toFun := split2Fun
  invFun := split2Inv
  left_inv := fun ω => by
    ext j
    cases j with
    | zero => rfl
    | succ j =>
      cases j with
      | zero => rfl
      | succ k => rfl
  right_inv := fun ⟨⟨x, y⟩, τ⟩ => by
    ext
    · rfl
    · rfl
    · rfl
  measurable_toFun :=
    ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)).prodMk
      (measurable_pi_lambda _ fun j => measurable_pi_apply (j + 2))
  measurable_invFun := by
    refine measurable_pi_lambda _ fun j => ?_
    cases j with
    | zero => exact measurable_fst.comp measurable_fst
    | succ j =>
      cases j with
      | zero => exact measurable_snd.comp measurable_fst
      | succ k => exact (measurable_pi_apply k).comp measurable_snd

private lemma measurePreserving_split2 :
    MeasurePreserving split2Equiv lawInf ((stdGauss.prod stdGauss).prod lawInf) := by
  refine ⟨split2Equiv.measurable, ?_⟩
  rw [MeasurableEquiv.map_apply_eq_iff_map_symm_apply_eq]
  refine (Measure.eq_infinitePi (fun _ : ℕ => stdGauss) fun s t ht => ?_).symm
  rw [Measure.map_apply split2Equiv.symm.measurable (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  let t0 : Set ℝ := if 0 ∈ s then t 0 else Set.univ
  let t1 : Set ℝ := if 1 ∈ s then t 1 else Set.univ
  let s' : Finset ℕ := (s.filter (2 ≤ ·)).image (· - 2)
  have hpre : split2Equiv.symm ⁻¹' (Set.pi (s : Set ℕ) t) =
      (t0 ×ˢ t1) ×ˢ Set.pi (s' : Set ℕ) (fun j => t (j + 2)) := by
    ext ⟨⟨x, y⟩, τ⟩
    simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_prod]
    constructor
    · intro h
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · dsimp only [t0]
        split_ifs with h0
        · exact h 0 h0
        · trivial
      · dsimp only [t1]
        split_ifs with h1
        · exact h 1 h1
        · trivial
      · intro j hj
        rcases Finset.mem_image.mp hj with ⟨m, hm, rfl⟩
        rcases Finset.mem_filter.mp hm with ⟨hms, hm2⟩
        have hEq : m - 2 + 2 = m := by omega
        rw [hEq]
        have h' := h m hms
        have hval : split2Equiv.symm ((x, y), τ) m = τ (m - 2) := by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm2
          rfl
        rwa [hval] at h'
    · rintro ⟨⟨hx, hy⟩, hτ⟩ i hi
      cases i with
      | zero =>
        change x ∈ t 0
        simpa [t0, hi] using hx
      | succ i =>
        cases i with
        | zero =>
          change y ∈ t 1
          simpa [t1, hi] using hy
        | succ k =>
          change τ k ∈ t (k + 2)
          have hmem : k ∈ s' :=
            Finset.mem_image.mpr ⟨k + 2, Finset.mem_filter.mpr ⟨hi, by omega⟩, by omega⟩
          exact hτ k hmem
  rw [hpre, Measure.prod_prod, Measure.prod_prod, Measure.infinitePi_pi _ (fun j _ => ht (j + 2))]
  have hs_split : s = (if 0 ∈ s then ({0} : Finset ℕ) else ∅) ∪
      ((if 1 ∈ s then ({1} : Finset ℕ) else ∅) ∪ s'.image (· + 2)) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_image, s', Finset.mem_filter]
    cases i with
    | zero =>
      by_cases h0 : 0 ∈ s <;> by_cases h1 : 1 ∈ s <;> simp [h0, h1]
    | succ i =>
      cases i with
      | zero =>
        by_cases h0 : 0 ∈ s <;> by_cases h1 : 1 ∈ s <;> simp [h0, h1]
      | succ k =>
        simp only [apply_ite (k + 2 ∈ ·), Finset.mem_singleton, Finset.notMem_empty,
          Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ite_self, false_or]
        have hne1 : k + 2 ≠ 1 := by omega
        simp only [hne1, ite_self, false_or]
        constructor
        · intro hk
          exact ⟨k, ⟨k + 2, ⟨hk, by omega⟩, by omega⟩, rfl⟩
        · rintro ⟨j, ⟨m, ⟨hm, hm2⟩, rfl⟩, heq⟩
          have : m = k + 2 := by omega
          rwa [← this]
  have hd1 : Disjoint (if 0 ∈ s then ({0} : Finset ℕ) else ∅)
      ((if 1 ∈ s then ({1} : Finset ℕ) else ∅) ∪ s'.image (· + 2)) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    have ha0 : a = 0 := by
      split_ifs at ha with h0
      · exact Finset.mem_singleton.mp ha
      · exact absurd ha (Finset.notMem_empty _)
    subst ha0
    simp only [Finset.mem_union, Finset.mem_image] at hb
    rcases hb with h1 | ⟨j, _, hj⟩
    · split_ifs at h1 with h1s
      · simp at h1
      · simp at h1
    · omega
  have hd2 : Disjoint (if 1 ∈ s then ({1} : Finset ℕ) else ∅) (s'.image (· + 2)) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    have ha1 : a = 1 := by
      split_ifs at ha with h1
      · exact Finset.mem_singleton.mp ha
      · exact absurd ha (Finset.notMem_empty _)
    subst ha1
    rcases Finset.mem_image.mp hb with ⟨j, _, hj⟩
    omega
  conv_rhs => rw [hs_split, Finset.prod_union hd1, Finset.prod_union hd2]
  have hprod0 : stdGauss t0 = ∏ i ∈ (if 0 ∈ s then ({0} : Finset ℕ) else ∅), stdGauss (t i) := by
    by_cases h0 : 0 ∈ s <;> simp [t0, h0]
  have hprod1 : stdGauss t1 = ∏ i ∈ (if 1 ∈ s then ({1} : Finset ℕ) else ∅), stdGauss (t i) := by
    by_cases h1 : 1 ∈ s <;> simp [t1, h1]
  have hprod2 : (∏ j ∈ s', stdGauss (t (j + 2))) = ∏ i ∈ s'.image (· + 2), stdGauss (t i) :=
    (Finset.prod_image (f := fun i => stdGauss (t i)) (g := fun j => j + 2)
      (fun a _ b _ h => by dsimp only at h; omega)).symm
  rw [hprod0, hprod1, hprod2, mul_assoc]

private def tailBox (M : ℕ) : Set (ℕ → ℝ) :=
  {τ | ∀ j : ℕ, |τ j| ≤ (M : ℝ) * ((3 : ℝ) / 2) ^ (j + 2)}

private lemma isClosed_tailBox (M : ℕ) : IsClosed (tailBox M) := by
  have heq : tailBox M = ⋂ j : ℕ, {τ : ℕ → ℝ | |τ j| ≤ (M : ℝ) * ((3 : ℝ) / 2) ^ (j + 2)} := by
    ext τ; simp [tailBox]
  rw [heq]
  exact isClosed_iInter fun j =>
    isClosed_le ((continuous_apply j).abs) continuous_const

private noncomputable def tailSeries (τ : ℕ → ℝ) (w : ℂ) : ℂ :=
  1 + ∑' j : ℕ, (τ j : ℂ) * w ^ (j + 3)

private lemma tail_term_bound {M : ℕ} {τ : ℕ → ℝ} (hτ : τ ∈ tailBox M)
    {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) ((5 : ℝ) / 8)) (j : ℕ) :
    ‖(τ j : ℂ) * w ^ (j + 3)‖ ≤ ((M : ℝ) * ((3 : ℝ) / 2) ^ 2 * ((5 : ℝ) / 8) ^ 3) * ((15 : ℝ) / 16) ^ j := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
  have hwle : ‖w‖ ≤ (5 : ℝ) / 8 := by simpa [mem_closedBall, dist_zero_right] using hw
  have hpow : ‖w‖ ^ (j + 3) ≤ ((5 : ℝ) / 8) ^ (j + 3) :=
    pow_le_pow_left₀ (norm_nonneg w) hwle (j + 3)
  calc
    |τ j| * ‖w‖ ^ (j + 3)
        ≤ ((M : ℝ) * ((3 : ℝ) / 2) ^ (j + 2)) * ((5 : ℝ) / 8) ^ (j + 3) :=
      mul_le_mul (hτ j) hpow (by positivity) (by positivity)
    _ = ((M : ℝ) * ((3 : ℝ) / 2) ^ 2 * ((5 : ℝ) / 8) ^ 3) * ((15 : ℝ) / 16) ^ j := by
      have h15 : ((3 : ℝ) / 2) ^ j * ((5 : ℝ) / 8) ^ j = ((15 : ℝ) / 16) ^ j := by
        rw [← mul_pow]; norm_num
      rw [pow_add, pow_add]
      calc
        ((M : ℝ) * (((3 : ℝ) / 2) ^ j * ((3 : ℝ) / 2) ^ 2)) *
            (((5 : ℝ) / 8) ^ j * ((5 : ℝ) / 8) ^ 3)
            = ((M : ℝ) * ((3 : ℝ) / 2) ^ 2 * ((5 : ℝ) / 8) ^ 3) *
                (((3 : ℝ) / 2) ^ j * ((5 : ℝ) / 8) ^ j) := by ring
        _ = ((M : ℝ) * ((3 : ℝ) / 2) ^ 2 * ((5 : ℝ) / 8) ^ 3) * ((15 : ℝ) / 16) ^ j := by rw [h15]

private lemma summable_tail_bound (M : ℕ) :
    Summable (fun j : ℕ => ((M : ℝ) * ((3 : ℝ) / 2) ^ 2 * ((5 : ℝ) / 8) ^ 3) * ((15 : ℝ) / 16) ^ j) :=
  (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _

private lemma continuousOn_tailSeries_joint (M : ℕ) :
    ContinuousOn (fun p : (ℕ → ℝ) × ℂ => tailSeries p.1 p.2)
      (tailBox M ×ˢ closedBall (0 : ℂ) ((5 : ℝ) / 8)) := by
  have hsum : ContinuousOn (fun p : (ℕ → ℝ) × ℂ => ∑' j : ℕ, (p.1 j : ℂ) * p.2 ^ (j + 3))
      (tailBox M ×ˢ closedBall (0 : ℂ) ((5 : ℝ) / 8)) := by
    refine continuousOn_tsum (fun j => ?_) (summable_tail_bound M) (fun j p hp => ?_)
    · exact ((Complex.continuous_ofReal.comp ((continuous_apply j).comp continuous_fst)).mul
        (continuous_snd.pow (j + 3))).continuousOn
    · exact tail_term_bound hp.1 hp.2 j
  exact continuousOn_const.add hsum

private lemma differentiableOn_tailSeries {M : ℕ} {τ : ℕ → ℝ} (hτ : τ ∈ tailBox M) :
    DifferentiableOn ℂ (tailSeries τ) (ball (0 : ℂ) ((5 : ℝ) / 8)) := by
  have hsum : DifferentiableOn ℂ (fun w : ℂ => ∑' j : ℕ, (τ j : ℂ) * w ^ (j + 3))
      (ball (0 : ℂ) ((5 : ℝ) / 8)) := by
    refine Complex.differentiableOn_tsum_of_summable_norm (summable_tail_bound M)
      (fun j => (differentiable_const _ |>.mul (differentiable_pow (j + 3))).differentiableOn)
      isOpen_ball (fun j w hw => tail_term_bound hτ (ball_subset_closedBall hw) j)
  exact (differentiableOn_const 1).add hsum

private lemma revSeries_split2Inv {M : ℕ} {x y : ℝ} {τ : ℕ → ℝ} (hτ : τ ∈ tailBox M)
    {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) ((5 : ℝ) / 8)) :
    revSeries (split2Inv ((x, y), τ)) w = (x : ℂ) * w + (y : ℂ) * w ^ 2 + tailSeries τ w := by
  have hs_tail : Summable (fun j : ℕ => (τ j : ℂ) * w ^ (j + 3)) :=
    Summable.of_norm_bounded (summable_tail_bound M) (tail_term_bound hτ hw)
  have hs1 : Summable (fun j : ℕ => (split2Inv ((x, y), τ) (j + 1) : ℂ) * w ^ (j + 2)) := by
    rw [← summable_nat_add_iff 1]
    exact hs_tail
  have hs0 : Summable (fun j : ℕ => (split2Inv ((x, y), τ) j : ℂ) * w ^ (j + 1)) := by
    rw [← summable_nat_add_iff 1]
    exact hs1
  unfold revSeries tailSeries
  rw [hs0.tsum_eq_zero_add, hs1.tsum_eq_zero_add]
  simp only [split2Inv, zero_add, pow_one]
  ring

private lemma gaussProd_ac_volume :
    (stdGauss.prod stdGauss) ≪ (volume : Measure (ℝ × ℝ)) := by
  rw [Measure.volume_eq_prod]
  exact (gaussianReal_absolutelyContinuous 0 one_ne_zero).prod
    (gaussianReal_absolutelyContinuous 0 one_ne_zero)

private lemma gaussProd_image_eq_zero_of_differentiableOn {I : Set ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : DifferentiableOn ℝ γ I) :
    (stdGauss.prod stdGauss) (γ '' I) = 0 := by
  apply gaussProd_ac_volume
  let G : ℝ × ℝ → ℝ × ℝ := fun p => γ p.1
  have hG : DifferentiableOn ℝ G (I ×ˢ ({0} : Set ℝ)) :=
    hγ.comp differentiableOn_fst (fun p hp => hp.1)
  have hvol0 : (volume : Measure (ℝ × ℝ)) (I ×ˢ ({0} : Set ℝ)) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  have himg : γ '' I = G '' (I ×ˢ ({0} : Set ℝ)) := by
    ext q
    simp only [mem_image, Prod.exists, mem_prod, mem_singleton_iff, G]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, 0, ⟨ht, rfl⟩, rfl⟩
    · rintro ⟨t, _, ⟨ht, _⟩, rfl⟩
      exact ⟨t, ht, rfl⟩
  rw [himg]
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hG hvol0

private noncomputable def halfCircle (θ : ℝ) : ℂ :=
  ((1 / 2 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)

private lemma norm_halfCircle (θ : ℝ) : ‖halfCircle θ‖ = (1 : ℝ) / 2 := by
  rw [halfCircle, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num),
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma halfCircle_mem_ball (θ : ℝ) : halfCircle θ ∈ ball (0 : ℂ) ((5 : ℝ) / 8) := by
  rw [mem_ball, dist_zero_right, norm_halfCircle]
  norm_num

private lemma halfCircle_ne_zero (θ : ℝ) : halfCircle θ ≠ 0 := by
  intro h
  have := norm_halfCircle θ
  rw [h, norm_zero] at this
  norm_num at this

private lemma halfCircle_re_im (θ : ℝ) :
    (halfCircle θ).re = Real.cos θ / 2 ∧ (halfCircle θ).im = Real.sin θ / 2 := by
  constructor
  · rw [halfCircle, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re]
    ring
  · rw [halfCircle, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_im]
    ring

private lemma lawInf_realBdryZero_eq_zero (r : ℝ) (hr : r = 1 / 2 ∨ r = -1 / 2) :
    lawInf {ω : ℕ → ℝ | ω ∈ goodSet ∧ revSeries ω (r : ℂ) = 0} = 0 := by
  have hr_ne : r ≠ 0 := by rcases hr with rfl | rfl <;> norm_num
  have hr_ball : (r : ℂ) ∈ closedBall (0 : ℂ) ((5 : ℝ) / 8) := by
    rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    rcases hr with rfl | rfl <;> norm_num
  have hsub : {ω : ℕ → ℝ | ω ∈ goodSet ∧ revSeries ω (r : ℂ) = 0} ⊆
      ⋃ M : ℕ, split2Equiv ⁻¹' {p : (ℝ × ℝ) × (ℕ → ℝ) |
        p.2 ∈ tailBox M ∧ (p.1.1 : ℂ) * (r : ℂ) + (p.1.2 : ℂ) * (r : ℂ) ^ 2 + tailSeries p.2 (r : ℂ) = 0} := by
    intro ω ⟨hgood, hzero⟩
    obtain ⟨M, hM⟩ := mem_iUnion.mp hgood
    refine mem_iUnion.mpr ⟨M, ?_⟩
    have hτ : (split2Equiv ω).2 ∈ tailBox M := fun j => hM (j + 2)
    refine ⟨hτ, ?_⟩
    have heq : split2Inv (split2Equiv ω) = ω := split2Equiv.left_inv ω
    rw [← revSeries_split2Inv hτ hr_ball, heq]
    exact hzero
  refine measure_mono_null hsub (measure_iUnion_null fun M => ?_)
  let B : Set ((ℝ × ℝ) × (ℕ → ℝ)) :=
    {p | p.2 ∈ tailBox M ∧ (p.1.1 : ℂ) * (r : ℂ) + (p.1.2 : ℂ) * (r : ℂ) ^ 2 + tailSeries p.2 (r : ℂ) = 0}
  have hB_closed : IsClosed B := by
    have hdom : IsClosed ((Set.univ : Set (ℝ × ℝ)) ×ˢ tailBox M) := isClosed_univ.prod (isClosed_tailBox M)
    have hcont : ContinuousOn
        (fun p : (ℝ × ℝ) × (ℕ → ℝ) =>
          (p.1.1 : ℂ) * (r : ℂ) + (p.1.2 : ℂ) * (r : ℂ) ^ 2 + tailSeries p.2 (r : ℂ))
        ((Set.univ : Set (ℝ × ℝ)) ×ˢ tailBox M) := by
      refine (((Complex.continuous_ofReal.comp (continuous_fst.comp continuous_fst)).mul continuous_const).add
        ((Complex.continuous_ofReal.comp (continuous_snd.comp continuous_fst)).mul continuous_const)).continuousOn.add ?_
      exact (continuousOn_tailSeries_joint M).comp (continuous_snd.prodMk continuous_const).continuousOn
        (fun p hp => ⟨hp.2, hr_ball⟩)
    have hEq : B = ((Set.univ : Set (ℝ × ℝ)) ×ˢ tailBox M) ∩
        {p | (p.1.1 : ℂ) * (r : ℂ) + (p.1.2 : ℂ) * (r : ℂ) ^ 2 + tailSeries p.2 (r : ℂ) = 0} := by
      ext p; simp [B]
    rw [hEq]
    exact hcont.preimage_isClosed_of_isClosed hdom isClosed_singleton
  rw [measurePreserving_split2.measure_preimage hB_closed.measurableSet.nullMeasurableSet,
    Measure.prod_apply_symm hB_closed.measurableSet]
  refine lintegral_eq_zero_iff (measurable_measure_prodMk_right hB_closed.measurableSet) |>.mpr
    (ae_of_all _ fun τ => ?_)
  by_cases hτ : τ ∈ tailBox M
  · let γ : ℝ → ℝ × ℝ := fun y => (-(y * r + (tailSeries τ (r : ℂ)).re / r), y)
    have hγ_diff : DifferentiableOn ℝ γ Set.univ := by
      have h1 : Differentiable ℝ (fun y : ℝ => -(y * r + (tailSeries τ (r : ℂ)).re / r)) :=
        ((differentiable_id.mul_const r).add_const _).neg
      exact (h1.prodMk differentiable_id).differentiableOn
    have hslice : (Prod.mk · τ) ⁻¹' B ⊆ γ '' Set.univ := by
      rintro ⟨x, y⟩ ⟨_, hzero⟩
      have hre := congrArg Complex.re hzero
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, Complex.zero_re] at hre
      have hsq : ((r : ℂ) ^ 2).re = r ^ 2 := by
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
      rw [hsq] at hre
      have hx : x = -(y * r + (tailSeries τ (r : ℂ)).re / r) := by
        have h1 : x * r = -(y * r ^ 2 + (tailSeries τ (r : ℂ)).re) := by linarith
        calc
          x = (x * r) / r := by field_simp [hr_ne]
          _ = -(y * r ^ 2 + (tailSeries τ (r : ℂ)).re) / r := by rw [h1]
          _ = -(y * r + (tailSeries τ (r : ℂ)).re / r) := by field_simp [hr_ne]
      exact ⟨y, mem_univ y, Prod.ext hx.symm rfl⟩
    exact measure_mono_null hslice (gaussProd_image_eq_zero_of_differentiableOn hγ_diff)
  · have hemp : (Prod.mk · τ) ⁻¹' B = ∅ := by
      ext xy; simp [B, hτ]
    dsimp only
    rw [hemp, measure_empty]
    rfl

private lemma lawInf_nonrealBdryZero_eq_zero :
    lawInf {ω : ℕ → ℝ | ω ∈ goodSet ∧ ∃ θ ∈ Ioo (0 : ℝ) Real.pi, revSeries ω (halfCircle θ) = 0} = 0 := by
  let a : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 2)
  let b : ℕ → ℝ := fun k => Real.pi - 1 / ((k : ℝ) + 2)
  have hsub : {ω : ℕ → ℝ | ω ∈ goodSet ∧ ∃ θ ∈ Ioo (0 : ℝ) Real.pi, revSeries ω (halfCircle θ) = 0} ⊆
      ⋃ M : ℕ, ⋃ k : ℕ, split2Equiv ⁻¹' {p : (ℝ × ℝ) × (ℕ → ℝ) |
        p.2 ∈ tailBox M ∧ ∃ θ ∈ Icc (a k) (b k),
          (p.1.1 : ℂ) * halfCircle θ + (p.1.2 : ℂ) * (halfCircle θ) ^ 2 + tailSeries p.2 (halfCircle θ) = 0} := by
    intro ω ⟨hgood, θ, ⟨hθ0, hθpi⟩, hzero⟩
    obtain ⟨M, hM⟩ := mem_iUnion.mp hgood
    obtain ⟨k₁, hk₁⟩ := exists_nat_gt (1 / θ)
    obtain ⟨k₂, hk₂⟩ := exists_nat_gt (1 / (Real.pi - θ))
    let k := max k₁ k₂
    refine mem_iUnion.mpr ⟨M, mem_iUnion.mpr ⟨k, ?_⟩⟩
    have hτ : (split2Equiv ω).2 ∈ tailBox M := fun j => hM (j + 2)
    have hak : a k ≤ θ := by
      have hkpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have h1 : (k₁ : ℝ) ≤ k := Nat.cast_le.mpr (le_max_left _ _)
      have hlt : 1 / θ < (k : ℝ) + 2 := by linarith
      rw [div_lt_iff₀ hθ0] at hlt
      exact le_of_lt ((div_lt_iff₀ hkpos).mpr (by linarith))
    have hbk : θ ≤ b k := by
      have hpos : 0 < Real.pi - θ := sub_pos.mpr hθpi
      have hkpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have h2 : (k₂ : ℝ) ≤ k := Nat.cast_le.mpr (le_max_right _ _)
      have hlt : 1 / (Real.pi - θ) < (k : ℝ) + 2 := by linarith
      rw [div_lt_iff₀ hpos] at hlt
      have hdiv : 1 / ((k : ℝ) + 2) < Real.pi - θ := (div_lt_iff₀ hkpos).mpr (by linarith)
      linarith
    refine ⟨hτ, θ, ⟨hak, hbk⟩, ?_⟩
    have heq : split2Inv (split2Equiv ω) = ω := split2Equiv.left_inv ω
    rw [← revSeries_split2Inv hτ (ball_subset_closedBall (halfCircle_mem_ball θ)), heq]
    exact hzero
  refine measure_mono_null hsub (measure_iUnion_null fun M => measure_iUnion_null fun k => ?_)
  let B : Set ((ℝ × ℝ) × (ℕ → ℝ)) :=
    {p | p.2 ∈ tailBox M ∧ ∃ θ ∈ Icc (a k) (b k),
      (p.1.1 : ℂ) * halfCircle θ + (p.1.2 : ℂ) * (halfCircle θ) ^ 2 + tailSeries p.2 (halfCircle θ) = 0}
  have hB_closed : IsClosed B := by
    have : CompactSpace (Icc (a k) (b k)) := isCompact_iff_compactSpace.mp isCompact_Icc
    let S : Set ((ℝ × ℝ) × (ℕ → ℝ)) := (Set.univ : Set (ℝ × ℝ)) ×ˢ tailBox M
    have hS : IsClosed S := isClosed_univ.prod (isClosed_tailBox M)
    let Z : Set (((ℝ × ℝ) × (ℕ → ℝ)) × Icc (a k) (b k)) :=
      {q | q.1 ∈ S ∧
        (q.1.1.1 : ℂ) * halfCircle q.2.1 + (q.1.1.2 : ℂ) * (halfCircle q.2.1) ^ 2 +
          tailSeries q.1.2 (halfCircle q.2.1) = 0}
    have hhc_cont : Continuous halfCircle :=
      continuous_const.mul (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal).mul continuous_const))
    have hZ : IsClosed Z := by
      have hdom : IsClosed (S ×ˢ (Set.univ : Set (Icc (a k) (b k)))) := hS.prod isClosed_univ
      have hcont : ContinuousOn
          (fun q : ((ℝ × ℝ) × (ℕ → ℝ)) × Icc (a k) (b k) =>
            (q.1.1.1 : ℂ) * halfCircle q.2.1 + (q.1.1.2 : ℂ) * (halfCircle q.2.1) ^ 2 +
              tailSeries q.1.2 (halfCircle q.2.1))
          (S ×ˢ (Set.univ : Set (Icc (a k) (b k)))) := by
        have hqθ : Continuous (fun q : ((ℝ × ℝ) × (ℕ → ℝ)) × Icc (a k) (b k) => halfCircle q.2.1) :=
          hhc_cont.comp (continuous_subtype_val.comp continuous_snd)
        have h1 : Continuous (fun q : ((ℝ × ℝ) × (ℕ → ℝ)) × Icc (a k) (b k) =>
            (q.1.1.1 : ℂ) * halfCircle q.2.1 + (q.1.1.2 : ℂ) * (halfCircle q.2.1) ^ 2) :=
          ((Complex.continuous_ofReal.comp (continuous_fst.comp (continuous_fst.comp continuous_fst))).mul hqθ).add
            ((Complex.continuous_ofReal.comp (continuous_snd.comp (continuous_fst.comp continuous_fst))).mul (hqθ.pow 2))
        have h2 : ContinuousOn
            (fun q : ((ℝ × ℝ) × (ℕ → ℝ)) × Icc (a k) (b k) => tailSeries q.1.2 (halfCircle q.2.1))
            (S ×ˢ (Set.univ : Set (Icc (a k) (b k)))) :=
          (continuousOn_tailSeries_joint M).comp
            ((continuous_snd.comp continuous_fst).prodMk hqθ).continuousOn
            (fun q hq => ⟨hq.1.2, ball_subset_closedBall (halfCircle_mem_ball q.2.1)⟩)
        exact h1.continuousOn.add h2
      have hEq : Z = (S ×ˢ (Set.univ : Set (Icc (a k) (b k)))) ∩
          {q | (q.1.1.1 : ℂ) * halfCircle q.2.1 + (q.1.1.2 : ℂ) * (halfCircle q.2.1) ^ 2 +
            tailSeries q.1.2 (halfCircle q.2.1) = 0} := by
        ext q; simp [Z]
      rw [hEq]
      exact hcont.preimage_isClosed_of_isClosed hdom isClosed_singleton
    have himg : Prod.fst '' Z = B := by
      ext p
      simp only [mem_image, Z, B, S, mem_ofPred_eq, mem_prod, mem_univ, true_and]
      constructor
      · rintro ⟨⟨p', ⟨θ, hθ⟩⟩, ⟨hτ, hzero⟩, rfl⟩
        exact ⟨hτ, θ, hθ, hzero⟩
      · rintro ⟨hτ, θ, hθ, hzero⟩
        exact ⟨(p, ⟨θ, hθ⟩), ⟨hτ, hzero⟩, rfl⟩
    rw [← himg]
    exact isClosedMap_fst_of_compactSpace Z hZ
  rw [measurePreserving_split2.measure_preimage hB_closed.measurableSet.nullMeasurableSet,
    Measure.prod_apply_symm hB_closed.measurableSet]
  refine lintegral_eq_zero_iff (measurable_measure_prodMk_right hB_closed.measurableSet) |>.mpr
    (ae_of_all _ fun τ => ?_)
  by_cases hτ : τ ∈ tailBox M
  · let q : ℝ → ℂ := fun θ => tailSeries τ (halfCircle θ) / halfCircle θ
    let yFun : ℝ → ℝ := fun θ => -2 * (q θ).im / Real.sin θ
    let xFun : ℝ → ℝ := fun θ => -(q θ).re - yFun θ * (Real.cos θ / 2)
    let γ : ℝ → ℝ × ℝ := fun θ => (xFun θ, yFun θ)
    have hhc_diff : Differentiable ℝ halfCircle := by
      have h1 : Differentiable ℝ (fun θ : ℝ => (θ : ℂ) * Complex.I) :=
        Complex.ofRealCLM.differentiable.mul_const Complex.I
      have hexp : Differentiable ℂ Complex.exp := Complex.differentiable_exp
      exact ((hexp.restrictScalars ℝ).comp h1).const_mul _
    have hq_diff : Differentiable ℝ q := by
      intro θ
      have ht_at : DifferentiableAt ℂ (tailSeries τ) (halfCircle θ) :=
        (differentiableOn_tailSeries hτ).differentiableAt
          (isOpen_ball.mem_nhds (halfCircle_mem_ball θ))
      exact ((ht_at.restrictScalars ℝ).comp θ (hhc_diff θ)).div (hhc_diff θ) (halfCircle_ne_zero θ)
    have hq_re_diff : Differentiable ℝ (fun θ => (q θ).re) :=
      Complex.reCLM.differentiable.comp hq_diff
    have hq_im_diff : Differentiable ℝ (fun θ => (q θ).im) :=
      Complex.imCLM.differentiable.comp hq_diff
    have hy_diff : DifferentiableOn ℝ yFun (Ioo (0 : ℝ) Real.pi) := by
      intro θ hθ
      have hsin_ne : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
      exact (((hq_im_diff θ).const_mul (-2)).div (Real.differentiable_sin θ) hsin_ne).differentiableWithinAt
    have hx_diff : DifferentiableOn ℝ xFun (Ioo (0 : ℝ) Real.pi) := by
      intro θ hθ
      exact ((hq_re_diff θ).neg.differentiableWithinAt).sub
        ((hy_diff θ hθ).mul ((Real.differentiable_cos θ).div_const 2).differentiableWithinAt)
    have hγ_diff : DifferentiableOn ℝ γ (Ioo (0 : ℝ) Real.pi) := hx_diff.prodMk hy_diff
    have hslice : (Prod.mk · τ) ⁻¹' B ⊆ γ '' Ioo (0 : ℝ) Real.pi := by
      rintro ⟨x, y⟩ ⟨_, θ, hθIcc, hzero⟩
      have hθIoo : θ ∈ Ioo (0 : ℝ) Real.pi := by
        have hkpos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
        exact ⟨lt_of_lt_of_le hkpos hθIcc.1, lt_of_le_of_lt hθIcc.2 (by linarith)⟩
      have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθIoo.1 hθIoo.2
      have hdiv : (x : ℂ) + (y : ℂ) * halfCircle θ + q θ = 0 := by
        have hw0 : halfCircle θ ≠ 0 := halfCircle_ne_zero θ
        simp only [q]
        field_simp [hw0]
        linear_combination hzero
      have hre_hc := (halfCircle_re_im θ).1
      have him_hc := (halfCircle_re_im θ).2
      have him_eq := congrArg Complex.im hdiv
      simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re,
        zero_mul, add_zero, Complex.zero_im, him_hc] at him_eq
      have hy_eq : y = yFun θ := by
        simp only [yFun]
        field_simp [hsin_pos.ne']
        linarith
      have hre_eq := congrArg Complex.re hdiv
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.zero_re, hre_hc] at hre_eq
      have hx_eq : x = xFun θ := by
        simp only [xFun, ← hy_eq]
        linarith
      exact ⟨θ, hθIoo, Prod.ext hx_eq.symm hy_eq.symm⟩
    exact measure_mono_null hslice (gaussProd_image_eq_zero_of_differentiableOn hγ_diff)
  · have hemp : (Prod.mk · τ) ⁻¹' B = ∅ := by
      ext xy; simp [B, hτ]
    dsimp only
    rw [hemp, measure_empty]
    rfl

private def bdryZero : Set (ℕ → ℝ) :=
  {ω | ω ∈ goodSet ∧ ∃ w : ℂ, ‖w‖ = (1 : ℝ) / 2 ∧ revSeries ω w = 0}

private lemma exists_halfCircle_of_norm_eq_half_im_pos {w : ℂ}
    (hnorm : ‖w‖ = (1 : ℝ) / 2) (him : 0 < w.im) :
    ∃ θ ∈ Ioo (0 : ℝ) Real.pi, halfCircle θ = w := by
  have hsq : w.re ^ 2 + w.im ^ 2 = (1 : ℝ) / 4 := by
    have h1 := Complex.sq_norm w
    rw [hnorm, Complex.normSq_apply] at h1
    nlinarith
  have hre_lt : |2 * w.re| < 1 := by
    rw [abs_lt]
    have h2 : (2 * w.re) ^ 2 < 1 := by nlinarith
    constructor <;> nlinarith
  have hre_bounds : -1 < 2 * w.re ∧ 2 * w.re < 1 := abs_lt.mp hre_lt
  let θ := Real.arccos (2 * w.re)
  refine ⟨θ, ⟨Real.arccos_pos.mpr hre_bounds.2, Real.arccos_lt_pi.mpr hre_bounds.1⟩, ?_⟩
  apply Complex.ext
  · rw [(halfCircle_re_im θ).1, Real.cos_arccos hre_bounds.1.le hre_bounds.2.le]
    ring
  · rw [(halfCircle_re_im θ).2, Real.sin_arccos]
    have h1 : 1 - (2 * w.re) ^ 2 = (2 * w.im) ^ 2 := by nlinarith
    rw [h1, Real.sqrt_sq (by linarith)]
    ring

private lemma lawInf_bdryZero_eq_zero : lawInf bdryZero = 0 := by
  have hsub : bdryZero ⊆
      {ω | ω ∈ goodSet ∧ revSeries ω ((1 / 2 : ℝ) : ℂ) = 0} ∪
      ({ω | ω ∈ goodSet ∧ revSeries ω ((-1 / 2 : ℝ) : ℂ) = 0} ∪
      {ω | ω ∈ goodSet ∧ ∃ θ ∈ Ioo (0 : ℝ) Real.pi, revSeries ω (halfCircle θ) = 0}) := by
    rintro ω ⟨hgood, w, hnorm, hzero⟩
    rcases lt_trichotomy w.im 0 with him_neg | him_zero | him_pos
    · right; right
      refine ⟨hgood, ?_⟩
      have hconj_norm : ‖(starRingEnd ℂ) w‖ = (1 : ℝ) / 2 := by simpa using hnorm
      have hconj_im : 0 < ((starRingEnd ℂ) w).im := by simp; linarith
      obtain ⟨θ, hθ, hθeq⟩ := exists_halfCircle_of_norm_eq_half_im_pos hconj_norm hconj_im
      refine ⟨θ, hθ, ?_⟩
      have hw_ball : w ∈ closedBall (0 : ℂ) ((5 : ℝ) / 8) := by
        rw [mem_closedBall, dist_zero_right, hnorm]; norm_num
      rw [hθeq, revSeries_conj hgood hw_ball, hzero, map_zero]
    · have hsq : w.re ^ 2 = (1 : ℝ) / 4 := by
        have h1 := Complex.sq_norm w
        rw [hnorm, Complex.normSq_apply, him_zero] at h1
        nlinarith
      have hre : w.re = 1 / 2 ∨ w.re = -1 / 2 := by
        have hfac : (w.re - 1 / 2) * (w.re + 1 / 2) = 0 := by linarith
        rcases mul_eq_zero.mp hfac with h1 | h2
        · left; linarith
        · right; linarith
      rcases hre with hr | hr
      · left
        have hw : w = ((1 / 2 : ℝ) : ℂ) := Complex.ext (by simp [hr]) (by simp [him_zero])
        exact ⟨hgood, hw ▸ hzero⟩
      · right; left
        have hw : w = ((-1 / 2 : ℝ) : ℂ) := Complex.ext (by simp [hr]) (by simp [him_zero])
        exact ⟨hgood, hw ▸ hzero⟩
    · right; right
      obtain ⟨θ, hθ, hθeq⟩ := exists_halfCircle_of_norm_eq_half_im_pos hnorm him_pos
      exact ⟨hgood, θ, hθ, hθeq.symm ▸ hzero⟩
  refine measure_mono_null hsub (measure_union_null
    (lawInf_realBdryZero_eq_zero (1 / 2) (Or.inl rfl))
    (measure_union_null
      (lawInf_realBdryZero_eq_zero (-1 / 2) (Or.inr rfl))
      lawInf_nonrealBdryZero_eq_zero))

/-! ### Part 6: Almost sure eventual equality of root-free events and dominated convergence -/

private lemma eventually_revRootFree_of_limitRootFree {ω : ℕ → ℝ}
    (hgood : ω ∈ goodSet) (hnbdry : ω ∉ bdryZero) (hlim : limitRootFree ω) :
    ∀ᶠ n in atTop, revRootFree n ω := by
  obtain ⟨M, hM⟩ := mem_iUnion.mp hgood
  have hne : ∀ w ∈ closedBall (0 : ℂ) ((1 : ℝ) / 2), revSeries ω w ≠ 0 := by
    intro w hw
    rw [mem_closedBall, dist_zero_right] at hw
    rcases lt_or_eq_of_le hw with hlt | heq
    · exact hlim w hlt
    · intro h0
      exact hnbdry ⟨hgood, w, heq, h0⟩
  have hcont : ContinuousOn (fun w => ‖revSeries ω w‖) (closedBall (0 : ℂ) ((1 : ℝ) / 2)) :=
    ((continuousOn_revSeries hgood).mono (closedBall_subset_closedBall (by norm_num))).norm
  obtain ⟨w₀, hw₀_mem, hw₀_min⟩ :=
    (isCompact_closedBall (0 : ℂ) ((1 : ℝ) / 2)).exists_isMinOn
      ⟨0, mem_closedBall_self (by norm_num)⟩ hcont
  set δ : ℝ := ‖revSeries ω w₀‖
  have hδ : 0 < δ := norm_pos_iff.mpr (hne w₀ hw₀_mem)
  have hunif : TendstoUniformlyOn (fun n w => revPoly n ω w) (revSeries ω) atTop
      (closedBall (0 : ℂ) ((1 : ℝ) / 2)) :=
    (tendstoUniformlyOn_revPoly hM).mono (closedBall_subset_closedBall (by norm_num))
  rw [Metric.tendstoUniformlyOn_iff] at hunif
  filter_upwards [hunif δ hδ] with n hn w hw hzero
  have hw_cl : w ∈ closedBall (0 : ℂ) ((1 : ℝ) / 2) := by
    rw [mem_closedBall, dist_zero_right]; exact hw.le
  have hdist : ‖revSeries ω w - revPoly n ω w‖ < δ := by
    simpa [dist_eq_norm] using hn w hw_cl
  rw [hzero, sub_zero] at hdist
  have hmin : δ ≤ ‖revSeries ω w‖ := hw₀_min hw_cl
  linarith

private lemma eventually_not_revRootFree_of_not_limitRootFree {ω : ℕ → ℝ}
    (hgood : ω ∈ goodSet) (hnlim : ¬ limitRootFree ω) :
    ∀ᶠ n in atTop, ¬ revRootFree n ω := by
  obtain ⟨M, hM⟩ := mem_iUnion.mp hgood
  unfold limitRootFree at hnlim
  push Not at hnlim
  obtain ⟨w₀, hw₀_lt, hw₀_zero⟩ := hnlim
  have han : AnalyticOnNhd ℂ (revSeries ω) (ball (0 : ℂ) ((5 : ℝ) / 8)) :=
    analyticOnNhd_revSeries hgood
  have hconn : IsPreconnected (ball (0 : ℂ) ((5 : ℝ) / 8)) :=
    (convex_ball (0 : ℂ) ((5 : ℝ) / 8)).isPreconnected
  have hw₀_in : w₀ ∈ ball (0 : ℂ) ((5 : ℝ) / 8) := by
    rw [mem_ball, dist_zero_right]; linarith
  have h0_in : (0 : ℂ) ∈ ball (0 : ℂ) ((5 : ℝ) / 8) := mem_ball_self (by norm_num)
  have hrev0 : revSeries ω 0 = 1 := by simp [revSeries]
  have hisol : ∀ᶠ w in 𝓝[≠] w₀, revSeries ω w ≠ 0 := by
    rcases han.eqOn_zero_or_eventually_ne_zero_of_preconnected hconn with hzero_all | hne
    · have := hzero_all h0_in
      rw [hrev0] at this
      exact absurd this one_ne_zero
    · filter_upwards [mem_codiscreteWithin_iff_forall_mem_nhdsNE.mp hne w₀ hw₀_in,
        nhdsWithin_le_nhds (isOpen_ball.mem_nhds hw₀_in)] with w hw1 hw2
      rcases hw1 with hne' | hnot
      · exact hne'
      · exact absurd hw2 hnot
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hisol
  obtain ⟨ρ₁, hρ₁_pos, hρ₁⟩ := hisol
  set ρ : ℝ := min (ρ₁ / 2) (((1 : ℝ) / 2 - ‖w₀‖) / 2)
  have hρ_pos : 0 < ρ := lt_min (by linarith) (by linarith)
  have hcl_sub : closedBall w₀ ρ ⊆ ball (0 : ℂ) ((1 : ℝ) / 2) := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    rw [mem_ball, dist_zero_right]
    have hρ_le : ρ ≤ ((1 : ℝ) / 2 - ‖w₀‖) / 2 := min_le_right _ _
    have htri : ‖w‖ ≤ ‖w - w₀‖ + ‖w₀‖ := by
      simpa using norm_add_le (w - w₀) w₀
    linarith
  have hne_sph : ∀ w ∈ sphere w₀ ρ, revSeries ω w ≠ 0 := by
    intro w hw
    rw [mem_sphere] at hw
    have hdist_lt : dist w w₀ < ρ₁ := by
      have : ρ ≤ ρ₁ / 2 := min_le_left _ _
      linarith
    have hne : w ≠ w₀ := by
      intro h; subst h; rw [dist_self] at hw; linarith
    exact hρ₁ hdist_lt hne
  have hsph_compact : IsCompact (sphere w₀ ρ) := isCompact_sphere w₀ ρ
  have hsph_ne : (sphere w₀ ρ).Nonempty := ⟨w₀ + (ρ : ℂ), by
    rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hρ_pos]⟩
  have hcont_sph : ContinuousOn (fun w => ‖revSeries ω w‖) (sphere w₀ ρ) := by
    have hsub58 : sphere w₀ ρ ⊆ closedBall (0 : ℂ) ((5 : ℝ) / 8) :=
      sphere_subset_closedBall.trans (hcl_sub.trans (ball_subset_closedBall.trans
        (closedBall_subset_closedBall (by norm_num))))
    exact ((continuousOn_revSeries hgood).mono hsub58).norm
  obtain ⟨ws, hws_mem, hws_min⟩ := hsph_compact.exists_isMinOn hsph_ne hcont_sph
  set m : ℝ := ‖revSeries ω ws‖
  have hm_pos : 0 < m := norm_pos_iff.mpr (hne_sph ws hws_mem)
  have hcl_sub58 : closedBall w₀ ρ ⊆ closedBall (0 : ℂ) ((5 : ℝ) / 8) :=
    hcl_sub.trans (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)))
  have hunif : TendstoUniformlyOn (fun n w => revPoly n ω w) (revSeries ω) atTop (closedBall w₀ ρ) :=
    (tendstoUniformlyOn_revPoly hM).mono hcl_sub58
  rw [Metric.tendstoUniformlyOn_iff] at hunif
  filter_upwards [hunif (m / 3) (by linarith)] with n hn hfree
  have hpoly_ne : ∀ w ∈ closedBall w₀ ρ, revPoly n ω w ≠ 0 :=
    fun w hw => hfree w (by simpa [mem_ball, dist_zero_right] using hcl_sub hw)
  have hpoly_diff : Differentiable ℂ (revPoly n ω) :=
    (differentiable_const 1).add (Differentiable.fun_sum fun j _ =>
      (differentiable_const _).mul (differentiable_pow (j + 1)))
  let g : ℂ → ℂ := fun w => (revPoly n ω w)⁻¹
  have hg_diff : DiffContOnCl ℂ g (ball w₀ ρ) := by
    have hdiff_cl : DifferentiableOn ℂ g (closedBall w₀ ρ) := fun w hw =>
      (hpoly_diff.differentiableAt.inv (hpoly_ne w hw)).differentiableWithinAt
    refine ⟨hdiff_cl.mono ball_subset_closedBall, ?_⟩
    rw [closure_ball w₀ hρ_pos.ne']
    exact hdiff_cl.continuousOn
  have hfront : ∀ w ∈ frontier (ball w₀ ρ), ‖g w‖ ≤ 3 / (2 * m) := by
    intro w hw
    have hw_sph : w ∈ sphere w₀ ρ := frontier_ball_subset_sphere hw
    have hw_cl : w ∈ closedBall w₀ ρ := sphere_subset_closedBall hw_sph
    have hdist : ‖revSeries ω w - revPoly n ω w‖ < m / 3 := by
      simpa [dist_eq_norm] using hn w hw_cl
    have hmin : m ≤ ‖revSeries ω w‖ := hws_min hw_sph
    have hrev_le : ‖revSeries ω w‖ ≤ ‖revSeries ω w - revPoly n ω w‖ + ‖revPoly n ω w‖ := by
      simpa using norm_add_le (revSeries ω w - revPoly n ω w) (revPoly n ω w)
    have hge : 2 * m / 3 < ‖revPoly n ω w‖ := by linarith
    have hge_pos : 0 < 2 * m / 3 := by positivity
    rw [show ‖g w‖ = ‖revPoly n ω w‖⁻¹ from norm_inv _]
    have hinv : ‖revPoly n ω w‖⁻¹ < (2 * m / 3)⁻¹ := inv_strictAnti₀ hge_pos hge
    have heq3 : (2 * m / 3)⁻¹ = 3 / (2 * m) := by field_simp [hm_pos.ne']
    linarith
  have hmax : ‖g w₀‖ ≤ 3 / (2 * m) :=
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hg_diff hfront
      (subset_closure (mem_ball_self hρ_pos))
  have hw0_dist : ‖revPoly n ω w₀‖ < m / 3 := by
    have h := hn w₀ (mem_closedBall_self hρ_pos.le)
    rw [hw₀_zero, dist_eq_norm, zero_sub, norm_neg] at h
    exact h
  have hw0_pos : 0 < ‖revPoly n ω w₀‖ :=
    norm_pos_iff.mpr (hpoly_ne w₀ (mem_closedBall_self hρ_pos.le))
  have hg0_gt : 3 / m < ‖g w₀‖ := by
    rw [show ‖g w₀‖ = ‖revPoly n ω w₀‖⁻¹ from norm_inv _]
    have hinv : (m / 3)⁻¹ < ‖revPoly n ω w₀‖⁻¹ := inv_strictAnti₀ hw0_pos hw0_dist
    have heq3 : (m / 3)⁻¹ = 3 / m := by field_simp [hm_pos.ne']
    linarith
  have hlt_contra : 3 / (2 * m) < 3 / m := by
    have : 0 < 3 / (2 * m) := by positivity
    have heq : 3 / m = 2 * (3 / (2 * m)) := by field_simp [hm_pos.ne']
    linarith
  linarith

private lemma measurableSet_good_limitRootFree :
    MeasurableSet {ω : ℕ → ℝ | ω ∈ goodSet ∧ limitRootFree ω} := by
  have hdiff : {ω : ℕ → ℝ | ω ∈ goodSet ∧ ¬ limitRootFree ω} =
      ⋃ M : ℕ, ⋃ k : ℕ, {ω : ℕ → ℝ | ω ∈ goodBox M ∧
        ∃ w ∈ closedBall (0 : ℂ) ((1 : ℝ) / 2 - 1 / (2 * ((k : ℝ) + 2))), revSeries ω w = 0} := by
    ext ω
    simp only [mem_ofPred_eq, limitRootFree, not_forall, not_not, mem_iUnion]
    constructor
    · rintro ⟨hgood, w, hw_lt, hzero⟩
      obtain ⟨M, hM⟩ := mem_iUnion.mp hgood
      have hpos : 0 < (1 : ℝ) / 2 - ‖w‖ := sub_pos.mpr hw_lt
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / (2 * ((1 : ℝ) / 2 - ‖w‖)))
      refine ⟨M, k, hM, w, ?_, hzero⟩
      rw [mem_closedBall, dist_zero_right]
      have hkpos : (0 : ℝ) < 2 * ((k : ℝ) + 2) := by positivity
      have h1 : 1 / (2 * ((1 : ℝ) / 2 - ‖w‖)) < (k : ℝ) + 2 := by linarith
      rw [div_lt_iff₀ (by linarith)] at h1
      have h2 : 1 / (2 * ((k : ℝ) + 2)) < (1 : ℝ) / 2 - ‖w‖ := by
        rw [div_lt_iff₀ hkpos]; linarith
      linarith
    · rintro ⟨M, k, hM, w, hw_cl, hzero⟩
      rw [mem_closedBall, dist_zero_right] at hw_cl
      have hkpos : (0 : ℝ) < 1 / (2 * ((k : ℝ) + 2)) := by positivity
      exact ⟨mem_iUnion.mpr ⟨M, hM⟩, w, by linarith, hzero⟩
  have hmeas_not : MeasurableSet {ω : ℕ → ℝ | ω ∈ goodSet ∧ ¬ limitRootFree ω} := by
    rw [hdiff]
    refine MeasurableSet.iUnion fun M => MeasurableSet.iUnion fun k => ?_
    have hr_le : (1 : ℝ) / 2 - 1 / (2 * ((k : ℝ) + 2)) ≤ (5 : ℝ) / 8 := by
      have : (0 : ℝ) < 1 / (2 * ((k : ℝ) + 2)) := by positivity
      linarith
    exact (isClosed_exists_zero_compact (isCompact_closedBall _ _) (isClosed_goodBox M)
      ((continuousOn_revSeries_joint M).mono
        (Set.prod_mono Subset.rfl (closedBall_subset_closedBall hr_le)))).measurableSet
  have heq : {ω : ℕ → ℝ | ω ∈ goodSet ∧ limitRootFree ω} =
      goodSet \ {ω : ℕ → ℝ | ω ∈ goodSet ∧ ¬ limitRootFree ω} := by
    ext ω; simp only [mem_ofPred_eq, Set.mem_sdiff, not_and, not_not]; tauto
  rw [heq]
  exact measurableSet_goodSet.diff hmeas_not

private lemma tendsto_probBound :
    ∃ L : ℝ, Tendsto OMA.S_mo_439380.probBound atTop (𝓝 L) := by
  let A : ℕ → Set (ℕ → ℝ) := fun n => {ω | revRootFree n ω}
  let Alim : Set (ℕ → ℝ) := {ω | ω ∈ goodSet ∧ limitRootFree ω}
  refine ⟨(lawInf Alim).toReal, ?_⟩
  let F : ℕ → (ℕ → ℝ) → ℝ := fun n => (A n).indicator (1 : (ℕ → ℝ) → ℝ)
  let G : (ℕ → ℝ) → ℝ := Alim.indicator (1 : (ℕ → ℝ) → ℝ)
  have hint_F : ∀ n, ∫ ω, F n ω ∂lawInf = OMA.S_mo_439380.probBound n := by
    intro n
    dsimp only [F, A]
    rw [probBound_eq_lawInf, integral_indicator_one (measurableSet_revRootFree n), Measure.real_def]
  have hint_G : ∫ ω, G ω ∂lawInf = (lawInf Alim).toReal := by
    dsimp only [G, Alim]
    rw [integral_indicator_one measurableSet_good_limitRootFree, Measure.real_def]
  have hF_meas : ∀ n, AEStronglyMeasurable (F n) lawInf := fun n =>
    (stronglyMeasurable_const.indicator (measurableSet_revRootFree n)).aestronglyMeasurable
  have hbound : ∀ n, ∀ᵐ ω ∂lawInf, ‖F n ω‖ ≤ (1 : ℝ) := fun n =>
    ae_of_all _ fun ω => by
      by_cases h : ω ∈ A n <;> simp [F, h]
  have hlim_ae : ∀ᵐ ω ∂lawInf, Tendsto (fun n => F n ω) atTop (𝓝 (G ω)) := by
    have hnbdry : ∀ᵐ ω ∂lawInf, ω ∉ bdryZero := by
      rw [ae_iff]; simpa using lawInf_bdryZero_eq_zero
    filter_upwards [ae_mem_goodSet, hnbdry] with ω hgood hnb
    by_cases hlim : limitRootFree ω
    · have hev := eventually_revRootFree_of_limitRootFree hgood hnb hlim
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with n hn
      simp [F, G, A, Alim, hn, hgood, hlim]
    · have hev := eventually_not_revRootFree_of_not_limitRootFree hgood hlim
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with n hn
      simp [F, G, A, Alim, hn, hlim]
  have hdct := tendsto_integral_of_dominated_convergence (fun _ : ℕ → ℝ => (1 : ℝ))
    hF_meas (integrable_const 1) hbound hlim_ae
  simpa only [hint_F, hint_G] using hdct

private lemma tendsto_normalCDF_upper :
    Tendsto (fun n : ℕ => OMA.S_mo_439380.normalCDF (Real.sqrt (3 / (1 - 1 / (4 : ℝ) ^ (n + 1)))))
      atTop (𝓝 (OMA.S_mo_439380.normalCDF (Real.sqrt 3))) := by
  let u : ℕ → ℝ := fun n => Real.sqrt (3 / (1 - 1 / (4 : ℝ) ^ (n + 1)))
  have hu_tendsto : Tendsto u atTop (𝓝 (Real.sqrt 3)) := by
    have hpow : Tendsto (fun n : ℕ => ((1 : ℝ) / 4) ^ (n + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    have hden : Tendsto (fun n : ℕ => 1 - 1 / (4 : ℝ) ^ (n + 1)) atTop (𝓝 1) := by
      have hEq : (fun n : ℕ => 1 - 1 / (4 : ℝ) ^ (n + 1)) =
          (fun n : ℕ => 1 - ((1 : ℝ) / 4) ^ (n + 1)) := by
        ext n; rw [one_div_pow]
      rw [hEq]
      simpa using tendsto_const_nhds.sub hpow
    have hdiv : Tendsto (fun n : ℕ => 3 / (1 - 1 / (4 : ℝ) ^ (n + 1))) atTop (𝓝 3) := by
      have h := (tendsto_const_nhds (x := (3 : ℝ))).div hden one_ne_zero
      simpa [Pi.div_def, div_one] using h
    exact (Real.continuous_sqrt.tendsto 3).comp hdiv
  have hu_anti : Antitone u := by
    intro m n hmn
    apply Real.sqrt_le_sqrt
    have hm_pos : 0 < 1 - 1 / (4 : ℝ) ^ (m + 1) := by
      have h4 : (1 : ℝ) < (4 : ℝ) ^ (m + 1) := one_lt_pow₀ (by norm_num : (1 : ℝ) < 4) (Nat.succ_ne_zero m)
      have hdiv : 1 / (4 : ℝ) ^ (m + 1) < 1 := (div_lt_one (by positivity)).mpr h4
      linarith
    have hpow_le : (4 : ℝ) ^ (m + 1) ≤ (4 : ℝ) ^ (n + 1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hmn 1)
    have hdiv_le : 1 / (4 : ℝ) ^ (n + 1) ≤ 1 / (4 : ℝ) ^ (m + 1) :=
      one_div_le_one_div_of_le (by positivity) hpow_le
    exact div_le_div_of_nonneg_left (by norm_num) hm_pos (by linarith)
  have hu_ge : ∀ n, Real.sqrt 3 ≤ u n := fun n =>
    le_of_tendsto hu_tendsto (Filter.eventually_atTop.mpr ⟨n, fun k hk => hu_anti hk⟩)
  have hinter : (⋂ n : ℕ, Iic (u n)) = Iic (Real.sqrt 3) := by
    ext x
    simp only [mem_iInter, mem_Iic]
    constructor
    · intro hx
      exact ge_of_tendsto hu_tendsto (Eventually.of_forall hx)
    · intro hx n
      exact le_trans hx (hu_ge n)
  have hmeas_tendsto :
      Tendsto (fun n : ℕ => stdGauss (Iic (u n))) atTop (𝓝 (stdGauss (Iic (Real.sqrt 3)))) := by
    rw [← hinter]
    exact tendsto_measure_iInter_atTop (fun n => measurableSet_Iic.nullMeasurableSet)
      (fun m n hmn => Iic_subset_Iic.mpr (hu_anti hmn))
      ⟨0, measure_ne_top stdGauss _⟩
  exact (ENNReal.continuousAt_toReal (measure_ne_top stdGauss _)).tendsto.comp hmeas_tendsto

end Mo439380Proof

theorem OMA.solution : type_of% @OMA.S_mo_439380.main := by
  refine ⟨fun n hn => ⟨Mo439380Proof.probBound_lower n, Mo439380Proof.probBound_upper n hn⟩, ?_⟩
  obtain ⟨L, hL⟩ := Mo439380Proof.tendsto_probBound
  refine ⟨L, hL, ?_, ?_⟩
  · have hlow_lim : Filter.Tendsto
        (fun n : ℕ => 1 - Real.sqrt (2 / Real.pi) * (1 - 1 / (2 : ℝ) ^ n))
        Filter.atTop (nhds (1 - Real.sqrt (2 / Real.pi))) := by
      have hpow : Filter.Tendsto (fun n : ℕ => ((1 : ℝ) / 2) ^ n) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
      have hEq : (fun n : ℕ => 1 - Real.sqrt (2 / Real.pi) * (1 - 1 / (2 : ℝ) ^ n)) =
          (fun n : ℕ => 1 - Real.sqrt (2 / Real.pi) * (1 - ((1 : ℝ) / 2) ^ n)) := by
        ext n; rw [one_div_pow]
      rw [hEq]
      have hsub1 : Filter.Tendsto (fun n : ℕ => 1 - ((1 : ℝ) / 2) ^ n) Filter.atTop (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hpow
      have hmul : Filter.Tendsto (fun n : ℕ => Real.sqrt (2 / Real.pi) * (1 - ((1 : ℝ) / 2) ^ n))
          Filter.atTop (nhds (Real.sqrt (2 / Real.pi))) := by
        simpa using (tendsto_const_nhds (x := Real.sqrt (2 / Real.pi))).mul hsub1
      exact (tendsto_const_nhds (x := (1 : ℝ))).sub hmul
    exact le_of_tendsto_of_tendsto hlow_lim hL
      (Filter.Eventually.of_forall fun n => Mo439380Proof.probBound_lower n)
  · have hL_shift : Filter.Tendsto (fun n : ℕ => OMA.S_mo_439380.probBound (n + 1))
        Filter.atTop (nhds L) :=
      hL.comp (Filter.tendsto_add_atTop_nat 1)
    exact le_of_tendsto_of_tendsto hL_shift Mo439380Proof.tendsto_normalCDF_upper
      (Filter.Eventually.of_forall fun n =>
        Mo439380Proof.probBound_upper (n + 1) (Nat.succ_pos n))
