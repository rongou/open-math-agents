import OMAStatements.S_mo_207228
import Mathlib
-- Credit: @pankajarm

open ProbabilityTheory MeasureTheory Set Filter
open scoped NNReal Topology ENNReal

namespace OMA.P207228

theorem part1 {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (c : ℝ) (t : ℝ≥0) :
    ∀ (h : ℝ≥0) (n : ℕ) (p : ℕ → ℝ≥0), p 0 = t → p n = t + h → ∀ ω,
      (∑ i ∈ Finset.range n, deriv (id : ℝ → ℝ) (OMA.S_mo_207228.X B c (p i) ω) *
        (OMA.S_mo_207228.X B c (p (i+1)) ω - OMA.S_mo_207228.X B c (p i) ω)) =
        OMA.S_mo_207228.X B c (t+h) ω - OMA.S_mo_207228.X B c t ω := by
  intro h n p h0 hn ω
  simp only [deriv_id, one_mul]
  rw [Finset.sum_range_sub (fun i => OMA.S_mo_207228.X B c (p i) ω), h0, hn]

lemma integral_exp_neg : ∫ s : ℝ in Ioi 0, Real.exp (-s) = 1 := integral_exp_neg_Ioi_zero

lemma integrableOn_exp_neg : IntegrableOn (fun s : ℝ => Real.exp (-s)) (Ioi 0) := by
  have := Real.GammaIntegral_convergent (s := 1) one_pos
  refine this.congr_fun (fun s _ => ?_) measurableSet_Ioi
  simp

lemma integrableOn_mul_exp_neg : IntegrableOn (fun s : ℝ => Real.exp (-s) * s) (Ioi 0) := by
  have := Real.GammaIntegral_convergent (s := 2) two_pos
  refine this.congr_fun (fun s _ => ?_) measurableSet_Ioi
  norm_num

lemma integral_mul_exp_neg : ∫ s : ℝ in Ioi 0, Real.exp (-s) * s = 1 := by
  have := Real.Gamma_eq_integral (s := 2) two_pos
  rw [Real.Gamma_two] at this
  rw [this]
  refine setIntegral_congr_fun measurableSet_Ioi (fun s _ => ?_)
  norm_num

lemma abs_integral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (u : ℝ≥0) :
    ∫ ω, |B u ω| ∂P ≤ 1 + u := by
  have hmem : MemLp (B u) 2 P := (hB.isGaussianProcess.hasGaussianLaw_eval u).memLp_two
  have hint : Integrable (fun ω => B u ω ^ 2) P := hmem.integrable_sq
  have hvar : Var[B u; P] = u := by
    rw [(hB.hasLaw_eval u).variance_eq, variance_id_gaussianReal]
  rw [variance_of_integral_eq_zero (hB.aemeasurable u) (hB.integral_eval u)] at hvar
  have h2 : ∫ ω, B u ω ^ 2 ∂P = u := by
    exact hvar
  calc ∫ ω, |B u ω| ∂P ≤ ∫ ω, (1 + B u ω ^ 2) ∂P := by
        refine integral_mono (hB.integrable_eval u).abs ((integrable_const 1).add hint) ?_
        intro ω
        nlinarith [abs_nonneg (B u ω), sq_abs (B u ω)]
    _ = 1 + u := by
        rw [integral_add (integrable_const 1) hint, h2]
        simp


open OMA.S_mo_207228 in
theorem part3 {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (c : ℝ) (t : ℝ≥0)
    (F : Filtration ℝ≥0 m) (hmart : Martingale B F P) (hmeas : Measurable (Function.uncurry B)) :
      Integrable (payoff B c t) P ∧ P[payoff B c t | F t] =ᵐ[P] X B c t ∧
      ∀ h : ℝ≥0, 0 < h → P[quotient B c t h | F t] =ᵐ[P] fun _ => c := by
  set ν : Measure ℝ := volume.restrict (Ioi 0) with hν
  let f : Ω × ℝ → ℝ := fun p => Real.exp (-p.2) * B (t + p.2.toNNReal) p.1
  have hfm : Measurable f := by
    refine (Real.measurable_exp.comp measurable_snd.neg).mul ?_
    have : Measurable (fun p : Ω × ℝ => ((t + p.2.toNNReal), p.1)) :=
      (measurable_const.add (measurable_real_toNNReal.comp measurable_snd)).prodMk measurable_fst
    exact hmeas.comp this
  have hfint : Integrable f (P.prod ν) := by
    rw [integrable_prod_iff' hfm.aestronglyMeasurable]
    constructor
    · exact ae_of_all _ (fun s => (hmart.integrable (t + s.toNNReal)).const_mul (Real.exp (-s)))
    · have hb : Integrable (fun s : ℝ => Real.exp (-s) * (1 + t) + Real.exp (-s) * s) ν :=
        (integrableOn_exp_neg.mul_const _).add integrableOn_mul_exp_neg
      refine hb.mono' ?_ ?_
      · exact (hfm.norm.stronglyMeasurable.integral_prod_left' (μ := P)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        have hs' : (0:ℝ) ≤ s := le_of_lt hs
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
        simp only [f, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        rw [integral_const_mul]
        have h1 := abs_integral_le hB (t + s.toNNReal)
        have h2 : ((t + s.toNNReal : ℝ≥0) : ℝ) = t + s := by
          rw [NNReal.coe_add, Real.coe_toNNReal _ hs']
        rw [h2] at h1
        have := Real.exp_pos (-s)
        nlinarith
  -- payoff is a.e. G + c t
  let G : Ω → ℝ := fun ω => ∫ s, f (ω, s) ∂ν
  have hGint : Integrable G P := hfint.integral_prod_left
  have hpay : payoff B c t =ᵐ[P] fun ω => G ω + c * t := by
    filter_upwards [hfint.prod_right_ae] with ω hω
    simp only [payoff, X, G]
    have hH : Integrable (fun s : ℝ => c * t * Real.exp (-s) + c * (Real.exp (-s) * s - Real.exp (-s))) ν :=
      (integrableOn_exp_neg.const_mul _).add ((integrableOn_mul_exp_neg.sub integrableOn_exp_neg).const_mul _)
    have hcongr : ∫ s in Ioi 0, Real.exp (-s) * (B (t + s.toNNReal) ω + c * ↑(t + s.toNNReal) - c) =
        ∫ s, (f (ω, s) + (c * t * Real.exp (-s) + c * (Real.exp (-s) * s - Real.exp (-s)))) ∂ν := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun s hs => ?_)
      have hs' : (0:ℝ) ≤ s := le_of_lt hs
      simp only [f]
      rw [NNReal.coe_add, Real.coe_toNNReal _ hs']
      ring
    rw [hcongr, integral_add hω hH, integral_add (f := fun s => c * t * Real.exp (-s))
      (g := fun s => c * (Real.exp (-s) * s - Real.exp (-s))) (integrableOn_exp_neg.const_mul _)
      ((integrableOn_mul_exp_neg.sub integrableOn_exp_neg).const_mul _), integral_const_mul,
      integral_const_mul, integral_sub integrableOn_mul_exp_neg integrableOn_exp_neg,
      integral_mul_exp_neg, integral_exp_neg]
    ring
  have hpayint : Integrable (payoff B c t) P := (hGint.add (integrable_const _)).congr hpay.symm
  have hBt : StronglyMeasurable[F t] (B t) := hmart.stronglyAdapted t
  -- condexp of G
  have hGcond : B t =ᵐ[P] P[G | F t] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq (F.le t) hGint
      (fun A _ _ => (hmart.integrable t).integrableOn) ?_ hBt.aestronglyMeasurable
    intro A hA _
    have hA' : MeasurableSet A := F.le t A hA
    have hfA : Integrable f ((P.restrict A).prod ν) := by
      have e : (P.restrict A).prod ν = (P.prod ν).restrict (A ×ˢ univ) := by
        rw [← Measure.prod_restrict, Measure.restrict_univ]
      rw [e]
      exact hfint.restrict
    have := integral_integral_swap (f := fun ω s => f (ω, s)) hfA
    simp only [G]
    rw [this]
    have hin : ∀ s, ∫ ω in A, f (ω, s) ∂P = Real.exp (-s) * ∫ ω in A, B t ω ∂P := by
      intro s
      simp only [f]
      rw [integral_const_mul, hmart.setIntegral_eq (le_self_add) hA]
    simp_rw [hin]
    rw [integral_mul_const, integral_exp_neg, one_mul]
  refine ⟨hpayint, ?_, ?_⟩
  · refine (condExp_congr_ae hpay).trans ?_
    have := condExp_add hGint (integrable_const (c * (t:ℝ))) (F t)
    refine this.trans ?_
    rw [condExp_const (F.le t)]
    filter_upwards [hGcond] with ω hω
    simp only [Pi.add_apply, X]
    rw [← hω]
  · intro h hh
    have hh' : (h:ℝ) ≠ 0 := by exact_mod_cast hh.ne'
    have hq : quotient B c t h = fun ω => (h:ℝ)⁻¹ * (B (t + h) ω - B t ω) + c := by
      funext ω
      simp only [quotient, X, NNReal.coe_add]
      field_simp
      ring
    rw [hq]
    have i1 : Integrable (fun ω => (h:ℝ)⁻¹ * (B (t + h) ω - B t ω)) P :=
      ((hmart.integrable _).sub (hmart.integrable _)).const_mul _
    refine (condExp_add i1 (integrable_const c) (F t)).trans ?_
    rw [condExp_const (F.le t)]
    have e1 : P[fun ω => (h:ℝ)⁻¹ * (B (t + h) ω - B t ω) | F t] =ᵐ[P]
        fun ω => (h:ℝ)⁻¹ * (P[B (t + h) | F t] ω - P[B t | F t] ω) := by
      have := condExp_smul (μ := P) ((h:ℝ)⁻¹) (B (t + h) - B t) (F t)
      have h2 := condExp_sub (hmart.integrable (t + h)) (hmart.integrable t) (F t) (μ := P)
      refine this.trans ?_
      filter_upwards [h2] with ω hω
      simp only [Pi.smul_apply, smul_eq_mul, hω, Pi.sub_apply]
    have e2 := hmart.condExp_ae_eq (le_self_add : t ≤ t + h)
    rw [condExp_of_stronglyMeasurable (F.le t) hBt (hmart.integrable t)] at e1
    filter_upwards [e1, e2] with ω h1 h2
    simp only [Pi.add_apply, h1, h2, sub_self, mul_zero, zero_add]

lemma gauss_pos : gaussianReal 0 1 {x : ℝ | 1 < |x|} ≠ 0 := by
  intro h0
  have h1 := gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero h0
  have h2 : Ioi (1:ℝ) ⊆ {x : ℝ | 1 < |x|} := fun x hx => by
    simp only [mem_ofPred_eq]; rw [mem_Ioi] at hx; rw [abs_of_pos (by linarith)]; exact hx
  have h3 := measure_mono_null h2 h1
  simp at h3

open OMA.S_mo_207228 in
theorem part2 {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (c : ℝ) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ a : ℝ, ¬ Tendsto (fun h => quotient B c t h ω) (𝓝[>] 0) (𝓝 a) := by
  let V : ℝ≥0 → Ω → ℝ := fun u ω => (u:ℝ) * (B (t + 1 / u) ω - B t ω)
  have hV : IsPreBrownianReal V P := (hB.toIsPreBrownianReal.shift t).inv
  let incr : ℕ → Ω → ℝ := fun i ω => V ((i + 1 : ℕ) : ℝ≥0) ω - V (i : ℝ≥0) ω
  have hind : iIndepFun incr P :=
    hV.hasIndepIncrements.nat (t := fun k : ℕ => (k : ℝ≥0)) Nat.mono_cast
  have hlaw : ∀ i, HasLaw (incr i) (gaussianReal 0 1) P := by
    intro i
    have := hV.hasLaw_sub ((i + 1 : ℕ) : ℝ≥0) (i : ℝ≥0)
    have e : nndist (((i + 1 : ℕ) : ℝ≥0) : ℝ) ((i : ℝ≥0) : ℝ) = 1 := by
      apply NNReal.eq
      rw [coe_nndist, Real.dist_eq]
      push_cast
      simp
    convert this using 2
    all_goals first | rfl | exact e.symm
  have hae : ∀ i, AEMeasurable (incr i) P := fun i => (hlaw i).aemeasurable
  let g : ℕ → Ω → ℝ := fun i => (hae i).mk (incr i)
  have hgm : ∀ i, Measurable (g i) := fun i => (hae i).measurable_mk
  have hgeq : ∀ i, incr i =ᵐ[P] g i := fun i => (hae i).ae_eq_mk
  have hind' : iIndepFun g P := (iIndepFun_congr hgeq).1 hind
  let A : Set ℝ := {x : ℝ | 1 < |x|}
  have hA : MeasurableSet A := measurableSet_lt measurable_const measurable_abs
  let s : ℕ → Set Ω := fun i => g i ⁻¹' A
  have hs : ∀ i, MeasurableSet (s i) := fun i => hgm i hA
  have hsind : iIndepSet s P := by
    rw [iIndepSet_iff_meas_biInter hs]
    intro S
    exact hind'.measure_inter_preimage_eq_mul S (sets := fun _ => A) (fun _ _ => hA)
  have hPs : ∀ i, P (s i) = gaussianReal 0 1 A := by
    intro i
    have e : P (s i) = P (incr i ⁻¹' A) := by
      refine measure_congr ?_
      filter_upwards [hgeq i] with ω hω
      show (ω ∈ g i ⁻¹' A) = (ω ∈ incr i ⁻¹' A)
      simp only [mem_preimage, hω]
    rw [e, ← (hlaw i).map_eq, Measure.map_apply₀ (hlaw i).aemeasurable hA.nullMeasurableSet]
  have hsum : (∑' i, P (s i)) = ∞ := by
    simp_rw [hPs]
    exact ENNReal.tsum_const_eq_top_of_ne_zero gauss_pos
  have hlim := measure_limsup_eq_one hs hsind hsum
  have hlimae : ∀ᵐ ω ∂P, ω ∈ limsup s atTop := by
    have hm : MeasurableSet (limsup s atTop) := MeasurableSet.measurableSet_limsup hs
    rw [ae_iff, ← compl_def, measure_compl hm (measure_ne_top _ _), hlim, measure_univ, tsub_self]
  have hall : ∀ᵐ ω ∂P, ∀ i, incr i ω = g i ω := ae_all_iff.2 hgeq
  filter_upwards [hlimae, hall] with ω hω hω2 a ha
  have hfreq : ∃ᶠ i in atTop, 1 < |incr i ω| := by
    rw [mem_limsup_iff_frequently_mem] at hω
    refine hω.mono (fun i hi => ?_)
    simp only [s, A, mem_preimage, mem_ofPred_eq] at hi
    rw [hω2 i]; exact hi
  have hseq : Tendsto (fun k : ℕ => (1 / ((k : ℝ≥0) + 1))) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
    exact Eventually.of_forall (fun k => by simp)
  have h1 := ha.comp hseq
  have hident : ∀ k : ℕ, (fun h => quotient B c t h ω) (1 / ((k : ℝ≥0) + 1)) =
      V ((k + 1 : ℕ) : ℝ≥0) ω + c := by
    intro k
    simp only [quotient, X, V]
    have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    simp only [one_div]
    field_simp
    ring
  have h2 : Tendsto (fun k : ℕ => V ((k + 1 : ℕ) : ℝ≥0) ω) atTop (𝓝 (a - c)) := by
    have := h1.sub_const c
    refine this.congr (fun k => ?_)
    simp only [Function.comp_apply]
    rw [show quotient B c t (1 / ((k : ℝ≥0) + 1)) ω = V ((k + 1 : ℕ) : ℝ≥0) ω + c from hident k]
    ring
  have h3 : Tendsto (fun k : ℕ => V (k : ℝ≥0) ω) atTop (𝓝 (a - c)) :=
    (tendsto_add_atTop_iff_nat 1).1 h2
  have h4 : Tendsto (fun k => incr k ω) atTop (𝓝 0) := by
    have := h2.sub h3
    rw [sub_self] at this
    exact this
  have h5 : ∀ᶠ k in atTop, |incr k ω| < 1 := by
    have := (h4.abs)
    rw [abs_zero] at this
    exact this.eventually (gt_mem_nhds one_pos)
  obtain ⟨k, hk1, hk2⟩ := (hfreq.and_eventually h5).exists
  linarith

open OMA.S_mo_207228 in
theorem solution' : type_of% @OMA.S_mo_207228.main := by
  intro Ω m P _ B hb c t
  exact ⟨part1 B c t, part2 P B hb c t, fun F hmart hmeas => part3 P B hb c t F hmart hmeas⟩

end OMA.P207228

theorem OMA.solution : type_of% @OMA.S_mo_207228.main := OMA.P207228.solution'

