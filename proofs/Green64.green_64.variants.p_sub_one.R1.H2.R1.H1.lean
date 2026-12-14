import OMAReductions.R_Green64_green_64_variants_p_sub_one_R1_H2_R1

/-!
Prime number theorem in arithmetic progressions via Fourier smoothing of the
boundary values of `ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux`,
yielding the asymptotic dyadic prime-count inequality between primes `≡ 3 (mod 4)`
and primes `≡ 7 (mod 12)`.
-/

namespace OMA.P_Green64_green_64_variants_p_sub_one_R1_H2_R1_H1

open Filter MeasureTheory Set Real FourierTransform Asymptotics
open Complex hiding log exp sqrt
open scoped Topology ContDiff FourierTransform Chebyshev ArithmeticFunction.vonMangoldt
open scoped ComplexConjugate Convolution SchwartzMap

noncomputable section

private def psiAP {q : ℕ} (a : ZMod q) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt.residueClass a n

private def thetaAP {q : ℕ} (a : ZMod q) (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ n.Prime ∧ (n : ZMod q) = a), log p

private theorem psiAP_nonneg {q : ℕ} (a : ZMod q) (x : ℝ) : 0 ≤ psiAP a x :=
  Finset.sum_nonneg fun n _ ↦ ArithmeticFunction.vonMangoldt.residueClass_nonneg a n

private theorem psiAP_le_psi {q : ℕ} (a : ZMod q) (x : ℝ) : psiAP a x ≤ ψ x :=
  Finset.sum_le_sum fun n _ ↦ ArithmeticFunction.vonMangoldt.residueClass_le a n

private theorem psiAP_mono {q : ℕ} (a : ZMod q) : Monotone (psiAP a) := by
  intro x y hxy
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc_right (Nat.floor_mono hxy))
    (fun n _ _ ↦ ArithmeticFunction.vonMangoldt.residueClass_nonneg a n)

private theorem psiAP_le_const_mul_self {q : ℕ} (a : ZMod q) {x : ℝ} (hx : 0 ≤ x) :
    psiAP a x ≤ (log 4 + 4) * x :=
  (psiAP_le_psi a x).trans (Chebyshev.psi_le_const_mul_self hx)

private theorem thetaAP_eq_sum_ite {q : ℕ} (a : ZMod q) (x : ℝ) :
    thetaAP a x =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        if n.Prime then ArithmeticFunction.vonMangoldt.residueClass a n else 0 := by
  rw [thetaAP, Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases hp : n.Prime
  · by_cases ha : (n : ZMod q) = a
    · simp only [hp, ha, and_self, ↓reduceIte, ArithmeticFunction.vonMangoldt.residueClass,
        Set.indicator_of_mem (show n ∈ {m : ℕ | (m : ZMod q) = a} from ha),
        ArithmeticFunction.vonMangoldt_apply_prime hp]
    · simp only [hp, ha, and_false, ↓reduceIte, ArithmeticFunction.vonMangoldt.residueClass,
        Set.indicator_of_notMem (show n ∉ {m : ℕ | (m : ZMod q) = a} from ha)]
  · simp [hp]

private theorem theta_eq_sum_ite (x : ℝ) :
    θ x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, if n.Prime then Λ n else 0 := by
  change (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, log p) = _
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases hp : n.Prime
  · simp [hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
  · simp [hp]

private theorem thetaAP_le_psiAP {q : ℕ} (a : ZMod q) (x : ℝ) : thetaAP a x ≤ psiAP a x := by
  rw [thetaAP_eq_sum_ite, psiAP]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact ArithmeticFunction.vonMangoldt.residueClass_nonneg a n

private theorem psiAP_sub_thetaAP_le {q : ℕ} (a : ZMod q) (x : ℝ) :
    psiAP a x - thetaAP a x ≤ ψ x - θ x := by
  rw [psiAP, thetaAP_eq_sum_ite, theta_eq_sum_ite]
  change (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt.residueClass a n) -
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        if n.Prime then ArithmeticFunction.vonMangoldt.residueClass a n else 0) ≤
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n) -
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, if n.Prime then Λ n else 0)
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  split_ifs
  · simp
  · simpa using ArithmeticFunction.vonMangoldt.residueClass_le a n

private def ratio {q : ℕ} (a : ZMod q) (x : ℝ) : ℝ := psiAP a (exp x) / exp x

private theorem ratio_measurable {q : ℕ} (a : ZMod q) : Measurable (ratio a) :=
  ((psiAP_mono a).measurable.comp continuous_exp.measurable).div continuous_exp.measurable

private theorem ratio_nonneg {q : ℕ} (a : ZMod q) (x : ℝ) : 0 ≤ ratio a x :=
  div_nonneg (psiAP_nonneg a _) (exp_nonneg _)

private theorem ratio_le {q : ℕ} (a : ZMod q) (x : ℝ) : ratio a x ≤ log 4 + 4 :=
  (div_le_iff₀ (exp_pos x)).2 (psiAP_le_const_mul_self a (exp_nonneg x))

private def err {q : ℕ} (a : ZMod q) : ℝ → ℝ :=
  (Ioi 0).indicator (fun x ↦ ratio a x - (q.totient : ℝ)⁻¹)

private theorem err_measurable {q : ℕ} (a : ZMod q) : Measurable (err a) :=
  ((ratio_measurable a).sub measurable_const).indicator measurableSet_Ioi

private theorem err_bound {q : ℕ} [NeZero q] (a : ZMod q) (x : ℝ) : ‖err a x‖ ≤ log 4 + 5 := by
  have hlog : 0 ≤ log 4 := log_nonneg (by norm_num)
  have hφ1 : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hφinv0 : 0 ≤ (q.totient : ℝ)⁻¹ := inv_nonneg.mpr (by linarith)
  have hφinv1 : (q.totient : ℝ)⁻¹ ≤ 1 := by
    rw [← one_div]
    exact (div_le_one (by linarith)).mpr hφ1
  by_cases hx : 0 < x
  · rw [err, indicator_of_mem (show x ∈ Ioi 0 from hx), Real.norm_eq_abs, abs_le]
    constructor <;> linarith [ratio_nonneg a x, ratio_le a x]
  · rw [err, indicator_of_notMem (show x ∉ Ioi 0 from hx), norm_zero]
    linarith

private def regular {q : ℕ} [NeZero q] (a : ZMod q) (s : ℂ) : ℂ :=
  ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux a s

private theorem regular_eq {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) {s : ℂ} (hs : 1 < s.re) :
    regular a s =
      LSeries (fun n ↦ (ArithmeticFunction.vonMangoldt.residueClass a n : ℂ)) s -
        (q.totient : ℂ)⁻¹ / (s - 1) := by
  rw [regular, ArithmeticFunction.vonMangoldt.eqOn_LFunctionResidueClassAux ha hs]

private def boundary {q : ℕ} [NeZero q] (a : ZMod q) (s : ℂ) : ℂ :=
  (regular a (s + 1) - (q.totient : ℂ)⁻¹) / (s + 1)

private theorem boundary_continuous {q : ℕ} [NeZero q] (a : ZMod q) :
    ContinuousOn (boundary a) {s | 0 ≤ s.re} := by
  have hc : ContinuousOn (regular a) {s | 1 ≤ s.re} :=
    ArithmeticFunction.vonMangoldt.continuousOn_LFunctionResidueClassAux a
  refine ((hc.comp (continuous_id.add continuous_const).continuousOn ?_).sub
    continuousOn_const).div (continuous_id.add continuous_const).continuousOn ?_
  · intro s hs
    simpa [add_re] using (show 0 ≤ s.re from hs)
  · intro s hs
    apply Complex.ne_zero_of_re_pos
    simp only [add_re, one_re]
    exact add_pos_of_nonneg_of_pos hs zero_lt_one

private theorem psiAP_mellin {q : ℕ} (a : ZMod q) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n ↦ (ArithmeticFunction.vonMangoldt.residueClass a n : ℂ)) s =
      s * ∫ x in Ioi (1 : ℝ), (psiAP a x : ℂ) * (x : ℂ) ^ (-(s + 1)) := by
  have hO : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt.residueClass a k)
      =O[atTop] fun n ↦ (n : ℝ) ^ (1 : ℝ) := by
    simp only [rpow_one]
    refine isBigO_iff.mpr ⟨log 4 + 4, .of_forall fun n ↦ ?_⟩
    have hn : (∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt.residueClass a k) =
        psiAP a (n : ℝ) := by
      simp [psiAP]
    rw [hn]
    simp only [Real.norm_of_nonneg (Nat.cast_nonneg n), Real.norm_of_nonneg (psiAP_nonneg a _)]
    exact psiAP_le_const_mul_self a (Nat.cast_nonneg n)
  simpa only [← Complex.ofReal_sum, psiAP] using
    LSeries_eq_mul_integral_of_nonneg (ArithmeticFunction.vonMangoldt.residueClass a) zero_le_one
      hs hO (ArithmeticFunction.vonMangoldt.residueClass_nonneg a)

private theorem laplace_eq {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) {s : ℂ} (hs : 0 < s.re) :
    (∫ t in Ioi (0 : ℝ), ((ratio a t - (q.totient : ℝ)⁻¹ : ℝ) : ℂ) * Complex.exp (-s * t)) =
      boundary a s := by
  have he := integrableOn_exp_mul_complex_Ioi (a := -s) (by simpa) 0
  have hr : IntegrableOn (fun t ↦ (ratio a t : ℂ) * Complex.exp (-s * t)) (Ioi 0) :=
    he.bdd_mul (Complex.continuous_ofReal.measurable.comp (ratio_measurable a)).aestronglyMeasurable
      (.of_forall fun t ↦ by
        simpa [Complex.norm_real, abs_of_nonneg (ratio_nonneg a t)] using ratio_le a t)
  have hsm : 1 < (s + 1).re := by simpa [add_re] using hs
  have hs0 := Complex.ne_zero_of_re_pos hs
  have hs1 := Complex.ne_zero_of_re_pos (zero_lt_one.trans hsm)
  have hφ : (q.totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have hM := psiAP_mellin a hsm
  rw [← Real.exp_zero, ← integral_comp_exp_Ioi] at hM
  have hrw (t : ℝ) :
      exp t • ((psiAP a (exp t) : ℂ) * (exp t : ℂ) ^ (-((s + 1) + 1))) =
        (ratio a t : ℂ) * Complex.exp (-s * t) := by
    have ht : (exp t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (exp_pos t).ne'
    rw [ratio, Complex.ofReal_div, real_smul, cpow_def_of_ne_zero ht,
      ← ofReal_log (exp_nonneg t), Real.log_exp]
    rw [ofReal_exp]
    have hex : (t : ℂ) * (-((s + 1) + 1)) = -s * t + -(t : ℂ) + -(t : ℂ) := by ring
    rw [hex, Complex.exp_add, Complex.exp_add, Complex.exp_neg]
    field_simp [Complex.exp_ne_zero]
  simp only [hrw] at hM
  push_cast
  simp_rw [sub_mul]
  rw [integral_sub hr (he.const_mul _), integral_const_mul,
    integral_exp_mul_complex_Ioi (a := -s) (by simpa),
    boundary, regular_eq ha hsm, add_sub_cancel_right]
  simp only [ofReal_zero, mul_zero, Complex.exp_zero, div_neg]
  rw [hM]
  field_simp
  ring

private def damp {q : ℕ} (a : ZMod q) (σ : ℝ) (x : ℝ) : ℂ :=
  (err a x : ℂ) * (exp (-σ * x) : ℝ)

private theorem damp_measurable {q : ℕ} (a : ZMod q) (σ : ℝ) : Measurable (damp a σ) :=
  (Complex.continuous_ofReal.measurable.comp (err_measurable a)).mul (by fun_prop)

private theorem damp_bound {q : ℕ} [NeZero q] (a : ZMod q) {σ : ℝ} (hσ : 0 ≤ σ) (x : ℝ) :
    ‖damp a σ x‖ ≤ log 4 + 5 := by
  by_cases hx : 0 < x
  · rw [damp, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (exp_nonneg _)]
    exact (mul_le_of_le_one_right (norm_nonneg _) (exp_le_one_iff.mpr (by
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hσ) hx.le))).trans (err_bound a x)
  · simp [damp, err, indicator_of_notMem (show x ∉ Ioi 0 from hx)]
    positivity

private theorem damp_integrable {q : ℕ} [NeZero q] (a : ZMod q) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (damp a σ) := by
  have hi := (integrable_indicator_iff measurableSet_Ioi).2
    ((integrableOn_exp_mul_Ioi (a := -σ) (neg_neg_of_pos hσ) 0).const_mul (log 4 + 5))
  refine hi.mono' (damp_measurable a σ).aestronglyMeasurable (.of_forall fun t ↦ ?_)
  by_cases ht : 0 < t
  · rw [indicator_of_mem (show t ∈ Ioi 0 from ht), damp, norm_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (exp_nonneg _)]
    exact mul_le_mul_of_nonneg_right (err_bound a t) (exp_nonneg _)
  · simp [damp, err, indicator_of_notMem (show t ∉ Ioi 0 from ht)]

private def phase (x y : ℝ) : ℂ := Complex.exp (↑(-2 * π * x * y) * I)

private theorem phase_norm (x y : ℝ) : ‖phase x y‖ = 1 := by
  simp [phase, Complex.norm_exp, mul_re]

private theorem fourier_integral (φ : ℝ → ℂ) (x : ℝ) :
    𝓕 φ x = ∫ y, phase y x * φ y := by
  simp only [phase, Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]

private theorem damp_fourier {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a)
    {σ : ℝ} (hσ : 0 < σ) (w : ℝ) :
    𝓕 (damp a σ) w = boundary a ((σ : ℂ) + (2 * π * w : ℝ) * I) := by
  have hp : 0 < ((σ : ℂ) + (2 * π * w : ℝ) * I).re := by simp [add_re, mul_re, hσ]
  rw [fourier_integral, ← laplace_eq ha hp, ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : 0 < t
  · simp only [damp, err, indicator_of_mem (show t ∈ Ioi 0 from ht), phase, ofReal_exp]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  · simp [damp, err, indicator_of_notMem (show t ∉ Ioi 0 from ht)]

private theorem smooth_decay {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a)
    {φ : ℝ → ℂ} (hφ : Continuous φ) (hcs : HasCompactSupport φ) (hft : Integrable (𝓕 φ))
    {α : ℝ} (hα : 0 < α) :
    Tendsto (fun x : ℝ ↦ ∫ y, (err a y : ℂ) * 𝓕 φ (α * (y - x))) atTop (𝓝 0) := by
  let G (σ w : ℝ) := boundary a ((σ : ℂ) + (2 * π * (α * w) : ℝ) * I)
  have hG : ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2) (Ici 0 ×ˢ univ) :=
    (boundary_continuous a).comp (by fun_prop) (by
      intro p hp
      simpa [G, add_re, mul_re] using (mem_prod.mp hp).1)
  have htop := (Real.zero_at_infty_fourier fun w ↦ G 0 w * φ w).comp
    ((tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hα)).mono_right atBot_le_cocompact)
  refine htop.congr fun x ↦ ?_
  have hr : ContinuousOn (fun σ ↦ ∫ w, phase w (-(α * x)) * (G σ w * φ w)) (Ici 0) := by
    apply continuousOn_integral_of_compact_support hcs.isCompact
    · exact (by unfold phase; fun_prop : Continuous fun p : ℝ × ℝ ↦
        phase p.2 (-(α * x))).continuousOn.mul (hG.mul (hφ.comp continuous_snd).continuousOn)
    · intro σ w _ hw
      simp [image_eq_zero_of_notMem_tsupport hw]
  have hi := (hft.comp_mul_left' hα.ne').comp_sub_right x
  have hl : Tendsto (fun σ : ℝ ↦ ∫ y, damp a σ y * 𝓕 φ (α * (y - x))) (𝓝[>] 0)
      (𝓝 (∫ y, (err a y : ℂ) * 𝓕 φ (α * (y - x)))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y ↦ (log 4 + 5) * ‖𝓕 φ (α * (y - x))‖)
      (.of_forall fun σ ↦ (damp_measurable a σ).aestronglyMeasurable.mul hi.1) ?_
      (hi.norm.const_mul _) (.of_forall fun y ↦ ?_)
    · refine eventually_nhdsWithin_of_forall fun σ (hσ : 0 < σ) ↦ .of_forall fun y ↦ ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (damp_bound a hσ.le y) (norm_nonneg _)
    · have hc : Continuous (fun σ ↦ damp a σ y * 𝓕 φ (α * (y - x))) := by unfold damp; fun_prop
      simpa [damp] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have heq {σ : ℝ} (hσ : 0 < σ) :
      (∫ y, damp a σ y * 𝓕 φ (α * (y - x))) =
        ∫ w, phase w (-(α * x)) * (G σ w * φ w) := by
    have hdi := damp_integrable a hσ
    have hφi : Integrable φ := hφ.integrable_of_hasCompactSupport hcs
    calc
      _ = ∫ y, ∫ w, phase w (α * (y - x)) * (damp a σ y * φ w) := by
        simp_rw [fourier_integral, ← integral_const_mul]
        congr with y
        congr with w
        ring
      _ = ∫ w, ∫ y, phase w (α * (y - x)) * (damp a σ y * φ w) := by
        apply integral_integral_swap
        exact (hdi.norm.mul_prod hφi.norm).mono'
          ((by unfold phase; fun_prop : Continuous fun p : ℝ × ℝ ↦
            phase p.2 (α * (p.1 - x))).aestronglyMeasurable.mul
              (hdi.1.comp_fst.mul hφi.1.comp_snd))
          (.of_forall fun ⟨y, w⟩ ↦ by simp [phase_norm])
      _ = _ := by
        congr with w
        have hp (y : ℝ) : phase w (α * (y - x)) = phase w (-(α * x)) * phase y (α * w) := by
          unfold phase
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
        dsimp only [G]
        rw [← damp_fourier ha hσ, fourier_integral, ← integral_mul_const, ← integral_const_mul]
        congr with y
        rw [hp]
        ring
  rw [Function.comp_apply, fourier_integral]
  exact (tendsto_nhds_unique_of_eventuallyEq hl
    ((hr 0 self_mem_Ici).tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self))
    (eventually_nhdsWithin_of_forall fun σ hσ ↦ heq hσ)).symm

private theorem smoothing_kernel :
    ∃ (φ : 𝓢(ℝ, ℂ)) (K : ℝ → ℝ), HasCompactSupport φ ∧ Integrable K ∧
      0 < (∫ u, K u) ∧ (∀ u, 0 ≤ K u) ∧ ∀ u, (𝓕 φ) u = (K u : ℂ) := by
  let bump : ContDiffBump (0 : ℝ) := default
  have hb : HasCompactSupport (ofRealCLM ∘ (bump : ℝ → ℝ)) :=
    bump.hasCompactSupport.comp_left rfl
  let b := hb.toSchwartzMap (ofRealCLM.contDiff.comp bump.contDiff)
  let neg := LinearIsometryEquiv.neg ℝ (E := ℝ)
  let c := SchwartzMap.postcompCLM (conjCLE : ℂ →L[ℝ] ℂ)
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ neg.toContinuousLinearEquiv b)
  have hc : HasCompactSupport (c : ℝ → ℂ) :=
    (hb.comp_homeomorph neg.toHomeomorph).comp_left (g := conjCLE) (by simp)
  let B := ContinuousLinearMap.mul ℂ ℂ
  let φ := SchwartzMap.convolution B b c
  have hcs : HasCompactSupport (φ : ℝ → ℂ) := by
    have h : (φ : ℝ → ℂ) = (b ⋆[B] c : ℝ → ℂ) :=
      funext (SchwartzMap.convolution_apply B b c)
    rw [h]
    exact hb.convolution B hc
  have hF (u : ℝ) : (𝓕 c) u = conj ((𝓕 b) u) := by
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, fourier_integral, fourier_integral,
      ← integral_conj, ← integral_neg_eq_self (fun w ↦ conj (phase w u * b w))]
    apply integral_congr_ae
    filter_upwards with w
    have hp : phase w u = conj (phase (-w) u) := by
      rw [phase, phase, ← Complex.exp_conj]
      congr 1
      simp [mul_assoc, conj_ofNat]
    change phase w u * conj (b (-w)) = conj (phase (-w) u * b (-w))
    rw [hp, map_mul]
  let K (u : ℝ) := ‖(𝓕 b) u‖ ^ 2
  have hK (u : ℝ) : (𝓕 φ) u = (K u : ℂ) := by
    rw [SchwartzMap.fourier_convolution]
    change (𝓕 b) u * (𝓕 c) u = (K u : ℂ)
    rw [hF, mul_conj, normSq_eq_norm_sq]
  have hi : Integrable K := by
    have eq : K = fun u ↦ ((𝓕 φ) u).re := funext fun u ↦ by rw [hK, ofReal_re]
    rw [eq]
    exact reCLM.integrable_comp (𝓕 φ).integrable
  have hb0 : (𝓕 b) 0 ≠ 0 := by
    rw [SchwartzMap.fourier_coe, fourier_integral]
    simp only [phase, mul_zero, ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
    change (∫ w, (bump w : ℂ)) ≠ 0
    rw [integral_complex_ofReal]
    exact ofReal_ne_zero.mpr (bump.integral_pos (μ := volume)).ne'
  exact ⟨φ, K, hcs, hi,
    integral_pos_of_integrable_nonneg_nonzero ((𝓕 b).continuous.norm.pow 2) hi
      (fun _ ↦ sq_nonneg _) (pow_ne_zero _ (norm_ne_zero_iff.2 hb0)),
    fun _ ↦ sq_nonneg _, hK⟩

private theorem rescaled_decay {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a)
    {φ : 𝓢(ℝ, ℂ)} (hcs : HasCompactSupport φ) {K : ℝ → ℝ} (hK : ∀ u, (𝓕 φ) u = (K u : ℂ))
    {α : ℝ} (hα : 0 < α) :
    Tendsto (fun x : ℝ ↦ ∫ u, err a (x + u / α) * K u) atTop (𝓝 0) := by
  have h := smooth_decay ha φ.continuous hcs (𝓕 φ).integrable hα
  refine tendsto_ofReal_iff.mp ?_
  simpa only [mul_zero, ofReal_zero] using (h.const_mul (α : ℂ)).congr fun x ↦ by
    rw [← integral_complex_ofReal]
    simp_rw [Complex.ofReal_mul, ← hK]
    let g (y : ℝ) := (err a y : ℂ) * (𝓕 φ) (α * (y - x))
    calc
      (α : ℂ) * (∫ y, g y) = ∫ u : ℝ, g (u / α + x) := by
        simpa only [abs_of_pos hα, real_smul, integral_add_right_eq_self] using
          (Measure.integral_comp_div (fun y ↦ g (y + x)) α).symm
      _ = _ := by
        congr with u
        have hu : α * (u / α + x - x) = u := by
          rw [add_sub_cancel_right, mul_div_cancel₀ _ hα.ne']
        change (err a (u / α + x) : ℂ) * (𝓕 φ) (α * (u / α + x - x)) = _
        rw [hu, add_comm (u / α) x]

private theorem kernel_tail_tendsto {K : ℝ → ℝ} (hi : Integrable K) :
    Tendsto (fun R : ℝ ↦ ∫ u in (Icc (-R) R)ᶜ, K u) atTop (𝓝 0) := by
  have himpty : (⋂ R : ℝ, (Icc (-R) R)ᶜ) = ∅ := by
    ext u
    simp only [mem_iInter, mem_compl_iff, mem_empty_iff_false]
    exact ⟨fun h ↦ h |u| ⟨neg_abs_le _, le_abs_self _⟩, False.elim⟩
  simpa only [himpty, setIntegral_empty] using tendsto_setIntegral_of_antitone
    (f := K) (s := fun R : ℝ ↦ (Icc (-R) R)ᶜ) (fun _ ↦ measurableSet_Icc.compl)
    (fun _ _ h ↦ compl_subset_compl.mpr (Icc_subset_Icc (neg_le_neg h) h))
    ⟨0, hi.integrableOn⟩

private theorem ratio_lower {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a)
    {ε : ℝ} (hε : 0 < ε) (hεc : ε < (q.totient : ℝ)⁻¹) :
    ∀ᶠ t : ℝ in atTop, (q.totient : ℝ)⁻¹ - ε ≤ ratio a t := by
  obtain ⟨φ, K, hcs, hi, hpos, hnonneg, hK⟩ := smoothing_kernel
  let c := (q.totient : ℝ)⁻¹
  let M := ∫ u, K u
  let C := log 4 + 5
  let d := log ((c - ε / 2) / (c - ε))
  have hden : 0 < c - ε := by dsimp [c]; linarith
  have hdiv : 1 < (c - ε / 2) / (c - ε) := (lt_div_iff₀ hden).2 (by linarith)
  have hd : 0 < d := log_pos hdiv
  have hde : exp d * (c - ε) = c - ε / 2 := by
    rw [show exp d = (c - ε / 2) / (c - ε) from exp_log (zero_lt_one.trans hdiv),
      div_mul_cancel₀ _ hden.ne']
  have hC : 0 < C + ε / 2 := by dsimp [C]; linarith [log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  have hδ : 0 < ε * M / (4 * (C + ε / 2)) := by positivity
  obtain ⟨R, hR, hsmall⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((kernel_tail_tendsto hi).eventually (gt_mem_nhds hδ))).exists
  let α := 2 * R / d
  have hα : 0 < α := by positivity
  have hdα : d / 2 * α = R := by dsimp [α]; field_simp
  have hlim := (rescaled_decay ha hcs hK hα).comp
    (tendsto_atTop_add_const_right _ (-d / 2) tendsto_id)
  filter_upwards [eventually_gt_atTop d,
    hlim.eventually (lt_mem_nhds (show -(ε * M / 4) < 0 from neg_neg_of_pos (by positivity)))]
    with t ht htend
  by_contra! hbad
  let z (u : ℝ) := t - d / 2 + u / α
  have hnear {u : ℝ} (hu : u ∈ Icc (-R) R) : err a (z u) ≤ -(ε / 2) := by
    have hL : -(d / 2) ≤ u / α := (le_div_iff₀ hα).2 (by rw [neg_mul, hdα]; exact hu.1)
    have hU : u / α ≤ d / 2 := (div_le_iff₀ hα).2 (by rw [hdα]; exact hu.2)
    have hz0 : 0 < z u := by dsimp [z]; linarith
    have hzt : z u ≤ t := by dsimp [z]; linarith
    have hzd : t - z u ≤ d := by dsimp [z]; linarith
    have hle : ratio a (z u) ≤ c - ε / 2 := calc
      _ ≤ psiAP a (exp t) / exp (z u) :=
        div_le_div_of_nonneg_right (psiAP_mono a (exp_le_exp.mpr hzt)) (exp_nonneg _)
      _ = ratio a t * exp (t - z u) := by
        rw [ratio, Real.exp_sub, div_mul_div_cancel₀ (exp_pos t).ne']
      _ ≤ (c - ε) * exp d := mul_le_mul hbad.le (exp_le_exp.mpr hzd) (exp_nonneg _) hden.le
      _ = _ := (mul_comm _ _).trans hde
    rw [err, indicator_of_mem (show z u ∈ Ioi 0 from hz0)]
    change ratio a (z u) - c ≤ -(ε / 2)
    linarith
  have hE : Integrable (fun u ↦ err a (z u) * K u) :=
    hi.bdd_mul ((err_measurable a).comp (by unfold z; fun_prop)).aestronglyMeasurable
      (.of_forall fun u ↦ err_bound a (z u))
  have hInt : Integrable (fun u ↦ (err a (z u) + ε / 2) * K u) := by
    simp_rw [add_mul]
    change Integrable ((fun u ↦ err a (z u) * K u) + fun u ↦ ε / 2 * K u)
    exact hE.add (hi.const_mul _)
  have hI : Integrable ((Icc (-R) R)ᶜ.indicator (fun u ↦ (C + ε / 2) * K u)) :=
    (integrable_indicator_iff measurableSet_Icc.compl).2 (hi.const_mul _).integrableOn
  have hle := integral_mono hInt hI fun u ↦ by
    by_cases hu : u ∈ Icc (-R) R
    · rw [indicator_of_notMem (show u ∉ (Icc (-R) R)ᶜ from not_not_intro hu)]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hnear hu]) (hnonneg u)
    · rw [indicator_of_mem (show u ∈ (Icc (-R) R)ᶜ from hu)]
      exact mul_le_mul_of_nonneg_right
        (add_le_add_left ((Real.le_norm_self _).trans (err_bound a (z u))) _) (hnonneg u)
  rw [integral_indicator measurableSet_Icc.compl, integral_const_mul] at hle
  simp_rw [add_mul] at hle
  rw [integral_add hE (hi.const_mul _), integral_const_mul] at hle
  have hsmall' := (lt_div_iff₀ (show 0 < 4 * (C + ε / 2) by positivity)).mp hsmall
  change -(ε * M / 4) < ∫ u, err a (t + -d / 2 + u / α) * K u at htend
  have heq : t + -d / 2 = t - d / 2 := by ring
  simp only [heq] at htend
  rw [← add_mul] at hle
  change (∫ u, err a (z u) * K u) + ε / 2 * M ≤ (C + ε / 2) * ∫ u in (Icc (-R) R)ᶜ, K u at hle
  nlinarith

private theorem ratio_upper {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ratio a t ≤ (q.totient : ℝ)⁻¹ + ε := by
  obtain ⟨φ, K, hcs, hi, hpos, hnonneg, hK⟩ := smoothing_kernel
  let c := (q.totient : ℝ)⁻¹
  have hc : 0 < c := inv_pos.mpr (Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q)))
  let M := ∫ u, K u
  let C := log 4 + 5
  let d := log ((c + ε) / (c + ε / 2))
  have hden : 0 < c + ε / 2 := by linarith
  have hdiv : 1 < (c + ε) / (c + ε / 2) := (lt_div_iff₀ hden).2 (by linarith)
  have hd : 0 < d := log_pos hdiv
  have hde : (c + ε) * exp (-d) = c + ε / 2 := by
    rw [Real.exp_neg, show exp d = (c + ε) / (c + ε / 2) from exp_log (zero_lt_one.trans hdiv)]
    have hnum : c + ε ≠ 0 := by linarith
    field_simp
  have hC : 0 < C + ε / 2 := by dsimp [C]; linarith [log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  have hδ : 0 < ε * M / (4 * (C + ε / 2)) := by positivity
  obtain ⟨R, hR, hsmall⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((kernel_tail_tendsto hi).eventually (gt_mem_nhds hδ))).exists
  let α := 2 * R / d
  have hα : 0 < α := by positivity
  have hdα : d / 2 * α = R := by dsimp [α]; field_simp
  have hlim := (rescaled_decay ha hcs hK hα).comp
    (tendsto_atTop_add_const_right _ (d / 2) tendsto_id)
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hlim.eventually (gt_mem_nhds (show 0 < ε * M / 4 by positivity))] with t ht htend
  by_contra! hbad
  let z (u : ℝ) := t + d / 2 + u / α
  have hnear {u : ℝ} (hu : u ∈ Icc (-R) R) : ε / 2 ≤ err a (z u) := by
    have hL : -(d / 2) ≤ u / α := (le_div_iff₀ hα).2 (by rw [neg_mul, hdα]; exact hu.1)
    have hU : u / α ≤ d / 2 := (div_le_iff₀ hα).2 (by rw [hdα]; exact hu.2)
    have hz0 : 0 < z u := by dsimp [z]; linarith
    have htz : t ≤ z u := by dsimp [z]; linarith
    have hzd : -d ≤ t - z u := by dsimp [z]; linarith
    have hge : c + ε / 2 ≤ ratio a (z u) := calc
      c + ε / 2 = (c + ε) * exp (-d) := hde.symm
      _ ≤ ratio a t * exp (t - z u) :=
        mul_le_mul hbad.le (exp_le_exp.mpr hzd) (exp_nonneg _) (ratio_nonneg a t)
      _ = psiAP a (exp t) / exp (z u) := by
        rw [ratio, Real.exp_sub, div_mul_div_cancel₀ (exp_pos t).ne']
      _ ≤ ratio a (z u) :=
        div_le_div_of_nonneg_right (psiAP_mono a (exp_le_exp.mpr htz)) (exp_nonneg _)
    rw [err, indicator_of_mem (show z u ∈ Ioi 0 from hz0)]
    change ε / 2 ≤ ratio a (z u) - c
    linarith
  have hE : Integrable (fun u ↦ err a (z u) * K u) :=
    hi.bdd_mul ((err_measurable a).comp (by unfold z; fun_prop)).aestronglyMeasurable
      (.of_forall fun u ↦ err_bound a (z u))
  have hInt : Integrable (fun u ↦ (ε / 2 - err a (z u)) * K u) := by
    simp_rw [sub_mul]
    change Integrable ((fun u ↦ ε / 2 * K u) - fun u ↦ err a (z u) * K u)
    exact (hi.const_mul _).sub hE
  have hI : Integrable ((Icc (-R) R)ᶜ.indicator (fun u ↦ (C + ε / 2) * K u)) :=
    (integrable_indicator_iff measurableSet_Icc.compl).2 (hi.const_mul _).integrableOn
  have hle := integral_mono hInt hI fun u ↦ by
    by_cases hu : u ∈ Icc (-R) R
    · rw [indicator_of_notMem (show u ∉ (Icc (-R) R)ᶜ from not_not_intro hu)]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hnear hu]) (hnonneg u)
    · rw [indicator_of_mem (show u ∈ (Icc (-R) R)ᶜ from hu)]
      have hneg : -err a (z u) ≤ C :=
        (neg_le_abs (err a (z u))).trans (by simpa [Real.norm_eq_abs] using err_bound a (z u))
      exact mul_le_mul_of_nonneg_right (by linarith) (hnonneg u)
  rw [integral_indicator measurableSet_Icc.compl, integral_const_mul] at hle
  simp_rw [sub_mul] at hle
  rw [integral_sub (hi.const_mul _) hE, integral_const_mul] at hle
  have hsmall' := (lt_div_iff₀ (show 0 < 4 * (C + ε / 2) by positivity)).mp hsmall
  change (∫ u, err a (t + d / 2 + u / α) * K u) < ε * M / 4 at htend
  change ε / 2 * M - (∫ u, err a (z u) * K u) ≤ (C + ε / 2) * ∫ u in (Icc (-R) R)ᶜ, K u at hle
  nlinarith

private theorem thetaAP_lower {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a)
    {ε : ℝ} (hε : 0 < ε) (hεc : ε < (q.totient : ℝ)⁻¹) :
    ∀ᶠ x : ℝ in atTop, ((q.totient : ℝ)⁻¹ - ε) * x ≤ thetaAP a x := by
  have hs : sqrt =o[atTop] (id : ℝ → ℝ) := by
    rw [isLittleO_iff_tendsto (fun x hx ↦ by simp at hx; simp [hx])]
    simpa only [Function.comp_def, id_eq, sqrt_div_self] using
      (tendsto_inv_atTop_zero.comp tendsto_sqrt_atTop)
  have hdiff := (Chebyshev.isBigO_psi_sub_theta_sqrt.trans_isLittleO hs).bound (half_pos hε)
  filter_upwards [tendsto_log_atTop.eventually (ratio_lower ha (half_pos hε) (by linarith)),
    hdiff, eventually_gt_atTop (0 : ℝ)] with x h₁ h₂ hx
  have hl : ((q.totient : ℝ)⁻¹ - ε / 2) * x ≤ psiAP a x :=
    (le_div_iff₀ hx).mp (by simpa [ratio, Real.exp_log hx] using h₁)
  simp only [Pi.sub_apply, id_eq, Real.norm_of_nonneg hx.le] at h₂
  have hsub := (psiAP_sub_thetaAP_le a x).trans (Real.le_norm_self (ψ x - θ x))
  linarith

private theorem thetaAP_upper {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, thetaAP a x ≤ ((q.totient : ℝ)⁻¹ + ε) * x := by
  filter_upwards [tendsto_log_atTop.eventually (ratio_upper ha hε),
    eventually_gt_atTop (0 : ℝ)] with x h₁ hx
  have hu : psiAP a x ≤ ((q.totient : ℝ)⁻¹ + ε) * x :=
    (div_le_iff₀ hx).mp (by simpa [ratio, Real.exp_log hx] using h₁)
  exact (thetaAP_le_psiAP a x).trans hu

private theorem sum_log_primesInClass {q r x : ℕ} (hr : r < q) (hx : 2 ≤ x) :
    ∑ p ∈ (Finset.Ico x (2 * x)).filter (fun p ↦ p.Prime ∧ p % q = r), log p =
      thetaAP (r : ZMod q) ((2 * x : ℕ) : ℝ) - thetaAP (r : ZMod q) ((x - 1 : ℕ) : ℝ) := by
  let P (p : ℕ) : Prop := p.Prime ∧ (p : ZMod q) = (r : ZMod q)
  have hP : ∀ p, (p.Prime ∧ p % q = r) ↔ P p := fun p ↦ by
    simp only [P, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hr]
  have hfilt : (Finset.Ico x (2 * x)).filter (fun p ↦ p.Prime ∧ p % q = r) =
      (Finset.Ico x (2 * x)).filter P :=
    Finset.filter_congr fun p _ ↦ hP p
  rw [hfilt, thetaAP, thetaAP, Nat.floor_natCast, Nat.floor_natCast]
  have hdisj : Disjoint ((Finset.Icc 1 (x - 1)).filter P) ((Finset.Ico x (2 * x)).filter P) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
    have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp2).1).1
    omega
  have hunion : (Finset.Icc 1 (x - 1)).filter P ∪ (Finset.Ico x (2 * x)).filter P =
      (Finset.Icc 1 (2 * x)).filter P := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    constructor
    · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩
    · rintro ⟨⟨h1, h2⟩, hp⟩
      have hne : p ≠ 2 * x := by
        rintro rfl
        have h2p : 2 ∣ 2 * x := ⟨x, rfl⟩
        have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.1).mp h2p
        omega
      by_cases hpx : p ≤ x - 1
      · exact Or.inl ⟨⟨h1, hpx⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, by omega⟩, hp⟩
  have hsum : (∑ p ∈ (Finset.Icc 1 (x - 1)).filter P, log p) +
      (∑ p ∈ (Finset.Ico x (2 * x)).filter P, log p) =
      ∑ p ∈ (Finset.Icc 1 (2 * x)).filter P, log p := by
    rw [← Finset.sum_union hdisj, hunion]
  linarith

theorem dyadic_prime_count :
    ∃ X : ℕ, ∀ x ≥ X,
      ((Finset.Ico x (2 * x)).filter fun p ↦ p.Prime ∧ p % 4 = 3).card ≤
        3 * ((Finset.Ico x (2 * x)).filter fun p ↦ p.Prime ∧ p % 12 = 7).card := by
  have hunit4 : IsUnit (3 : ZMod 4) := ⟨⟨3, 3, by decide, by decide⟩, rfl⟩
  have hunit12 : IsUnit (7 : ZMod 12) := ⟨⟨7, 7, by decide, by decide⟩, rfl⟩
  have htot4 : ((4 : ℕ).totient : ℝ)⁻¹ = 1 / 2 := by
    rw [show (4 : ℕ).totient = 2 by decide]; norm_num
  have htot12 : ((12 : ℕ).totient : ℝ)⁻¹ = 1 / 4 := by
    rw [show (12 : ℕ).totient = 4 by decide]; norm_num
  have h4u := thetaAP_upper hunit4 (ε := 1 / 200) (by norm_num)
  have h4l := thetaAP_lower hunit4 (ε := 1 / 200) (by norm_num) (by rw [htot4]; norm_num)
  have h12u := thetaAP_upper hunit12 (ε := 1 / 200) (by norm_num)
  have h12l := thetaAP_lower hunit12 (ε := 1 / 200) (by norm_num) (by rw [htot12]; norm_num)
  rw [htot4] at h4u h4l
  rw [htot12] at h12u h12l
  have hf2 : Tendsto (fun x : ℕ ↦ ((2 * x : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩)
  have hfm1 : Tendsto (fun x : ℕ ↦ ((x - 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun a ha ↦ by omega⟩)
  refine Filter.eventually_atTop.mp ?_
  filter_upwards [eventually_ge_atTop 1024,
    hf2.eventually h4u, hfm1.eventually h4l,
    hf2.eventually h12l, hfm1.eventually h12u] with x hx h4_2x h4_xm1 h12_2x h12_xm1
  let S4 := (Finset.Ico x (2 * x)).filter fun p ↦ p.Prime ∧ p % 4 = 3
  let S12 := (Finset.Ico x (2 * x)).filter fun p ↦ p.Prime ∧ p % 12 = 7
  have hx_ge : (1024 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have h2x : ((2 * x : ℕ) : ℝ) = 2 * (x : ℝ) := by push_cast; ring
  have hxm1 : ((x - 1 : ℕ) : ℝ) = (x : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ x), Nat.cast_one]
  rw [h2x] at h4_2x h12_2x
  rw [hxm1] at h4_xm1 h12_xm1
  have hs4 : ∑ p ∈ S4, log (p : ℝ) =
      thetaAP (3 : ZMod 4) ((2 * x : ℕ) : ℝ) - thetaAP (3 : ZMod 4) ((x - 1 : ℕ) : ℝ) :=
    sum_log_primesInClass (by decide : 3 < 4) (by omega)
  have hs12 : ∑ p ∈ S12, log (p : ℝ) =
      thetaAP (7 : ZMod 12) ((2 * x : ℕ) : ℝ) - thetaAP (7 : ZMod 12) ((x - 1 : ℕ) : ℝ) :=
    sum_log_primesInClass (by decide : 7 < 12) (by omega)
  rw [h2x, hxm1] at hs4 hs12
  have hcard4 : (S4.card : ℝ) * log (x : ℝ) ≤ ∑ p ∈ S4, log (p : ℝ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun p hp ↦ Real.log_le_log (by linarith) ?_
    exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
  have hcard12 : ∑ p ∈ S12, log (p : ℝ) ≤ (S12.card : ℝ) * log (2 * (x : ℝ)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hp_mem := Finset.mem_filter.mp hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_mem.2.1.pos
    exact Real.log_le_log hp_pos (by exact_mod_cast (Finset.mem_Ico.mp hp_mem.1).2.le)
  have h4_bound : (S4.card : ℝ) * log (x : ℝ) ≤ (52 / 100 : ℝ) * (x : ℝ) := by linarith
  have h12_sum_lo : (23 / 100 : ℝ) * (x : ℝ) ≤ (S12.card : ℝ) * log (2 * (x : ℝ)) := by linarith
  have hlogx_pos : 0 < log (x : ℝ) := Real.log_pos (by linarith)
  have hlog2 : 10 * log 2 ≤ log (x : ℝ) := by
    have h10 : 10 * log 2 = log ((2 : ℝ) ^ (10 : ℕ)) := by rw [Real.log_pow]; norm_num
    rw [h10]
    exact Real.log_le_log (by positivity) (by norm_num; linarith)
  have hlog2x : log (2 * (x : ℝ)) ≤ (11 / 10 : ℝ) * log (x : ℝ) := by
    rw [Real.log_mul (by positivity) (by positivity)]
    linarith
  have h12_bound : (23 / 100 : ℝ) * (x : ℝ) ≤ (11 / 10 : ℝ) * ((S12.card : ℝ) * log (x : ℝ)) :=
    calc
      (23 / 100 : ℝ) * (x : ℝ) ≤ (S12.card : ℝ) * log (2 * (x : ℝ)) := h12_sum_lo
      _ ≤ (S12.card : ℝ) * ((11 / 10 : ℝ) * log (x : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog2x (Nat.cast_nonneg _)
      _ = (11 / 10 : ℝ) * ((S12.card : ℝ) * log (x : ℝ)) := by ring
  have hprod : (S4.card : ℝ) * log (x : ℝ) ≤ (3 * (S12.card : ℝ)) * log (x : ℝ) := by
    linarith only [h4_bound, h12_bound, hx_ge]
  have hle_real : (S4.card : ℝ) ≤ 3 * (S12.card : ℝ) := le_of_mul_le_mul_right hprod hlogx_pos
  exact_mod_cast hle_real

end
end OMA.P_Green64_green_64_variants_p_sub_one_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green64_green_64_variants_p_sub_one_R1_H2_R1.H1 :=
  OMA.P_Green64_green_64_variants_p_sub_one_R1_H2_R1_H1.dyadic_prime_count
