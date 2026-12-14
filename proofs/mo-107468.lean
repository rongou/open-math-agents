import OMAStatements.S_mo_107468
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic

-- Crux. For every n : ℕ, open Ω : Set (ℝ × ℝ), map u : ℝ × ℝ → Fin n → ℂ,
-- and χ : ℝ → ℝ, assume ContDiffOn ℝ 2 u Ω, IsJHolomorphic u Ω, ContDiff ℝ 1 χ,
-- and ∀ τ : ℝ, deriv χ τ ≤ 0. Define
-- Fs q = χ (stdNormSq (u q)) * stdMetric (partialS u q) (u q) and
-- Ft q = χ (stdNormSq (u q)) * stdMetric (partialT u q) (u q).
-- For every p ∈ Ω, scalarPartialS Fs p + scalarPartialT Ft p equals
-- 2 * χ (stdNormSq (u p)) * areaDensity (partialS u p) (partialT u p) +
-- 2 * deriv χ (stdNormSq (u p)) *
--   ((stdMetric (partialS u p) (u p)) ^ 2 + (stdMetric (partialT u p) (u p)) ^ 2),
-- and is at least 2 * (χ (stdNormSq (u p)) + stdNormSq (u p) * deriv χ (stdNormSq (u p))) *
--   areaDensity (partialS u p) (partialT u p).

namespace OMA.S_mo_107468

open scoped BigOperators Topology
open Filter Set
open ContinuousLinearMap

private abbrev V (n : ℕ) := Fin n → ℂ
private abbrev Plane := ℝ × ℝ
private abbrev es : Plane := (1, 0)
private abbrev et : Plane := (0, 1)

private noncomputable def jMap (n : ℕ) : V n →L[ℝ] V n :=
  ContinuousLinearMap.pi fun i =>
    (ContinuousLinearMap.mul ℝ ℂ Complex.I).comp (ContinuousLinearMap.proj i)

private lemma jMap_apply {n : ℕ} (v : V n) : jMap n v = stdJ v := rfl

private lemma j_sq {n : ℕ} (v : V n) : stdJ (stdJ v) = -v := by
  ext i : 1
  simp [stdJ, ← mul_assoc, Complex.I_mul_I]

private lemma cr {n : ℕ} {v w : V n} (h : v + stdJ w = 0) : w = stdJ v := by
  have hj : jMap n (v + stdJ w) = jMap n 0 := congrArg (jMap n) h
  rw [map_add, map_zero, jMap_apply, jMap_apply, j_sq] at hj
  exact (eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg] using hj)).symm

private noncomputable def metricMap (n : ℕ) : V n →L[ℝ] V n →L[ℝ] ℝ :=
  ∑ i : Fin n, (
    ((Complex.reCLM.comp (ContinuousLinearMap.proj i)).smulRight
      (Complex.reCLM.comp (ContinuousLinearMap.proj i))) +
    ((Complex.imCLM.comp (ContinuousLinearMap.proj i)).smulRight
      (Complex.imCLM.comp (ContinuousLinearMap.proj i))))

private lemma metricMap_apply {n : ℕ} (v w : V n) :
    metricMap n v w = stdMetric v w := by
  simp [metricMap, stdMetric, ContinuousLinearMap.sum_apply, Finset.sum_apply]

private lemma metric_comm {n : ℕ} (v w : V n) : stdMetric v w = stdMetric w v := by
  unfold stdMetric
  apply Finset.sum_congr rfl
  intro i _
  ring

private lemma norm_nonneg {n : ℕ} (v : V n) : 0 ≤ stdNormSq v := by
  unfold stdNormSq stdMetric
  exact Finset.sum_nonneg fun i _ =>
    add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

private lemma metric_self {n : ℕ} (v : V n) : stdMetric v v = stdNormSq v := rfl

private lemma norm_j {n : ℕ} (v : V n) : stdNormSq (stdJ v) = stdNormSq v := by
  unfold stdNormSq stdMetric
  apply Finset.sum_congr rfl
  intro i _
  simp [stdJ, Complex.mul_re, Complex.mul_im]
  ring

private lemma metric_self_j {n : ℕ} (v : V n) : stdMetric v (stdJ v) = 0 := by
  unfold stdMetric
  apply Finset.sum_eq_zero
  intro i _
  simp [stdJ, Complex.mul_re, Complex.mul_im]
  ring

private lemma area_j {n : ℕ} (v : V n) : areaDensity v (stdJ v) = stdNormSq v := by
  simpa [areaDensity, norm_j, metric_self_j] using Real.sqrt_mul_self (norm_nonneg v)

private lemma has_eval_fderiv {n : ℕ} {u : Plane → V n} {p : Plane}
    (hu : ContDiffAt ℝ 2 u p) (d : Plane) :
    HasFDerivAt (fun q => fderiv ℝ u q d)
      ((ContinuousLinearMap.apply ℝ (V n) d).comp (fderiv ℝ (fderiv ℝ u) p)) p := by
  have hD : DifferentiableAt ℝ (fderiv ℝ u) p :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  exact (ContinuousLinearMap.apply ℝ (V n) d).hasFDerivAt.comp p hD.hasFDerivAt

private lemma harmonic {n : ℕ} {Ω : Set Plane} {u : Plane → V n}
    (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω) (hj : IsJHolomorphic u Ω)
    {p : Plane} (hp : p ∈ Ω) : laplacian u p = 0 := by
  have hn := hΩ.mem_nhds hp
  have huAt := (hu p hp).contDiffAt hn
  let D := fderiv ℝ (fderiv ℝ u) p
  have hS := has_eval_fderiv huAt es
  have hT := has_eval_fderiv huAt et
  have hzero : (fun q => partialS u q + jMap n (partialT u q)) =ᶠ[𝓝 p] (fun _ => 0) :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ω, hn, fun q hq => hj q hq⟩
  have hd := (hS.add ((jMap n).hasFDerivAt.comp p hT)).congr_of_eventuallyEq hzero.symm
  have hDzero := hd.unique (hasFDerivAt_const (x := p) (0 : V n))
  have hEq (d : Plane) : D d es + stdJ (D d et) = 0 := by
    simpa [D, jMap_apply] using DFunLike.congr_fun hDzero d
  have hm := (huAt.isSymmSndFDerivAt (by norm_num [minSmoothness])).eq es et
  have hss : D es es = -stdJ (D es et) := eq_neg_of_add_eq_zero_left (hEq es)
  have htt : D et et = stdJ (D et es) := cr (hEq et)
  change fderiv ℝ (fun q => fderiv ℝ u q es) p es +
    fderiv ℝ (fun q => fderiv ℝ u q et) p et = 0
  rw [hS.fderiv, hT.fderiv]
  change D es es + D et et = 0
  rw [hss, htt, hm, neg_add_cancel]

private lemma has_metric_fderiv {n : ℕ} {f g : Plane → V n} {p : Plane}
    {F G : Plane →L[ℝ] V n} (hf : HasFDerivAt f F p) (hg : HasFDerivAt g G p) :
    ∃ B : Plane →L[ℝ] ℝ, HasFDerivAt (fun q => stdMetric (f q) (g q)) B p ∧
      ∀ d, B d = stdMetric (F d) (g p) + stdMetric (f p) (G d) := by
  have h := ((metricMap n).hasFDerivAt.comp p hf).clm_apply hg
  refine ⟨_, by simpa only [Function.comp_apply, metricMap_apply] using h, ?_⟩
  intro d
  simp [metricMap_apply, add_comm]

private lemma weighted_derivative {n : ℕ} {u f : Plane → V n} {p : Plane}
    {U F : Plane →L[ℝ] V n} (hu : HasFDerivAt u U p) (hf : HasFDerivAt f F p)
    {χ : ℝ → ℝ} (hχ : DifferentiableAt ℝ χ (stdNormSq (u p))) (d : Plane) :
    fderiv ℝ (fun q => χ (stdNormSq (u q)) * stdMetric (f q) (u q)) p d =
      (2 * deriv χ (stdNormSq (u p)) * stdMetric (U d) (u p)) *
        stdMetric (f p) (u p) +
      χ (stdNormSq (u p)) * (stdMetric (F d) (u p) + stdMetric (f p) (U d)) := by
  obtain ⟨B, hB, hBd⟩ := has_metric_fderiv hu hu
  obtain ⟨C, hC, hCd⟩ := has_metric_fderiv hf hu
  have hNorm : HasFDerivAt (fun q => stdNormSq (u q)) B p := hB
  have hc := hχ.hasDerivAt.comp_hasFDerivAt p hNorm
  have hd := (hc.fun_mul hC).fderiv
  simp only [Function.comp_apply] at hd
  rw [hd]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    Function.comp_apply, hBd, hCd, metric_comm (u p) (U d)]
  ring

private lemma cutoff_identity {n : ℕ} {Ω : Set Plane} {u : Plane → V n} {χ : ℝ → ℝ}
    (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω) (hj : IsJHolomorphic u Ω)
    (hχ : ContDiff ℝ 1 χ) {p : Plane} (hp : p ∈ Ω) :
    scalarPartialS (fun q => χ (stdNormSq (u q)) * stdMetric (partialS u q) (u q)) p +
    scalarPartialT (fun q => χ (stdNormSq (u q)) * stdMetric (partialT u q) (u q)) p =
      2 * χ (stdNormSq (u p)) * areaDensity (partialS u p) (partialT u p) +
      2 * deriv χ (stdNormSq (u p)) *
        ((stdMetric (partialS u p) (u p)) ^ 2 + (stdMetric (partialT u p) (u p)) ^ 2) := by
  have huAt := (hu p hp).contDiffAt (hΩ.mem_nhds hp)
  have hU := (huAt.differentiableAt (by norm_num)).hasFDerivAt
  have hχAt := (hχ.differentiable one_ne_zero).differentiableAt (x := stdNormSq (u p))
  have hS := has_eval_fderiv huAt es
  have hT := has_eval_fderiv huAt et
  have hSum : stdMetric (partialS (partialS u) p) (u p) +
      stdMetric (partialT (partialT u) p) (u p) = 0 := by
    have hh := harmonic hΩ hu hj hp
    change partialS (partialS u) p + partialT (partialT u) p = 0 at hh
    have h := congrArg (fun x => metricMap n x (u p)) hh
    simpa [metricMap_apply] using h
  have hC := cr (hj p hp)
  have hn : stdNormSq (partialT u p) = stdNormSq (partialS u p) := by rw [hC, norm_j]
  have ha : areaDensity (partialS u p) (partialT u p) = stdNormSq (partialS u p) := by
    rw [hC, area_j]
  change fderiv ℝ (fun q => χ (stdNormSq (u q)) * stdMetric (fderiv ℝ u q es) (u q)) p es +
    fderiv ℝ (fun q => χ (stdNormSq (u q)) * stdMetric (fderiv ℝ u q et) (u q)) p et = _
  rw [weighted_derivative hU hS hχAt es, weighted_derivative hU hT hχAt et]
  have hSS : ((ContinuousLinearMap.apply ℝ (V n) es).comp
      (fderiv ℝ (fderiv ℝ u) p)) es = partialS (partialS u) p :=
    (DFunLike.congr_fun hS.fderiv es).symm
  have hTT : ((ContinuousLinearMap.apply ℝ (V n) et).comp
      (fderiv ℝ (fderiv ℝ u) p)) et = partialT (partialT u) p :=
    (DFunLike.congr_fun hT.fderiv et).symm
  rw [hSS, hTT, ha]
  change 2 * deriv χ (stdNormSq (u p)) * stdMetric (partialS u p) (u p) *
      stdMetric (partialS u p) (u p) + χ (stdNormSq (u p)) *
      (stdMetric (partialS (partialS u) p) (u p) + stdNormSq (partialS u p)) +
    (2 * deriv χ (stdNormSq (u p)) * stdMetric (partialT u p) (u p) *
      stdMetric (partialT u p) (u p) + χ (stdNormSq (u p)) *
      (stdMetric (partialT (partialT u) p) (u p) + stdNormSq (partialT u p))) = _
  rw [hn]
  linear_combination χ (stdNormSq (u p)) * hSum

private lemma norm_eq_zero {n : ℕ} {v : V n} : stdNormSq v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      (f := fun i : Fin n => (v i).re * (v i).re + (v i).im * (v i).im)
      (fun i _ => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))).mp h
    ext i : 1
    have hi := hz i (Finset.mem_univ i)
    apply Complex.ext <;> simp only [Pi.zero_apply, Complex.zero_re, Complex.zero_im]
    · nlinarith [sq_nonneg (v i).im]
    · nlinarith [sq_nonneg (v i).re]
  · rintro rfl
    simp [stdNormSq, stdMetric]

private lemma projection_bound {n : ℕ} (a b x : V n) (hab : stdMetric a b = 0)
    (hn : stdNormSq b = stdNormSq a) :
    stdMetric a x ^ 2 + stdMetric b x ^ 2 ≤ stdNormSq a * stdNormSq x := by
  rcases (norm_nonneg a).eq_or_lt with h | h
  · have ha := norm_eq_zero.mp h.symm
    have hb := norm_eq_zero.mp (hn.trans h.symm)
    simp [ha, hb, stdNormSq, stdMetric]
  · have hz := norm_nonneg (stdNormSq a • x - (stdMetric a x • a + stdMetric b x • b))
    simp only [stdNormSq, ← metricMap_apply, map_sub, map_add, map_smul,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul] at hz
    simp only [metricMap_apply] at hz
    rw [metric_comm x a, metric_comm x b, metric_comm b a, hab] at hz
    simp only [metric_self, hn] at hz
    have hprod : 0 ≤ stdNormSq a *
        (stdNormSq a * stdNormSq x - (stdMetric a x ^ 2 + stdMetric b x ^ 2)) := by
      convert hz using 1 <;> ring
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hprod h)

private lemma cutoff_bound {n : ℕ} {Ω : Set Plane} {u : Plane → V n} {χ : ℝ → ℝ}
    (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω) (hj : IsJHolomorphic u Ω)
    (hχ : ContDiff ℝ 1 χ) (hd : ∀ τ : ℝ, deriv χ τ ≤ 0) {p : Plane} (hp : p ∈ Ω) :
    2 * (χ (stdNormSq (u p)) + stdNormSq (u p) * deriv χ (stdNormSq (u p))) *
        areaDensity (partialS u p) (partialT u p) ≤
      scalarPartialS (fun q => χ (stdNormSq (u q)) * stdMetric (partialS u q) (u q)) p +
      scalarPartialT (fun q => χ (stdNormSq (u q)) * stdMetric (partialT u q) (u q)) p := by
  rw [cutoff_identity hΩ hu hj hχ hp]
  have hC := cr (hj p hp)
  rw [hC, area_j]
  have hb := projection_bound (partialS u p) (stdJ (partialS u p)) (u p)
    (metric_self_j _) (norm_j _)
  have h := mul_le_mul_of_nonpos_left hb (show 2 * deriv χ (stdNormSq (u p)) ≤ 0 by
    linarith [hd (stdNormSq (u p))])
  linarith only [h]

private lemma metric_j {n : ℕ} (v w : V n) : stdMetric v (stdJ w) = -stdSymp v w := by
  unfold stdMetric stdSymp
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [stdJ, Complex.mul_re, Complex.mul_im]
  ring

private lemma symp_j {n : ℕ} (v w : V n) : stdSymp v (stdJ w) = stdMetric v w := by
  unfold stdMetric stdSymp
  apply Finset.sum_congr rfl
  intro i _
  simp [stdJ, Complex.mul_re, Complex.mul_im]

private lemma energy_split {n : ℕ} (v w : V n) :
    energyDensity v w = stdSymp v w + stdNormSq (v + stdJ w) / 2 := by
  have h : stdNormSq (v + stdJ w) =
      stdNormSq v + 2 * stdMetric v (stdJ w) + stdNormSq (stdJ w) := by
    simp only [stdNormSq, ← metricMap_apply, map_add, ContinuousLinearMap.add_apply]
    simp only [metricMap_apply, metric_comm (stdJ w) v]
    ring
  rw [h, norm_j, metric_j]
  unfold energyDensity
  ring

private lemma symp_le_area {n : ℕ} (v w : V n) :
    stdSymp v w ≤ areaDensity v w := by
  have h := projection_bound w (stdJ w) v (metric_self_j w) (norm_j w)
  rw [metric_comm w v, metric_comm (stdJ w) v, metric_j, mul_comm] at h
  apply (le_abs_self _).trans
  apply Real.abs_le_sqrt
  linarith only [h, show (-stdSymp v w) ^ 2 = stdSymp v w ^ 2 by ring]

private lemma area_le_energy {n : ℕ} (v w : V n) :
    areaDensity v w ≤ energyDensity v w := by
  rw [areaDensity, Real.sqrt_le_iff, energyDensity]
  constructor
  · linarith [norm_nonneg v, norm_nonneg w]
  · nlinarith [sq_nonneg (stdNormSq v - stdNormSq w), sq_nonneg (stdMetric v w)]

private lemma equality_iff {n : ℕ} (v w : V n) :
    (stdSymp v w = areaDensity v w ∧ areaDensity v w = energyDensity v w) ↔
      v + stdJ w = 0 := by
  constructor
  · rintro ⟨h₁, h₂⟩
    apply norm_eq_zero.mp
    linarith only [h₁, h₂, energy_split v w]
  · intro h
    have he : energyDensity v w = stdSymp v w := by
      rw [energy_split, norm_eq_zero.mpr h]
      ring
    have hs := symp_le_area v w
    have ha := area_le_energy v w
    rw [he] at ha
    exact ⟨le_antisymm hs ha, (le_antisymm ha hs).trans he.symm⟩

private lemma linear_coordinates {n : ℕ} (D : Plane →L[ℝ] V n) (x : Plane) :
    D x = x.1 • D es + x.2 • D et := by
  have hx : x = x.1 • es + x.2 • et := by
    ext <;> simp [Prod.smul_mk]
  conv_lhs => rw [hx, map_add, map_smul, map_smul]

private lemma regular_point {n : ℕ} (D : Plane →L[ℝ] V n)
    (hC : D et = stdJ (D es)) (hD : D ≠ 0) :
    Function.Injective D ∧ 0 < stdNormSq (D es) := by
  have hn : 0 < stdNormSq (D es) := by
    by_contra! hh
    have hs := norm_eq_zero.mp (le_antisymm hh (norm_nonneg _))
    have ht : D et = 0 := by rw [hC, hs, ← jMap_apply, map_zero]
    apply hD
    apply ContinuousLinearMap.ext
    intro x
    simp [linear_coordinates D x, hs, ht]
  refine ⟨?_, hn⟩
  intro x y hxy
  have hzero : D (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  have hl := linear_coordinates D (x - y)
  rw [hzero] at hl
  have h₁ := congrArg (metricMap n (D es)) hl
  have h₂ := congrArg (metricMap n (D et)) hl
  have ho : stdMetric (D es) (D et) = 0 := by rw [hC, metric_self_j]
  have hnt : stdNormSq (D et) = stdNormSq (D es) := by rw [hC, norm_j]
  simp only [map_zero, map_add, map_smul, smul_eq_mul, metricMap_apply,
    ho, mul_zero, add_zero, zero_add, metric_self] at h₁
  simp only [map_zero, map_add, map_smul, smul_eq_mul, metricMap_apply,
    metric_comm (D et) (D es), ho, mul_zero, add_zero, zero_add, metric_self, hnt] at h₂
  apply sub_eq_zero.mp
  exact Prod.ext ((mul_eq_zero.mp h₁.symm).resolve_right (ne_of_gt hn))
    ((mul_eq_zero.mp h₂.symm).resolve_right (ne_of_gt hn))

private noncomputable def planeComplex : Plane →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap

private lemma planeComplex_apply (p : Plane) : planeComplex p = ⟨p.1, p.2⟩ := by
  change Complex.equivRealProdCLM.symm p = _
  rw [Complex.equivRealProdCLM_symm_apply]
  apply Complex.ext <;> simp

private lemma cusp_eq (p : Plane) (i : Fin 2) :
    cuspCurve p i = if i = 0 then planeComplex p ^ 2 else planeComplex p ^ 3 := by
  rw [planeComplex_apply]
  rfl

private lemma cusp_smooth : ContDiff ℝ 2 cuspCurve := by
  apply contDiff_pi.mpr
  intro i
  simp only [cusp_eq]
  split
  · exact planeComplex.contDiff.pow 2
  · exact planeComplex.contDiff.pow 3

private noncomputable def cuspLinear (p : Plane) : Plane →L[ℝ] V 2 :=
  ContinuousLinearMap.pi fun i =>
    if i = 0 then ((2 : ℕ) • planeComplex p ^ (2 - 1)) • planeComplex
    else ((3 : ℕ) • planeComplex p ^ (3 - 1)) • planeComplex

private lemma cuspLinear_apply (p d : Plane) (i : Fin 2) :
    cuspLinear p d i =
      (if i = 0 then 2 * planeComplex p else 3 * planeComplex p ^ 2) * planeComplex d := by
  by_cases hi : i = 0 <;> simp [cuspLinear, hi, nsmul_eq_mul]

private lemma cusp_hasFDerivAt (p : Plane) : HasFDerivAt cuspCurve (cuspLinear p) p := by
  apply hasFDerivAt_pi.mpr
  intro i
  by_cases hi : i = 0
  · simp only [cusp_eq, cuspLinear, if_pos hi]
    exact (planeComplex.hasFDerivAt (x := p)).pow 2
  · simp only [cusp_eq, cuspLinear, if_neg hi]
    exact (planeComplex.hasFDerivAt (x := p)).pow 3

private lemma cusp_tangent (p : Plane) : partialT cuspCurve p = stdJ (partialS cuspCurve p) := by
  unfold partialT partialS
  rw [(cusp_hasFDerivAt p).fderiv]
  have hs : planeComplex es = 1 := by rw [planeComplex_apply]; rfl
  have ht : planeComplex et = Complex.I := by rw [planeComplex_apply]; rfl
  ext i : 1
  simp [cuspLinear_apply, stdJ, hs, ht, mul_comm]

private lemma cusp_holo : IsJHolomorphic cuspCurve Set.univ := by
  intro p _
  rw [cusp_tangent, j_sq, add_neg_cancel]

private lemma cusp_origin : cuspCurve (0, 0) = 0 := by
  ext i : 1
  have hz : planeComplex (0, 0) = 0 := by rw [planeComplex_apply]; rfl
  simp [cusp_eq, hz]

private lemma cusp_critical : fderiv ℝ cuspCurve (0, 0) = 0 := by
  rw [(cusp_hasFDerivAt _).fderiv]
  have hz : planeComplex (0, 0) = 0 := by rw [planeComplex_apply]; rfl
  apply ContinuousLinearMap.ext
  intro d
  ext i : 1
  simp [cuspLinear_apply, hz]

private lemma norm_fin_two (v : V 2) :
    stdNormSq v = Complex.normSq (v 0) + Complex.normSq (v 1) := by
  simp [stdNormSq, stdMetric, Fin.sum_univ_two, Complex.normSq_apply]

private lemma complex_norm_pow (z : ℂ) (k : ℕ) :
    Complex.normSq (z ^ k) = Complex.normSq z ^ k := by
  induction k with
  | zero => simp
  | succ k ih => simp [pow_succ, Complex.normSq_mul, ih]

private lemma cusp_densities (p : Plane) :
    areaDensity (partialS cuspCurve p) (partialT cuspCurve p) =
      4 * (p.1 ^ 2 + p.2 ^ 2) + 9 * (p.1 ^ 2 + p.2 ^ 2) ^ 2 ∧
    stdNormSq (cuspCurve p) = (p.1 ^ 2 + p.2 ^ 2) ^ 2 + (p.1 ^ 2 + p.2 ^ 2) ^ 3 := by
  have hz : Complex.normSq (planeComplex p) = p.1 ^ 2 + p.2 ^ 2 := by
    rw [planeComplex_apply, Complex.normSq_apply]
    ring
  have hs : planeComplex es = 1 := by rw [planeComplex_apply]; rfl
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  constructor
  · rw [cusp_tangent, area_j, norm_fin_two]
    unfold partialS
    rw [(cusp_hasFDerivAt p).fderiv]
    have hs₀ : cuspLinear p es 0 = 2 * planeComplex p := by simp [cuspLinear_apply, hs]
    have hs₁ : cuspLinear p es 1 = 3 * planeComplex p ^ 2 := by
      simp [cuspLinear_apply, hs, h10]
    rw [hs₀, hs₁, Complex.normSq_mul, Complex.normSq_mul, complex_norm_pow, hz]
    norm_num [Complex.normSq_apply, Complex.add_re, Complex.add_im]
  · rw [norm_fin_two, cusp_eq, cusp_eq, if_pos rfl, if_neg h10,
      complex_norm_pow, complex_norm_pow, hz]

private lemma radial_primitive :
    ∃ A : ℝ → ℝ, A 0 = 0 ∧
      (∀ r : ℝ, HasDerivAt A (2 * r * (4 * r ^ 2 + 9 * r ^ 4)) r) ∧
      (∀ R : ℝ, 0 < R →
        A R = 2 * R ^ 4 + 3 * R ^ 6 ∧
        2 * (R ^ 4 + R ^ 6) ≤ A R ∧ R ^ 4 + R ^ 6 < A R) := by
  refine ⟨fun r => 2 * r ^ 4 + 3 * r ^ 6, by norm_num, ?_, ?_⟩
  · intro r
    have h₄ : HasDerivAt (fun x : ℝ => x ^ 4) (4 * r ^ 3) r := by
      simpa using hasDerivAt_pow 4 r
    have h₆ : HasDerivAt (fun x : ℝ => x ^ 6) (6 * r ^ 5) r := by
      simpa using hasDerivAt_pow 6 r
    have h : 2 * (4 * r ^ 3) + 3 * (6 * r ^ 5) = 2 * r * (4 * r ^ 2 + 9 * r ^ 4) := by
      ring
    rw [← h]
    exact (h₄.const_mul 2).add (h₆.const_mul 3)
  · intro R hR
    refine ⟨rfl, ?_, ?_⟩
    · linarith [pow_nonneg hR.le 6]
    · linarith [pow_pos hR 4, pow_pos hR 6]

end OMA.S_mo_107468

open OMA.S_mo_107468

theorem OMA.solution : type_of% @OMA.S_mo_107468.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n v w
    exact ⟨(symp_j v w).symm, j_sq v, energy_split v w, symp_le_area v w,
      area_le_energy v w, equality_iff v w⟩
  · intro n ι s w pts u v hu hw heq
    have he : ∑ i ∈ s, w i * areaDensity (partialS u (pts i)) (partialT u (pts i)) =
        ∑ i ∈ s, w i * stdSymp (partialS u (pts i)) (partialT u (pts i)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [((equality_iff _ _).mpr (hu (pts i) (Set.mem_univ _))).1]
    refine ⟨he, ?_⟩
    rw [he, heq]
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (symp_le_area _ _) (hw i hi)
  · intro n Ω u hΩ hu hj p hp
    have hC := cr (hj p hp)
    refine ⟨harmonic hΩ hu hj hp, ?_, ?_, ?_⟩
    · rw [hC, norm_j]
    · rw [hC, metric_self_j]
    · exact regular_point (fderiv ℝ u p) hC
  · intro n Ω u χ hΩ hu hj hχ hd
    dsimp only
    intro p hp
    exact ⟨cutoff_identity hΩ hu hj hχ hp, cutoff_bound hΩ hu hj hχ hd hp⟩
  · exact ⟨cusp_smooth, cusp_holo, cusp_origin, cusp_critical, cusp_densities, radial_primitive⟩
