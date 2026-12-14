import OMAStatements.S_mo_172315
import Mathlib
open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal
namespace OMA.Aux172

noncomputable section

/-- probability of the symmetric interval -/
def pI (v : ℝ≥0) (a : ℝ) : ℝ := (gaussianReal 0 v).real (Set.Icc (-a) a)

lemma pI_eq (v : ℝ≥0) (hv : v ≠ 0) (a : ℝ) :
    pI v a = ∫ x in Set.Icc (-a) a, gaussianPDFReal 0 v x := by
  unfold pI
  rw [measureReal_def, gaussianReal_apply_eq_integral _ hv, ENNReal.toReal_ofReal]
  exact setIntegral_nonneg measurableSet_Icc (fun x _ => gaussianPDFReal_nonneg _ _ _)

lemma pdf_eq (v : ℝ≥0) (x : ℝ) :
    gaussianPDFReal 0 v x = gaussianPDFReal 0 v 0 * rexp (-x ^ 2 / (2 * v)) := by
  simp [gaussianPDFReal]

lemma pdf_anti (v : ℝ≥0) {x y : ℝ} (h : x ^ 2 ≤ y ^ 2) :
    gaussianPDFReal 0 v y ≤ gaussianPDFReal 0 v x := by
  rw [pdf_eq v x, pdf_eq v y]
  apply mul_le_mul_of_nonneg_left _ (gaussianPDFReal_nonneg _ _ _)
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

lemma pI_ge (v : ℝ≥0) (hv : v ≠ 0) {a : ℝ} (ha : 0 ≤ a) :
    2 * a * gaussianPDFReal 0 v a ≤ pI v a := by
  rw [pI_eq v hv]
  have h1 : ∫ x in Set.Icc (-a) a, gaussianPDFReal 0 v a ≤
      ∫ x in Set.Icc (-a) a, gaussianPDFReal 0 v x := by
    apply setIntegral_mono_on (integrableOn_const (by simp)) ((integrable_gaussianPDFReal _ _).integrableOn)
      measurableSet_Icc
    intro x hx
    apply pdf_anti
    have := abs_le.mpr ⟨hx.1, hx.2⟩
    nlinarith [abs_nonneg x, sq_abs x]
  rw [setIntegral_const] at h1
  simp only [Real.volume_real_Icc, smul_eq_mul] at h1
  rw [max_eq_left (by linarith)] at h1
  linarith

lemma pI_le (v : ℝ≥0) (hv : v ≠ 0) {a : ℝ} (ha : 0 ≤ a) :
    pI v a ≤ 2 * a * gaussianPDFReal 0 v 0 := by
  rw [pI_eq v hv]
  have h1 : ∫ x in Set.Icc (-a) a, gaussianPDFReal 0 v x ≤
      ∫ x in Set.Icc (-a) a, gaussianPDFReal 0 v 0 := by
    apply setIntegral_mono_on ((integrable_gaussianPDFReal _ _).integrableOn) (integrableOn_const (by simp))
      measurableSet_Icc
    intro x _
    apply pdf_anti
    nlinarith [sq_nonneg x]
  rw [setIntegral_const] at h1
  simp only [Real.volume_real_Icc, smul_eq_mul] at h1
  rw [max_eq_left (by linarith)] at h1
  linarith

lemma pI_mono (v : ℝ≥0) {a b : ℝ} (h : a ≤ b) : pI v a ≤ pI v b := by
  unfold pI
  apply measureReal_mono (Set.Icc_subset_Icc (by linarith) h)

lemma pI_nonneg (v : ℝ≥0) (a : ℝ) : 0 ≤ pI v a := measureReal_nonneg

lemma pI_le_one (v : ℝ≥0) (a : ℝ) : pI v a ≤ 1 := by
  unfold pI; exact measureReal_le_one

/-- gain from enlarging the interval -/
lemma pI_gain (v : ℝ≥0) (hv : v ≠ 0) {a l : ℝ} (ha : 0 ≤ a) (hl : 1 ≤ l) :
    pI v a + (l - 1) * a * gaussianPDFReal 0 v (l * a) ≤ pI v (l * a) := by
  have hla : a ≤ l * a := by nlinarith
  have hsplit : Set.Icc (-a) a ∪ Set.Ioc a (l * a) ⊆ Set.Icc (-(l * a)) (l * a) := by
    intro x hx
    rcases hx with hx | hx
    · exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · exact ⟨by linarith [hx.1], hx.2⟩
  have hdisj : Disjoint (Set.Icc (-a) a) (Set.Ioc a (l * a)) := by
    rw [Set.disjoint_left]; intro x h1 h2; linarith [h1.2, h2.1]
  have hU : (gaussianReal 0 v).real (Set.Icc (-a) a ∪ Set.Ioc a (l * a)) =
      pI v a + (gaussianReal 0 v).real (Set.Ioc a (l * a)) := by
    rw [measureReal_union hdisj measurableSet_Ioc]; rfl
  have hI : (l - 1) * a * gaussianPDFReal 0 v (l * a) ≤ (gaussianReal 0 v).real (Set.Ioc a (l * a)) := by
    rw [measureReal_def, gaussianReal_apply_eq_integral _ hv, ENNReal.toReal_ofReal
      (setIntegral_nonneg measurableSet_Ioc (fun x _ => gaussianPDFReal_nonneg _ _ _))]
    have h1 : ∫ x in Set.Ioc a (l * a), gaussianPDFReal 0 v (l * a) ≤
        ∫ x in Set.Ioc a (l * a), gaussianPDFReal 0 v x := by
      apply setIntegral_mono_on (integrableOn_const (by simp)) ((integrable_gaussianPDFReal _ _).integrableOn)
        measurableSet_Ioc
      intro x hx
      apply pdf_anti
      nlinarith [hx.1, hx.2]
    rw [setIntegral_const] at h1
    simp only [Real.volume_real_Ioc, smul_eq_mul] at h1
    rw [max_eq_left (by linarith)] at h1
    nlinarith
  have := measureReal_mono (μ := gaussianReal 0 v) hsplit
  unfold pI at *
  linarith

def mI (v : ℝ≥0) (a : ℝ) : ℝ :=
  ∫ x, (Set.Icc (-a) a).indicator (fun x => x ^ 2) x ∂(gaussianReal 0 v)

lemma integrable_sq_g (v : ℝ≥0) : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 v) := by
  have := (memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable_sq
  simpa using this

lemma second_moment (v : ℝ≥0) : ∫ x, x ^ 2 ∂(gaussianReal 0 v) = v := by
  have h := variance_id_gaussianReal (μ := 0) (v := v)
  rw [variance_of_integral_eq_zero measurable_id.aemeasurable (by simpa using integral_id_gaussianReal (μ := 0) (v := v))] at h
  simpa using h

lemma mI_le_var (v : ℝ≥0) {a : ℝ} (ha : 0 ≤ a) : mI v a ≤ v * pI v a := by
  set S := Set.Icc (-a) a
  set p := pI v a
  have hp : p = ∫ x, S.indicator (fun _ => (1:ℝ)) x ∂(gaussianReal 0 v) := by
    simp only [p, pI, S]
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one]
  have hpt : ∀ x, S.indicator (fun x => x ^ 2) x ≤
      p * x ^ 2 + a ^ 2 * S.indicator (fun _ => (1:ℝ)) x - a ^ 2 * p := by
    intro x
    have hp0 : 0 ≤ p := pI_nonneg v a
    have hp1 : p ≤ 1 := pI_le_one v a
    by_cases hx : x ∈ S
    · simp only [Set.indicator_of_mem hx]
      have : x ^ 2 ≤ a ^ 2 := by
        have := abs_le.mpr ⟨hx.1, hx.2⟩
        have h2 := sq_le_sq' (abs_le.mp this).1 (abs_le.mp this).2
        nlinarith [abs_nonneg a, sq_abs a, neg_abs_le a, le_abs_self a]
      nlinarith
    · simp only [Set.indicator_of_notMem hx]
      have : a ^ 2 ≤ x ^ 2 := by
        simp only [S, Set.mem_Icc, not_and_or, not_le] at hx
        rcases hx with hx | hx <;> nlinarith [ha]
      nlinarith
  have hint1 : Integrable (fun x => S.indicator (fun x => x ^ 2) x) (gaussianReal 0 v) :=
    (integrable_sq_g v).indicator measurableSet_Icc
  have hint2 : Integrable (fun x => S.indicator (fun _ => (1:ℝ)) x) (gaussianReal 0 v) :=
    (integrable_const (1:ℝ)).indicator measurableSet_Icc
  have hg : Integrable (fun x => p * x ^ 2 + a ^ 2 * S.indicator (fun _ => (1:ℝ)) x - a ^ 2 * p)
      (gaussianReal 0 v) :=
    (((integrable_sq_g v).const_mul p).add (hint2.const_mul (a ^ 2))).sub (integrable_const (a ^ 2 * p))
  have h1 := integral_mono hint1 hg hpt
  have h2 : ∫ x, (p * x ^ 2 + a ^ 2 * S.indicator (fun _ => (1:ℝ)) x - a ^ 2 * p) ∂(gaussianReal 0 v)
      = p * v := by
    have hB : Integrable (fun x : ℝ => p * x ^ 2) (gaussianReal 0 v) := (integrable_sq_g v).const_mul p
    have hC : Integrable (fun x => a ^ 2 * S.indicator (fun _ => (1:ℝ)) x) (gaussianReal 0 v) :=
      hint2.const_mul (a ^ 2)
    have hA : Integrable (fun x => p * x ^ 2 + a ^ 2 * S.indicator (fun _ => (1:ℝ)) x)
      (gaussianReal 0 v) := hB.add hC
    rw [integral_sub hA (integrable_const _), integral_add hB hC,
      integral_const_mul, integral_const_mul, second_moment, ← hp]
    simp
  have : mI v a = ∫ x, S.indicator (fun x => x ^ 2) x ∂(gaussianReal 0 v) := rfl
  rw [this]; linarith

lemma mI_le_pdf (v : ℝ≥0) (hv : v ≠ 0) {a : ℝ} (ha : 0 ≤ a) :
    mI v a ≤ gaussianPDFReal 0 v 0 * (2 * a ^ 3 / 3) := by
  unfold mI
  rw [integral_gaussianReal_eq_integral_smul hv]
  have h1 : ∀ x, gaussianPDFReal 0 v x • (Set.Icc (-a) a).indicator (fun x => x ^ 2) x =
      (Set.Icc (-a) a).indicator (fun x => gaussianPDFReal 0 v x * x ^ 2) x := by
    intro x; by_cases hx : x ∈ Set.Icc (-a) a <;> simp [hx]
  simp_rw [h1]
  rw [integral_indicator measurableSet_Icc]
  have h2 : ∫ x in Set.Icc (-a) a, gaussianPDFReal 0 v x * x ^ 2 ≤
      ∫ x in Set.Icc (-a) a, gaussianPDFReal 0 v 0 * x ^ 2 := by
    apply setIntegral_mono_on _ _ measurableSet_Icc
    · intro x _
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg x)
      apply pdf_anti; nlinarith [sq_nonneg x]
    · apply ContinuousOn.integrableOn_Icc
      apply Continuous.continuousOn
      have : Continuous (gaussianPDFReal 0 v) := by
        rw [gaussianPDFReal_def]; fun_prop
      fun_prop
    · exact (by fun_prop : Continuous fun x : ℝ => gaussianPDFReal 0 v 0 * x ^ 2).continuousOn.integrableOn_Icc
  refine h2.trans (le_of_eq ?_)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  rw [intervalIntegral.integral_const_mul, integral_pow]
  ring

/-- combined: second moment on the interval is at most 4/5 a^2 p -/
lemma mI_le (v : ℝ≥0) (hv : v ≠ 0) {a : ℝ} (ha : 0 ≤ a) :
    mI v a ≤ 4 / 5 * a ^ 2 * pI v a := by
  have hvpos : (0:ℝ) < v := by
    have := (NNReal.coe_pos).mpr (pos_iff_ne_zero.mpr hv); exact this
  by_cases hT : 5 / 4 * (v:ℝ) ≤ a ^ 2
  · have := mI_le_var v ha
    have hp := pI_nonneg v a
    nlinarith
  · push Not at hT
    have h1 := mI_le_pdf v hv ha
    have h2 := pI_ge v hv ha
    rw [pdf_eq v a] at h2
    have he : rexp (-a ^ 2 / (2 * v)) ≥ 5 / 12 := by
      have : -a ^ 2 / (2 * (v:ℝ)) ≥ -5 / 8 := by
        rw [ge_iff_le, le_div_iff₀ (by positivity)]; nlinarith
      have h3 : rexp (-5/8) ≥ 5 / 12 := by
        have := Real.add_one_le_exp (-5/16 : ℝ)
        have h5 : rexp (-5/8) = rexp (-5/16) * rexp (-5/16) := by rw [← Real.exp_add]; norm_num
        rw [h5]; nlinarith
      exact le_trans h3 (Real.exp_le_exp.mpr this)
    have hpdf := gaussianPDFReal_nonneg 0 v 0
    -- p ≥ 2a pdf0 * 5/12 ; mI ≤ pdf0 2a^3/3 = a^2/3 * 2a pdf0 ≤ a^2/3 * 12/5 p = 4/5 a^2 p
    have h4 : 2 * a * gaussianPDFReal 0 v 0 * (5 / 12) ≤ pI v a := by
      calc 2 * a * gaussianPDFReal 0 v 0 * (5 / 12) ≤ 2 * a * (gaussianPDFReal 0 v 0 * rexp (-a ^ 2 / (2 * v))) := by
            have : 0 ≤ 2 * a * gaussianPDFReal 0 v 0 := by positivity
            nlinarith
        _ ≤ pI v a := h2
    have : gaussianPDFReal 0 v 0 * (2 * a ^ 3 / 3) ≤ 4 / 5 * a ^ 2 * pI v a := by
      have : 0 ≤ a ^ 2 := sq_nonneg a
      nlinarith
    linarith

/-- Gaussian tail outside the interval -/
lemma pI_tail (v : ℝ≥0) (hv : v ≠ 0) {a : ℝ} (ha : 0 ≤ a) :
    1 - 2 * rexp (-a ^ 2 / (2 * v)) ≤ pI v a := by
  have hvpos : (0:ℝ) < v := (NNReal.coe_pos).mpr (pos_iff_ne_zero.mpr hv)
  set ν := gaussianReal 0 v
  have hmgf : ∀ t, mgf id ν t = rexp (v * t ^ 2 / 2) := by
    intro t; rw [mgf_id_gaussianReal]; simp
  have hup : ν.real {x | a ≤ x} ≤ rexp (-a ^ 2 / (2 * v)) := by
    have h := measure_ge_le_exp_mul_mgf (X := id) (μ := ν) (t := a / v) a (by positivity)
      (integrable_exp_mul_gaussianReal _)
    rw [hmgf] at h
    simp only [id] at h
    refine h.trans (le_of_eq ?_)
    rw [← Real.exp_add]; congr 1; field_simp; ring
  have hlo : ν.real {x | x ≤ -a} ≤ rexp (-a ^ 2 / (2 * v)) := by
    have h := measure_le_le_exp_mul_mgf (X := id) (μ := ν) (t := -a / v) (-a) (by
      have : -a / (v:ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hvpos.le
      exact this) (integrable_exp_mul_gaussianReal _)
    rw [hmgf] at h
    simp only [id] at h
    refine h.trans (le_of_eq ?_)
    rw [← Real.exp_add]; congr 1; field_simp; ring
  have hcov : (Set.Icc (-a) a)ᶜ ⊆ {x | a ≤ x} ∪ {x | x ≤ -a} := by
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hx
    rcases hx with hx | hx
    · right; simp; linarith
    · left; simp; linarith
  have h1 : ν.real (Set.Icc (-a) a)ᶜ ≤ ν.real {x | a ≤ x} + ν.real {x | x ≤ -a} :=
    (measureReal_mono hcov).trans (measureReal_union_le _ _)
  have h2 : ν.real (Set.Icc (-a) a)ᶜ = 1 - pI v a := by
    rw [measureReal_compl measurableSet_Icc]; simp [pI, ν]
  linarith

end
end OMA.Aux172

namespace OMA.Aux172
open OMA.S_mo_172315
noncomputable section

def vv (α : ℝ) (j : ℕ) : ℝ≥0 := Real.toNNReal ((((j+1:ℕ):ℝ))^(-α))

lemma vv_ne (α : ℝ) (j : ℕ) : vv α j ≠ 0 := by
  unfold vv; intro h
  rw [Real.toNNReal_eq_zero] at h
  have : (0:ℝ) < (((j+1:ℕ):ℝ))^(-α) := Real.rpow_pos_of_pos (by positivity) _
  linarith

lemma vv_coe (α : ℝ) (j : ℕ) : (vv α j : ℝ) = (((j+1:ℕ):ℝ))^(-α) := by
  unfold vv; rw [Real.coe_toNNReal _ (Real.rpow_nonneg (by positivity) _)]

def proj (N : ℕ) (x : Coordinates) : Fin N → ℝ := fun i => x i.val

lemma measurable_proj (N : ℕ) : Measurable (proj N) :=
  measurable_pi_lambda _ (fun i => measurable_pi_apply _)

def PN (α : ℝ) (N : ℕ) : Measure (Fin N → ℝ) := Measure.pi (fun i : Fin N => gaussianReal 0 (vv α i.val))

instance (α : ℝ) (N : ℕ) : IsProbabilityMeasure (PN α N) := by unfold PN; infer_instance

lemma cyl {α : ℝ} {μ : Measure Coordinates} (hμ : GaussianCoordinates α μ) (N : ℕ)
    {E : Set (Fin N → ℝ)} (hE : MeasurableSet E) : μ (proj N ⁻¹' E) = PN α N E := by
  rw [← Measure.map_apply (measurable_proj N) hE]
  unfold PN proj; rw [hμ N]; rfl

lemma cyl_real {α : ℝ} {μ : Measure Coordinates} (hμ : GaussianCoordinates α μ) (N : ℕ)
    {E : Set (Fin N → ℝ)} (hE : MeasurableSet E) : μ.real (proj N ⁻¹' E) = (PN α N).real E := by
  simp [Measure.real, cyl hμ N hE]

def boxF (N : ℕ) (a : ℕ → ℝ) : Set (Fin N → ℝ) := Set.univ.pi (fun i : Fin N => Set.Icc (-a i) (a i))

lemma boxF_meas (N : ℕ) (a : ℕ → ℝ) : MeasurableSet (boxF N a) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Icc)

lemma PN_boxF (α : ℝ) (N : ℕ) (a : ℕ → ℝ) :
    (PN α N).real (boxF N a) = ∏ j ∈ Finset.range N, pI (vv α j) (a j) := by
  unfold PN boxF
  rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  rw [Fin.prod_univ_eq_prod_range (fun j => ((gaussianReal 0 (vv α j)) (Set.Icc (-a j) (a j))).toReal) N]
  rfl

lemma mem_boxF {N : ℕ} {a : ℕ → ℝ} {x : Coordinates} :
    proj N x ∈ boxF N a ↔ ∀ j < N, |x j| ≤ a j := by
  unfold boxF proj
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]
  constructor
  · intro h j hj; exact abs_le.mpr (h ⟨j, hj⟩)
  · intro h i; exact abs_le.mp (h i.val i.isLt)

/-- Markov step in finite dimension -/
lemma markov_box (α : ℝ) (N : ℕ) (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j) (T : Finset (Fin N)) :
    ∫ y, (boxF N a).indicator (fun y => ∑ i ∈ T, (y i) ^ 2) y ∂(PN α N) ≤
      (4 / 5 * ∑ i ∈ T, (a i) ^ 2) * ∏ j ∈ Finset.range N, pI (vv α j) (a j) := by
  classical
  set h : Fin N → Fin N → ℝ → ℝ := fun i l x =>
    if l = i then (Set.Icc (-a l) (a l)).indicator (fun x => x ^ 2) x
    else (Set.Icc (-a l) (a l)).indicator (fun _ => (1:ℝ)) x with hh
  have hpt : ∀ y, (boxF N a).indicator (fun y => ∑ i ∈ T, (y i) ^ 2) y =
      ∑ i ∈ T, ∏ l, h i l (y l) := by
    intro y
    by_cases hy : y ∈ boxF N a
    · rw [Set.indicator_of_mem hy]
      apply Finset.sum_congr rfl
      intro i _
      have hy' : ∀ l : Fin N, y l ∈ Set.Icc (-a l) (a l) := fun l => hy l (Set.mem_univ _)
      rw [Finset.prod_eq_single i]
      · simp [hh, Set.indicator_of_mem (hy' i)]
      · intro l _ hl; simp [hh, hl, Set.indicator_of_mem (hy' l)]
      · simp
    · rw [Set.indicator_of_notMem hy]
      have : ∃ l : Fin N, y l ∉ Set.Icc (-a l) (a l) := by
        by_contra hc; push Not at hc
        exact hy (fun l _ => hc l)
      obtain ⟨l, hl⟩ := this
      symm; apply Finset.sum_eq_zero
      intro i _
      apply Finset.prod_eq_zero (Finset.mem_univ l)
      by_cases hli : l = i
      · subst hli; simp [hh, Set.indicator_of_notMem hl]
      · simp [hh, hli, Set.indicator_of_notMem hl]
  have hint : ∀ i l, Integrable (h i l) (gaussianReal 0 (vv α l.val)) := by
    intro i l
    by_cases hli : l = i
    · simp only [hh, hli, if_true]
      exact (integrable_sq_g _).indicator measurableSet_Icc
    · simp only [hh, hli, if_false]
      exact (integrable_const (1:ℝ)).indicator measurableSet_Icc
  simp_rw [hpt]
  rw [integral_finsetSum]
  · have hterm : ∀ i ∈ T, ∫ y, ∏ l, h i l (y l) ∂(PN α N) ≤
        4 / 5 * (a i) ^ 2 * ∏ j ∈ Finset.range N, pI (vv α j) (a j) := by
      intro i _
      unfold PN
      rw [integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun l => h i l)]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      have hP : ∏ j ∈ Finset.range N, pI (vv α j) (a j) = ∏ l : Fin N, pI (vv α l.val) (a l.val) :=
        (Fin.prod_univ_eq_prod_range (fun j => pI (vv α j) (a j)) N).symm
      rw [hP, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      have he : ∏ l ∈ Finset.univ.erase i, ∫ x, h i l x ∂(gaussianReal 0 (vv α l.val)) =
          ∏ l ∈ Finset.univ.erase i, pI (vv α l.val) (a l.val) := by
        apply Finset.prod_congr rfl
        intro l hl
        have hli : l ≠ i := Finset.ne_of_mem_erase hl
        simp only [hh, hli, if_false]
        rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one]; rfl
      rw [he]
      have hi : ∫ x, h i i x ∂(gaussianReal 0 (vv α i.val)) = mI (vv α i.val) (a i.val) := by
        simp only [hh, if_true]; rfl
      rw [hi]
      have hm := mI_le (vv α i.val) (vv_ne α _) (ha i.val)
      have hnn : 0 ≤ ∏ l ∈ Finset.univ.erase i, pI (vv α l.val) (a l.val) :=
        Finset.prod_nonneg (fun _ _ => pI_nonneg _ _)
      calc mI (vv α i.val) (a i.val) * ∏ l ∈ Finset.univ.erase i, pI (vv α l.val) (a l.val)
          ≤ (4 / 5 * a i.val ^ 2 * pI (vv α i.val) (a i.val)) *
              ∏ l ∈ Finset.univ.erase i, pI (vv α l.val) (a l.val) :=
            mul_le_mul_of_nonneg_right hm hnn
        _ = _ := by ring
    calc ∑ i ∈ T, ∫ y, ∏ l, h i l (y l) ∂(PN α N)
        ≤ ∑ i ∈ T, 4 / 5 * (a i) ^ 2 * ∏ j ∈ Finset.range N, pI (vv α j) (a j) :=
          Finset.sum_le_sum hterm
      _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]
  · intro i _
    unfold PN
    exact Integrable.fintype_prod (f := fun l => h i l) (fun l => hint i l)

end
end OMA.Aux172

namespace OMA.Aux172
open OMA.S_mo_172315
noncomputable section

lemma finite_good (α : ℝ) (N : ℕ) (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j) (T : Finset (Fin N)) {L : ℝ}
    (hL : 0 < L) (hs : 4 / 5 * ∑ i ∈ T, (a i) ^ 2 ≤ 14 / 15 * L) :
    1 / 15 * ∏ j ∈ Finset.range N, pI (vv α j) (a j) ≤
      (PN α N).real (boxF N a ∩ {y | ∑ i ∈ T, (y i) ^ 2 ≤ L}) := by
  set P := PN α N
  set Q := ∏ j ∈ Finset.range N, pI (vv α j) (a j)
  have hQ : 0 ≤ Q := Finset.prod_nonneg (fun _ _ => pI_nonneg _ _)
  have hmeasS : Measurable (fun y : Fin N → ℝ => ∑ i ∈ T, (y i) ^ 2) := by fun_prop
  have hsplit := measureReal_inter_add_sdiff (μ := P) (s := boxF N a)
    (measurableSet_le hmeasS measurable_const) (t := {y | ∑ i ∈ T, (y i) ^ 2 ≤ L})
  have hB : P.real (boxF N a) = Q := PN_boxF α N a
  set f := (boxF N a).indicator (fun y : Fin N → ℝ => ∑ i ∈ T, (y i) ^ 2)
  have hf0 : 0 ≤ᵐ[P] f := ae_of_all _ (fun y => Set.indicator_nonneg
    (fun y _ => Finset.sum_nonneg (fun i _ => sq_nonneg (y i))) y)
  have hfint : Integrable f P := by
    have hbd : ∀ y, ‖f y‖ ≤ ∑ i ∈ T, (a i) ^ 2 := by
      intro y
      simp only [f]
      by_cases hy : y ∈ boxF N a
      · rw [Set.indicator_of_mem hy, Real.norm_eq_abs, abs_of_nonneg
          (Finset.sum_nonneg (fun i _ => sq_nonneg (y i)))]
        apply Finset.sum_le_sum; intro i _
        have := hy i (Set.mem_univ _)
        have h1 := abs_le.mpr ⟨this.1, this.2⟩
        have := sq_abs (y i)
        nlinarith [abs_nonneg (y i)]
      · rw [Set.indicator_of_notMem hy]; simp
        exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
    refine Integrable.of_bound (C := ∑ i ∈ T, (a i) ^ 2) ?_ (ae_of_all _ hbd)
    exact ((hmeasS.indicator (boxF_meas N a))).aestronglyMeasurable
  have hM := mul_meas_ge_le_integral_of_nonneg hf0 hfint L
  have hMk := markov_box α N a ha T
  have hsub : boxF N a \ {y | ∑ i ∈ T, (y i) ^ 2 ≤ L} ⊆ {y | L ≤ f y} := by
    intro y hy
    simp only [Set.mem_diff, Set.mem_setOf_eq, not_le] at hy
    simp only [Set.mem_setOf_eq, f, Set.indicator_of_mem hy.1]; linarith [hy.2]
  have h3 : P.real (boxF N a \ {y | ∑ i ∈ T, (y i) ^ 2 ≤ L}) ≤ P.real {y | L ≤ f y} :=
    measureReal_mono hsub
  have h4 : L * P.real (boxF N a \ {y | ∑ i ∈ T, (y i) ^ 2 ≤ L}) ≤ 14 / 15 * L * Q := by
    have : ∫ x, f x ∂P ≤ (4 / 5 * ∑ i ∈ T, (a i) ^ 2) * Q := hMk
    nlinarith
  have h5 : P.real (boxF N a \ {y | ∑ i ∈ T, (y i) ^ 2 ≤ L}) ≤ 14 / 15 * Q := by
    have := (mul_le_mul_iff_of_pos_left hL).mp (by linarith : L * P.real (boxF N a \ {y | ∑ i ∈ T, (y i) ^ 2 ≤ L}) ≤ L * (14 / 15 * Q))
    exact this
  linarith

lemma count_small (r w : ℕ → ℝ) {K : ℝ} (hr : ∀ n, ∑ j ∈ Finset.range n, (r j) ^ 2 ≤ K) (m : ℕ)
    {c : ℝ} (hc : ∀ j < 2 * m, c ≤ w j) (hm : K < (m + 1) * c / 4) :
    m ≤ ((Finset.range (2 * m)).filter (fun j => (r j) ^ 2 ≤ w j / 4)).card := by
  classical
  by_contra hlt
  push Not at hlt
  set A := (Finset.range (2 * m)).filter (fun j => (r j) ^ 2 ≤ w j / 4)
  set B := (Finset.range (2 * m)).filter (fun j => ¬ (r j) ^ 2 ≤ w j / 4)
  have hcard := Finset.card_filter_add_card_filter_not (s := Finset.range (2 * m))
    (fun j => (r j) ^ 2 ≤ w j / 4)
  simp only [Finset.card_range] at hcard
  have hB : m + 1 ≤ B.card := by
    have : A.card + B.card = 2 * m := hcard
    omega
  have h1 : ∑ j ∈ B, (r j) ^ 2 ≤ ∑ j ∈ Finset.range (2 * m), (r j) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun j _ _ => sq_nonneg _)
  have h2 : ∑ j ∈ B, c / 4 ≤ ∑ j ∈ B, (r j) ^ 2 := by
    apply Finset.sum_le_sum; intro j hj
    simp only [B, Finset.mem_filter, Finset.mem_range, not_le] at hj
    have := hc j hj.1; linarith [hj.2]
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  have h3 : ((m:ℝ) + 1) * (c / 4) ≤ (B.card : ℝ) * (c / 4) := by
    have hc0 : 0 ≤ c / 4 ∨ c / 4 < 0 := le_or_gt 0 (c/4)
    rcases hc0 with hc0 | hc0
    · apply mul_le_mul_of_nonneg_right _ hc0
      exact_mod_cast hB
    · -- c < 0 contradicts hm since K ≥ 0
      have := hr 0; simp at this
      nlinarith
  have := hr (2 * m)
  nlinarith

def lam : ℝ := 21 / 20

lemma gain_one (v : ℝ≥0) (hv : v ≠ 0) {a : ℝ} (ha : 0 ≤ a) (hsmall : a ^ 2 ≤ (v:ℝ) / 4) :
    51 / 50 * pI v a ≤ pI v (lam * a) := by
  have hvpos : (0:ℝ) < v := (NNReal.coe_pos).mpr (pos_iff_ne_zero.mpr hv)
  have h1 := pI_gain v hv ha (l := lam) (by norm_num [lam])
  have h2 := pI_le v hv ha
  have h3 : gaussianPDFReal 0 v (lam * a) ≥ 43 / 50 * gaussianPDFReal 0 v 0 := by
    rw [pdf_eq v (lam * a)]
    have hp0 := gaussianPDFReal_nonneg 0 v 0
    have : rexp (-(lam * a) ^ 2 / (2 * v)) ≥ 43 / 50 := by
      have h4 : -(lam * a) ^ 2 / (2 * (v:ℝ)) ≥ -7 / 50 := by
        rw [ge_iff_le, le_div_iff₀ (by positivity)]; simp only [lam]; nlinarith
      have := Real.add_one_le_exp (-(lam * a) ^ 2 / (2 * (v:ℝ)))
      linarith
    nlinarith
  have hp0 := gaussianPDFReal_nonneg 0 v 0
  have : (lam - 1) * a * gaussianPDFReal 0 v (lam * a) ≥ 1 / 50 * pI v a := by
    simp only [lam] at *
    nlinarith
  linarith

lemma prod_gain (α : ℝ) (r : ℕ → ℝ) (hr : ∀ j, 0 ≤ r j) (N : ℕ) :
    (51 / 50 : ℝ) ^ ((Finset.range N).filter (fun j => (r j) ^ 2 ≤ (vv α j : ℝ) / 4)).card *
      ∏ j ∈ Finset.range N, pI (vv α j) (r j) ≤ ∏ j ∈ Finset.range N, pI (vv α j) (lam * r j) := by
  classical
  have : (51 / 50 : ℝ) ^ ((Finset.range N).filter (fun j => (r j) ^ 2 ≤ (vv α j : ℝ) / 4)).card =
      ∏ j ∈ Finset.range N, (if (r j) ^ 2 ≤ (vv α j : ℝ) / 4 then (51 / 50 : ℝ) else 1) := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rw [this, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro j _; split_ifs <;> nlinarith [pI_nonneg (vv α j) (r j)]
  · intro j _
    split_ifs with h
    · exact gain_one _ (vv_ne α j) (hr j) h
    · rw [one_mul]; exact pI_mono _ (by have := hr j; simp only [lam]; nlinarith)

end
end OMA.Aux172

namespace OMA.Aux172
open OMA.S_mo_172315
noncomputable section

lemma sum_fin_filter (M n : ℕ) (hn : n ≤ M) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < n), f i.val = ∑ j ∈ Finset.range n, f j := by
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun j => if j < n then f j else 0) M,
    ← Finset.sum_filter]
  congr 1
  ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega

def Gset (n : ℕ) (a : ℕ → ℝ) (L : ℝ) (N : ℕ) : Set Coordinates :=
  proj (n + N) ⁻¹' (boxF (n + N) a ∩
    {y | ∑ i ∈ Finset.univ.filter (fun i : Fin (n + N) => i.val < n), (y i) ^ 2 ≤ L})

lemma mem_Gset {n : ℕ} {a : ℕ → ℝ} {L : ℝ} {N : ℕ} {x : Coordinates} :
    x ∈ Gset n a L N ↔ (∀ j < n + N, |x j| ≤ a j) ∧ ∑ j ∈ Finset.range n, (x j) ^ 2 ≤ L := by
  unfold Gset
  rw [Set.mem_preimage, Set.mem_inter_iff, mem_boxF]
  simp only [Set.mem_setOf_eq]
  have := sum_fin_filter (n + N) n (by omega) (fun j => (x j) ^ 2)
  simp only [proj]
  rw [this]

lemma Gset_meas (n : ℕ) (a : ℕ → ℝ) (L : ℝ) (N : ℕ) : MeasurableSet (Gset n a L N) := by
  unfold Gset
  apply measurable_proj _
  apply (boxF_meas _ a).inter
  apply measurableSet_le _ measurable_const
  fun_prop

lemma ball_bound {α : ℝ} {μ : Measure Coordinates} [IsProbabilityMeasure μ]
    (hμ : GaussianCoordinates α μ) (hα : 1 < α) {k : ℝ} (hk : 0 < k) {r : ℕ → ℝ} (hB : Budget k r)
    (m : ℕ) (hm : k ^ 2 < (m + 1) * (((2 * m : ℕ) : ℝ)) ^ (-α) / 4) :
    μ.real (box r) ≤ 15 * (50 / 51) ^ m * μ.real (ball k) := by
  obtain ⟨hr0, hrs⟩ := hB
  set s : ℕ → ℝ := fun n => ∑ j ∈ Finset.range n, (r j) ^ 2 with hs_def
  have hsmono : Monotone s := by
    intro p q hpq
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hpq)
      (fun j _ _ => sq_nonneg _)
  have hbdd : BddAbove (Set.range s) := ⟨k ^ 2, by rintro _ ⟨n, rfl⟩; exact hrs n⟩
  set L := ⨆ n, s n
  have hle : ∀ n, s n ≤ L := fun n => le_ciSup hbdd n
  have htend := tendsto_atTop_ciSup hsmono hbdd
  have hk2 : 0 < k ^ 2 := by positivity
  set ε := k ^ 2 / 50
  have hev : ∀ᶠ n in Filter.atTop, L - ε < s n :=
    htend.eventually (Ioi_mem_nhds (by linarith [show 0 < ε by positivity]))
  obtain ⟨n₁, hn₁⟩ := Filter.eventually_atTop.mp hev
  set n := max n₁ (2 * m)
  have hn : L - ε < s n := hn₁ n (le_max_left _ _)
  set a : ℕ → ℝ := fun j => lam * r j
  have ha0 : ∀ j, 0 ≤ a j := fun j => mul_nonneg (by norm_num [lam]) (hr0 j)
  set θK := 19 / 20 * k ^ 2
  -- intersection lies in the ball
  have hsub : (⋂ N, Gset n a θK N) ⊆ ball k := by
    intro x hx
    rw [Set.mem_iInter] at hx
    have hbox : ∀ j, |x j| ≤ a j := fun j => (mem_Gset.mp (hx (j + 1))).1 j (by omega)
    have hsum : ∑ j ∈ Finset.range n, (x j) ^ 2 ≤ θK := (mem_Gset.mp (hx 0)).2
    have hxa : ∀ j, (x j) ^ 2 ≤ lam ^ 2 * (r j) ^ 2 := by
      intro j
      have h1 := hbox j
      have : lam ^ 2 * (r j) ^ 2 = (a j) ^ 2 := by simp only [a]; ring
      rw [this, ← sq_abs (x j)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    refine ⟨θK + lam ^ 2 * ε, ?_, ?_⟩
    · simp only [θK, ε, lam]; nlinarith
    · intro M
      rcases le_total M n with hM | hM
      · have : ∑ j ∈ Finset.range M, (x j) ^ 2 ≤ ∑ j ∈ Finset.range n, (x j) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hM)
            (fun j _ _ => sq_nonneg _)
        have : 0 ≤ lam ^ 2 * ε := by positivity
        linarith
      · rw [← Finset.sum_range_add_sum_Ico _ hM]
        have h1 : ∑ j ∈ Finset.Ico n M, (x j) ^ 2 ≤ lam ^ 2 * (s M - s n) := by
          have : s M - s n = ∑ j ∈ Finset.Ico n M, (r j) ^ 2 := by
            simp only [hs_def]; rw [← Finset.sum_range_add_sum_Ico _ hM]; ring
          rw [this, Finset.mul_sum]
          exact Finset.sum_le_sum (fun j _ => hxa j)
        have h2 : s M - s n ≤ ε := by linarith [hle M]
        have : lam ^ 2 * (s M - s n) ≤ lam ^ 2 * ε := mul_le_mul_of_nonneg_left h2 (by positivity)
        linarith
  -- counting
  have hcount : m ≤ ((Finset.range (2 * m)).filter (fun j => (r j) ^ 2 ≤ (vv α j : ℝ) / 4)).card := by
    apply count_small r (fun j => (vv α j : ℝ)) hrs m (c := (((2 * m : ℕ) : ℝ)) ^ (-α)) _ hm
    intro j hj
    simp only [vv_coe]
    apply Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast hj) (by linarith)
  -- lower bound for each G
  set Bd := 1 / 15 * ((51 / 50 : ℝ) ^ m * μ.real (box r))
  have hG : ∀ N, Bd ≤ μ.real (Gset n a θK N) := by
    intro N
    unfold Gset
    rw [cyl_real hμ _ ((boxF_meas _ a).inter (measurableSet_le (by fun_prop) measurable_const))]
    have hfg := finite_good α (n + N) a ha0 (Finset.univ.filter (fun i : Fin (n + N) => i.val < n))
      (L := θK) (by positivity) (by
        rw [sum_fin_filter (n + N) n (by omega) (fun j => (a j) ^ 2)]
        have : ∑ j ∈ Finset.range n, (a j) ^ 2 = lam ^ 2 * s n := by
          simp only [a, hs_def, Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
        rw [this]
        have := hrs n
        simp only [θK, lam] at *; nlinarith)
    refine le_trans ?_ hfg
    have hpg := prod_gain α r hr0 (n + N)
    have hcard : m ≤ ((Finset.range (n + N)).filter (fun j => (r j) ^ 2 ≤ (vv α j : ℝ) / 4)).card :=
      hcount.trans (Finset.card_le_card (Finset.filter_subset_filter _
        (Finset.range_subset_range.mpr (by omega))))
    have hbox : μ.real (box r) ≤ ∏ j ∈ Finset.range (n + N), pI (vv α j) (r j) := by
      rw [← PN_boxF, ← cyl_real hμ _ (boxF_meas _ r)]
      apply measureReal_mono _ (measure_ne_top _ _)
      intro x hx
      rw [Set.mem_preimage, mem_boxF]
      intro j _; exact hx j
    have hP0 : 0 ≤ ∏ j ∈ Finset.range (n + N), pI (vv α j) (r j) :=
      Finset.prod_nonneg (fun _ _ => pI_nonneg _ _)
    have hpow : (51 / 50 : ℝ) ^ m ≤ (51 / 50 : ℝ) ^
        ((Finset.range (n + N)).filter (fun j => (r j) ^ 2 ≤ (vv α j : ℝ) / 4)).card :=
      pow_le_pow_right₀ (by norm_num) hcard
    have : (51 / 50 : ℝ) ^ m * μ.real (box r) ≤ ∏ j ∈ Finset.range (n + N), pI (vv α j) (a j) := by
      calc (51 / 50 : ℝ) ^ m * μ.real (box r)
          ≤ (51 / 50 : ℝ) ^ ((Finset.range (n + N)).filter (fun j => (r j) ^ 2 ≤ (vv α j : ℝ) / 4)).card *
              ∏ j ∈ Finset.range (n + N), pI (vv α j) (r j) :=
            mul_le_mul hpow hbox measureReal_nonneg (by positivity)
        _ ≤ _ := hpg
    simp only [Bd]; linarith
  have hanti : Antitone (fun N => Gset n a θK N) := by
    intro p q hpq x hx
    rw [mem_Gset] at hx ⊢
    exact ⟨fun j hj => hx.1 j (by omega), hx.2⟩
  have hinter := hanti.measure_iInter (μ := μ) (fun N => (Gset_meas n a θK N).nullMeasurableSet)
    ⟨0, measure_ne_top _ _⟩
  have hBd0 : 0 ≤ Bd := by simp only [Bd]; positivity
  have h1 : ENNReal.ofReal Bd ≤ μ (⋂ N, Gset n a θK N) := by
    rw [hinter]
    apply le_iInf; intro N
    rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
    exact hG N
  have h2 : Bd ≤ μ.real (ball k) := by
    rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)] at h1
    exact h1.trans (measureReal_mono hsub)
  have hpos : (0:ℝ) < (51 / 50) ^ m := by positivity
  have : (50 / 51 : ℝ) ^ m * (51 / 50) ^ m = 1 := by rw [← mul_pow]; norm_num
  simp only [Bd] at h2
  have hb := measureReal_nonneg (μ := μ) (s := box r)
  have hb' := measureReal_nonneg (μ := μ) (s := ball k)
  nlinarith

end
end OMA.Aux172

namespace OMA.Aux172
open OMA.S_mo_172315
noncomputable section

lemma tail_sum {τ : ℝ} (hτ : 1 < τ) {H : ℕ} (hH : 1 ≤ H) (n : ℕ) :
    ∑ j ∈ Finset.Ico H n, (((j + 1 : ℕ) : ℝ)) ^ (-τ) ≤ (H : ℝ) ^ (1 - τ) / (τ - 1) := by
  have hHpos : (0:ℝ) < H := by exact_mod_cast hH
  rcases le_total n H with hn | hn
  · rw [Finset.Ico_eq_empty_of_le hn, Finset.sum_empty]
    exact div_nonneg (Real.rpow_nonneg hHpos.le _) (by linarith)
  · have h := AntitoneOn.sum_le_integral_Ico (f := fun x : ℝ => x ^ (-τ)) hn (by
      intro x hx y hy hxy
      have hx0 : 0 < x := lt_of_lt_of_le hHpos hx.1
      exact Real.rpow_le_rpow_of_nonpos hx0 hxy (by linarith))
    refine h.trans ?_
    have hnpos : (0:ℝ) < n := lt_of_lt_of_le hHpos (by exact_mod_cast hn)
    rw [integral_rpow (Or.inr ⟨by linarith, by
      rw [Set.mem_uIcc]; push Not
      constructor <;> intro h <;> linarith⟩)]
    have : -τ + 1 = 1 - τ := by ring
    rw [this]
    have h1 : 0 ≤ (n:ℝ) ^ (1 - τ) := Real.rpow_nonneg hnpos.le _
    have : ((n:ℝ) ^ (1 - τ) - (H:ℝ) ^ (1 - τ)) / (1 - τ) = ((H:ℝ) ^ (1 - τ) - (n:ℝ) ^ (1 - τ)) / (τ - 1) := by
      rw [← neg_div_neg_eq]; ring_nf
    rw [this]
    apply div_le_div_of_nonneg_right _ (by linarith)
    linarith

lemma exp_le_one_sub {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2) : rexp (-2 * q) ≤ 1 - q := by
  have h1 : 1 + 2 * q ≤ rexp (2 * q) := by linarith [Real.add_one_le_exp (2 * q)]
  have h2 : rexp (-2 * q) = (rexp (2 * q))⁻¹ := by rw [← Real.exp_neg]; ring_nf
  rw [h2]
  have hpos : 0 < 1 + 2 * q := by linarith
  calc (rexp (2 * q))⁻¹ ≤ (1 + 2 * q)⁻¹ := inv_anti₀ hpos h1
    _ ≤ 1 - q := by
      rw [inv_le_iff_one_le_mul₀' hpos] <;> nlinarith

lemma head_sq (v : ℝ≥0) (hv : v ≠ 0) {a W : ℝ} (ha : 0 ≤ a) (hW : a ^ 2 / v ≤ W) :
    2 / π * rexp (-W) * (a ^ 2 / v) ≤ (pI v a) ^ 2 := by
  have hvpos : (0:ℝ) < v := (NNReal.coe_pos).mpr (pos_iff_ne_zero.mpr hv)
  have h1 := pI_ge v hv ha
  have hpdf : gaussianPDFReal 0 v a = (Real.sqrt (2 * π * v))⁻¹ * rexp (-a ^ 2 / (2 * v)) := by
    simp [gaussianPDFReal]
  rw [hpdf] at h1
  have h0 : 0 ≤ 2 * a * ((Real.sqrt (2 * π * v))⁻¹ * rexp (-a ^ 2 / (2 * v))) := by positivity
  have h2 : (2 * a * ((Real.sqrt (2 * π * v))⁻¹ * rexp (-a ^ 2 / (2 * v)))) ^ 2 ≤ (pI v a) ^ 2 :=
    pow_le_pow_left₀ h0 h1 2
  refine le_trans ?_ h2
  have hs : (Real.sqrt (2 * π * v)) ^ 2 = 2 * π * v := Real.sq_sqrt (by positivity)
  have he : (rexp (-a ^ 2 / (2 * v))) ^ 2 = rexp (-(a ^ 2 / v)) := by
    rw [← Real.exp_nat_mul]; congr 1; field_simp; ring
  have hW' : rexp (-W) ≤ rexp (-(a ^ 2 / v)) := Real.exp_le_exp.mpr (by linarith)
  have : (2 * a * ((Real.sqrt (2 * π * v))⁻¹ * rexp (-a ^ 2 / (2 * v)))) ^ 2 =
      2 / π * rexp (-(a ^ 2 / v)) * (a ^ 2 / v) := by
    rw [mul_pow, mul_pow, mul_pow, inv_pow, hs, he]; field_simp
  rw [this]
  have : 0 ≤ 2 / π * (a ^ 2 / v) := by positivity
  nlinarith

lemma tail_one (v : ℝ≥0) (hv : v ≠ 0) {a q : ℝ} (ha : 0 ≤ a) (hq : 2 * rexp (-a ^ 2 / (2 * v)) ≤ q)
    (hq2 : q ≤ 1 / 2) : rexp (-2 * q) ≤ pI v a := by
  have h1 := pI_tail v hv ha
  have h0 : 0 ≤ 2 * rexp (-a ^ 2 / (2 * v)) := by positivity
  calc rexp (-2 * q) ≤ rexp (-2 * (2 * rexp (-a ^ 2 / (2 * v)))) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ 1 - 2 * rexp (-a ^ 2 / (2 * v)) := exp_le_one_sub h0 (by linarith)
    _ ≤ pI v a := h1

end
end OMA.Aux172

namespace OMA.Aux172
open OMA.S_mo_172315
noncomputable section

lemma box_ge {α : ℝ} {μ : Measure Coordinates} [IsProbabilityMeasure μ]
    (hμ : GaussianCoordinates α μ) (r : ℕ → ℝ) (H : ℕ) {B : ℝ}
    (hB : ∀ n, H ≤ n → B ≤ ∏ j ∈ Finset.range n, pI (vv α j) (r j)) : B ≤ μ.real (box r) := by
  set G : ℕ → Set Coordinates := fun N => proj (H + N) ⁻¹' boxF (H + N) r
  have hanti : Antitone G := by
    intro p q hpq x hx
    simp only [G, Set.mem_preimage, mem_boxF] at hx ⊢
    intro j hj; exact hx j (by omega)
  have hinter := hanti.measure_iInter (μ := μ)
    (fun N => (measurable_proj _ (boxF_meas _ r)).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩
  have heq : (⋂ N, G N) = box r := by
    ext x
    simp only [Set.mem_iInter, G, Set.mem_preimage, mem_boxF, box, Set.mem_setOf_eq]
    constructor
    · intro h j; exact h (j + 1) j (by omega)
    · intro h N j _; exact h j
  rcases le_or_gt B 0 with hB0 | hB0
  · exact hB0.trans measureReal_nonneg
  have h1 : ENNReal.ofReal B ≤ μ (box r) := by
    rw [← heq, hinter]
    apply le_iInf; intro N
    rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
    have := cyl_real hμ (H + N) (boxF_meas (H + N) r)
    simp only [G]
    rw [← measureReal_def, this, PN_boxF]
    exact hB (H + N) (by omega)
  rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)] at h1
  exact h1

def Dα (α : ℝ) : ℝ := 4 / (α - 1) + 16 / (α - 1) ^ 2

def rr (α k : ℝ) (H : ℕ) (j : ℕ) : ℝ :=
  if j < H then k / Real.sqrt (2 * H)
  else Real.sqrt ((vv α j : ℝ) * (4 + 4 * Real.log (((j + 1 : ℕ) : ℝ) / H)))

lemma log_ratio_nonneg {H j : ℕ} (hH : 1 ≤ H) (hj : H ≤ j) :
    0 ≤ Real.log (((j + 1 : ℕ) : ℝ) / H) := by
  apply Real.log_nonneg
  rw [le_div_iff₀ (by exact_mod_cast hH)]
  push_cast; norm_cast; omega

lemma tail_term {α : ℝ} (hα : 1 < α) {H : ℕ} (hH : 1 ≤ H) {j : ℕ} (hj : H ≤ j) :
    (vv α j : ℝ) * (4 + 4 * Real.log (((j + 1 : ℕ) : ℝ) / H)) ≤
      4 * (((j + 1 : ℕ) : ℝ)) ^ (-α) +
        8 / (α - 1) * (H : ℝ) ^ (-((α - 1) / 2)) * (((j + 1 : ℕ) : ℝ)) ^ (-(α - (α - 1) / 2)) := by
  have hHpos : (0:ℝ) < H := by exact_mod_cast hH
  have hjpos : (0:ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
  have hε : 0 < (α - 1) / 2 := by linarith
  rw [vv_coe]
  have hlog := Real.log_le_rpow_div (x := ((j + 1 : ℕ) : ℝ) / H) (by positivity) hε
  rw [Real.div_rpow hjpos.le hHpos.le] at hlog
  have hv0 : 0 ≤ (((j + 1 : ℕ) : ℝ)) ^ (-α) := Real.rpow_nonneg hjpos.le _
  have key : (((j + 1 : ℕ) : ℝ)) ^ (-α) * ((((j + 1 : ℕ) : ℝ)) ^ ((α - 1) / 2) / (H:ℝ) ^ ((α - 1) / 2) / ((α - 1) / 2))
      = 2 / (α - 1) * (H : ℝ) ^ (-((α - 1) / 2)) * (((j + 1 : ℕ) : ℝ)) ^ (-(α - (α - 1) / 2)) := by
    rw [Real.rpow_neg hHpos.le]
    have : (((j + 1 : ℕ) : ℝ)) ^ (-(α - (α - 1) / 2)) =
        (((j + 1 : ℕ) : ℝ)) ^ (-α) * (((j + 1 : ℕ) : ℝ)) ^ ((α - 1) / 2) := by
      rw [← Real.rpow_add hjpos]; ring_nf
    rw [this]
    have : (α - 1) ≠ 0 := by linarith
    have : (H:ℝ) ^ ((α - 1) / 2) ≠ 0 := (Real.rpow_pos_of_pos hHpos _).ne'
    field_simp
  calc (((j + 1 : ℕ) : ℝ)) ^ (-α) * (4 + 4 * Real.log (((j + 1 : ℕ) : ℝ) / H))
      = 4 * (((j + 1 : ℕ) : ℝ)) ^ (-α) + 4 * ((((j + 1 : ℕ) : ℝ)) ^ (-α) * Real.log (((j + 1 : ℕ) : ℝ) / H)) := by ring
    _ ≤ 4 * (((j + 1 : ℕ) : ℝ)) ^ (-α) + 4 * ((((j + 1 : ℕ) : ℝ)) ^ (-α) *
          ((((j + 1 : ℕ) : ℝ)) ^ ((α - 1) / 2) / (H:ℝ) ^ ((α - 1) / 2) / ((α - 1) / 2))) := by
        have := mul_le_mul_of_nonneg_left hlog hv0
        linarith
    _ = _ := by rw [key]; ring

lemma rr_budget {α k : ℝ} (hα : 1 < α) (hk : 0 < k) {H : ℕ} (hH : 1 ≤ H)
    (hW : Dα α ≤ k ^ 2 * (H : ℝ) ^ (α - 1) / 2) : Budget k (rr α k H) := by
  have hHpos : (0:ℝ) < H := by exact_mod_cast hH
  have hδ : 0 < α - 1 := by linarith
  constructor
  · intro j; unfold rr; split_ifs
    · exact div_nonneg hk.le (Real.sqrt_nonneg _)
    · exact Real.sqrt_nonneg _
  · intro n
    have hmono : ∑ j ∈ Finset.range n, (rr α k H j) ^ 2 ≤
        ∑ j ∈ Finset.range (max n H), (rr α k H j) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (le_max_left _ _))
        (fun j _ _ => sq_nonneg _)
    refine hmono.trans ?_
    rw [← Finset.sum_range_add_sum_Ico _ (le_max_right n H)]
    have hhead : ∑ j ∈ Finset.range H, (rr α k H j) ^ 2 = k ^ 2 / 2 := by
      have : ∀ j ∈ Finset.range H, (rr α k H j) ^ 2 = k ^ 2 / (2 * H) := by
        intro j hj
        rw [Finset.mem_range] at hj
        simp only [rr, hj, if_true]
        rw [div_pow, Real.sq_sqrt (by positivity)]
      rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp
    have htail : ∑ j ∈ Finset.Ico H (max n H), (rr α k H j) ^ 2 ≤ k ^ 2 / 2 := by
      have h1 : ∀ j ∈ Finset.Ico H (max n H), (rr α k H j) ^ 2 ≤
          4 * (((j + 1 : ℕ) : ℝ)) ^ (-α) +
            8 / (α - 1) * (H : ℝ) ^ (-((α - 1) / 2)) * (((j + 1 : ℕ) : ℝ)) ^ (-(α - (α - 1) / 2)) := by
        intro j hj
        rw [Finset.mem_Ico] at hj
        have hnot : ¬ j < H := by omega
        simp only [rr, hnot, if_false]
        rw [Real.sq_sqrt (mul_nonneg (NNReal.coe_nonneg _) (by
          have := log_ratio_nonneg hH hj.1; linarith))]
        exact tail_term hα hH hj.1
      refine (Finset.sum_le_sum h1).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have s1 := tail_sum hα hH (max n H)
      have s2 := tail_sum (τ := α - (α - 1) / 2) (by linarith) hH (max n H)
      have hc : 0 ≤ 8 / (α - 1) * (H : ℝ) ^ (-((α - 1) / 2)) := by positivity
      have e1 : (H:ℝ) ^ (1 - α) = ((H:ℝ) ^ (α - 1))⁻¹ := by
        rw [← Real.rpow_neg hHpos.le]; ring_nf
      have e2 : (H : ℝ) ^ (-((α - 1) / 2)) * (H:ℝ) ^ (1 - (α - (α - 1) / 2)) = ((H:ℝ) ^ (α - 1))⁻¹ := by
        rw [← Real.rpow_add hHpos, ← Real.rpow_neg hHpos.le]; ring_nf
      have hHd : 0 < (H:ℝ) ^ (α - 1) := Real.rpow_pos_of_pos hHpos _
      calc 4 * ∑ j ∈ Finset.Ico H (max n H), (((j + 1 : ℕ) : ℝ)) ^ (-α) +
            8 / (α - 1) * (H : ℝ) ^ (-((α - 1) / 2)) *
              ∑ j ∈ Finset.Ico H (max n H), (((j + 1 : ℕ) : ℝ)) ^ (-(α - (α - 1) / 2))
          ≤ 4 * ((H : ℝ) ^ (1 - α) / (α - 1)) +
            8 / (α - 1) * (H : ℝ) ^ (-((α - 1) / 2)) *
              ((H : ℝ) ^ (1 - (α - (α - 1) / 2)) / (α - (α - 1) / 2 - 1)) := by
            have := mul_le_mul_of_nonneg_left s2 hc
            linarith
        _ = Dα α * ((H:ℝ) ^ (α - 1))⁻¹ := by
            have : (8 / (α - 1) * (H : ℝ) ^ (-((α - 1) / 2)) *
              ((H : ℝ) ^ (1 - (α - (α - 1) / 2)) / (α - (α - 1) / 2 - 1))) =
              8 / (α - 1) / (α - (α - 1) / 2 - 1) *
                ((H : ℝ) ^ (-((α - 1) / 2)) * (H:ℝ) ^ (1 - (α - (α - 1) / 2))) := by ring
            rw [this, e2, e1, Dα]
            have hne : α - 1 ≠ 0 := by linarith
            have e3 : α - (α - 1) / 2 - 1 = (α - 1) / 2 := by ring
            rw [e3]
            field_simp; ring
        _ ≤ k ^ 2 / 2 := by
            rw [← div_eq_mul_inv, div_le_iff₀ hHd]; linarith
    linarith

end
end OMA.Aux172

namespace OMA.Aux172
open OMA.S_mo_172315
noncomputable section

lemma fact_rpow_ge {α : ℝ} (hα : 0 ≤ α) (H : ℕ) :
    ((H:ℝ) ^ α * rexp (-α)) ^ H ≤ ∏ j ∈ Finset.range H, (((j + 1 : ℕ) : ℝ)) ^ α := by
  rw [Real.finsetProd_rpow _ _ (fun j _ => by positivity)]
  have hprod : ∏ j ∈ Finset.range H, (((j + 1 : ℕ) : ℝ)) = ((H.factorial : ℕ) : ℝ) := by
    rw [← Finset.prod_range_add_one_eq_factorial]; push_cast; rfl
  rw [hprod]
  have h1 := Real.pow_div_factorial_le_exp (x := (H:ℝ)) (by positivity) H
  have hf : (0:ℝ) < (H.factorial : ℕ) := by exact_mod_cast Nat.factorial_pos H
  have h2 : ((H:ℝ) / rexp 1) ^ H ≤ ((H.factorial : ℕ) : ℝ) := by
    rw [div_pow, ← Real.exp_nat_mul, mul_one, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hf] at h1; linarith
  have h3 := Real.rpow_le_rpow (by positivity) h2 hα
  refine le_trans (le_of_eq ?_) h3
  rw [← Real.rpow_pow_comm (by positivity), Real.div_rpow (by positivity) (by positivity),
    Real.exp_one_rpow, div_eq_mul_inv, ← Real.exp_neg]

lemma head_bound {α k : ℝ} (hα : 1 < α) (hk : 0 < k) {H : ℕ} (hH : 1 ≤ H) :
    (2 / π * rexp (-(k ^ 2 * (H : ℝ) ^ (α - 1) / 2)) * (k ^ 2 * (H : ℝ) ^ (α - 1) / 2) * rexp (-α)) ^ H ≤
      (∏ j ∈ Finset.range H, pI (vv α j) (rr α k H j)) ^ 2 := by
  set W := k ^ 2 * (H : ℝ) ^ (α - 1) / 2
  have hHpos : (0:ℝ) < H := by exact_mod_cast hH
  rw [← Finset.prod_pow]
  have hterm : ∀ j ∈ Finset.range H, 2 / π * rexp (-W) * (k ^ 2 / (2 * H)) * (((j + 1 : ℕ) : ℝ)) ^ α ≤
      (pI (vv α j) (rr α k H j)) ^ 2 := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hr : rr α k H j = k / Real.sqrt (2 * H) := by simp [rr, hj]
    rw [hr]
    have hjpos : (0:ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have ha2 : (k / Real.sqrt (2 * H)) ^ 2 / (vv α j : ℝ) = k ^ 2 / (2 * H) * (((j + 1 : ℕ) : ℝ)) ^ α := by
      rw [vv_coe, div_pow, Real.sq_sqrt (by positivity), Real.rpow_neg hjpos.le]
      field_simp
    have hle : (k / Real.sqrt (2 * H)) ^ 2 / (vv α j : ℝ) ≤ W := by
      rw [ha2]
      have h1 : (((j + 1 : ℕ) : ℝ)) ^ α ≤ (H:ℝ) ^ α :=
        Real.rpow_le_rpow hjpos.le (by exact_mod_cast hj) (by linarith)
      have h2 : (H:ℝ) ^ α = H * (H:ℝ) ^ (α - 1) := by
        rw [Real.rpow_sub hHpos, Real.rpow_one]; field_simp
      calc k ^ 2 / (2 * H) * (((j + 1 : ℕ) : ℝ)) ^ α ≤ k ^ 2 / (2 * H) * (H:ℝ) ^ α :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = W := by rw [h2]; simp only [W]; field_simp
    have := head_sq (vv α j) (vv_ne α j) (div_nonneg hk.le (Real.sqrt_nonneg _)) hle
    rw [ha2] at this
    linarith
  refine le_trans ?_ (Finset.prod_le_prod (fun j _ => by
    have : 0 ≤ (((j + 1 : ℕ) : ℝ)) ^ α := by positivity
    positivity) hterm)
  have hfa := fact_rpow_ge (α := α) (by linarith) H
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have e : 2 / π * rexp (-W) * W * rexp (-α) = (2 / π * rexp (-W) * (k ^ 2 / (2 * H))) * ((H:ℝ) ^ α * rexp (-α)) := by
    have h2 : (H:ℝ) ^ α = H * (H:ℝ) ^ (α - 1) := by
      rw [Real.rpow_sub hHpos, Real.rpow_one]; field_simp
    rw [h2]; simp only [W]; field_simp
  rw [e, mul_pow]
  apply mul_le_mul_of_nonneg_left hfa (by positivity)

lemma tail_bound {α k : ℝ} (hα : 1 < α) {H : ℕ} (hH : 1 ≤ H) (n : ℕ) :
    rexp (-(H:ℝ)) ≤ ∏ j ∈ Finset.Ico H n, pI (vv α j) (rr α k H j) := by
  have hHpos : (0:ℝ) < H := by exact_mod_cast hH
  have he2 : rexp (-2) ≤ 1 / 4 := by
    have h1 := Real.add_one_le_exp 1
    have : rexp 2 = rexp 1 * rexp 1 := by rw [← Real.exp_add]; norm_num
    rw [Real.exp_neg, this]
    rw [inv_le_comm₀ (by positivity) (by norm_num)]; nlinarith
  set q : ℕ → ℝ := fun j => 2 * rexp (-2) * (H:ℝ) ^ 2 / (((j + 1 : ℕ) : ℝ)) ^ 2
  have hq : ∀ j ∈ Finset.Ico H n, rexp (-2 * q j) ≤ pI (vv α j) (rr α k H j) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hnot : ¬ j < H := by omega
    have hjpos : (0:ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have hlog := log_ratio_nonneg hH hj.1
    have hv : (0:ℝ) < vv α j := by
      have := vv_ne α j; exact (NNReal.coe_pos).mpr (pos_iff_ne_zero.mpr this)
    have hr : rr α k H j = Real.sqrt ((vv α j : ℝ) * (4 + 4 * Real.log (((j + 1 : ℕ) : ℝ) / H))) := by
      simp [rr, hnot]
    rw [hr]
    apply tail_one _ (vv_ne α j) (Real.sqrt_nonneg _)
    · rw [Real.sq_sqrt (by positivity)]
      have : -((vv α j : ℝ) * (4 + 4 * Real.log (((j + 1 : ℕ) : ℝ) / H))) / (2 * (vv α j : ℝ)) =
          -2 + (-2) * Real.log (((j + 1 : ℕ) : ℝ) / H) := by field_simp; ring
      rw [this, Real.exp_add, mul_comm (-2:ℝ), Real.exp_mul, Real.exp_log (by positivity)]
      simp only [q]
      rw [Real.div_rpow hjpos.le hHpos.le, show (-2:ℝ) = ((-2:ℤ):ℝ) by norm_num,
        Real.rpow_intCast, Real.rpow_intCast]
      apply le_of_eq
      field_simp
    · simp only [q]
      have : (H:ℝ) ^ 2 / (((j + 1 : ℕ) : ℝ)) ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : (H:ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by push_cast; norm_cast; omega
        nlinarith
      have h0 : 0 ≤ (H:ℝ) ^ 2 / (((j + 1 : ℕ) : ℝ)) ^ 2 := by positivity
      calc 2 * rexp (-2) * (H:ℝ) ^ 2 / (((j + 1 : ℕ) : ℝ)) ^ 2
          = 2 * rexp (-2) * ((H:ℝ) ^ 2 / (((j + 1 : ℕ) : ℝ)) ^ 2) := by ring
        _ ≤ 2 * (1 / 4) * 1 := by
            apply mul_le_mul (by linarith) this h0 (by norm_num)
        _ = 1 / 2 := by norm_num
  have hsum : ∑ j ∈ Finset.Ico H n, q j ≤ 2 * rexp (-2) * H := by
    have hts := tail_sum (τ := 2) (by norm_num) hH n
    have e : ∀ j ∈ Finset.Ico H n, q j = 2 * rexp (-2) * (H:ℝ) ^ 2 * (((j + 1 : ℕ) : ℝ)) ^ (-(2:ℝ)) := by
      intro j _
      simp only [q]
      rw [Real.rpow_neg (by positivity), show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
      push_cast; field_simp
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
    have e2 : (H:ℝ) ^ (1 - (2:ℝ)) = (H:ℝ)⁻¹ := by
      rw [show (1:ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
    rw [e2] at hts
    have hc : 0 ≤ 2 * rexp (-2) * (H:ℝ) ^ 2 := by positivity
    calc 2 * rexp (-2) * (H:ℝ) ^ 2 * ∑ j ∈ Finset.Ico H n, (((j + 1 : ℕ) : ℝ)) ^ (-(2:ℝ))
        ≤ 2 * rexp (-2) * (H:ℝ) ^ 2 * ((H:ℝ)⁻¹ / (2 - 1)) := mul_le_mul_of_nonneg_left hts hc
      _ = 2 * rexp (-2) * H := by rw [show (2:ℝ) - 1 = 1 by norm_num, div_one]; field_simp
  calc rexp (-(H:ℝ)) ≤ rexp (-2 * ∑ j ∈ Finset.Ico H n, q j) := by
        apply Real.exp_le_exp.mpr
        nlinarith
    _ = ∏ j ∈ Finset.Ico H n, rexp (-2 * q j) := by rw [Finset.mul_sum, Real.exp_sum]
    _ ≤ _ := Finset.prod_le_prod (fun j _ => (Real.exp_pos _).le) hq

lemma rr_box {α : ℝ} {μ : Measure Coordinates} [IsProbabilityMeasure μ]
    (hμ : GaussianCoordinates α μ) (hα : 1 < α) {k : ℝ} (hk : 0 < k) {H : ℕ} (hH : 1 ≤ H) :
    (2 / π * (k ^ 2 * (H : ℝ) ^ (α - 1) / 2) *
        rexp (-(k ^ 2 * (H : ℝ) ^ (α - 1) / 2) - α - 2)) ^ H ≤ (μ.real (box (rr α k H))) ^ 2 := by
  set W := k ^ 2 * (H : ℝ) ^ (α - 1) / 2
  set Hp := ∏ j ∈ Finset.range H, pI (vv α j) (rr α k H j)
  have hHp0 : 0 ≤ Hp := Finset.prod_nonneg (fun _ _ => pI_nonneg _ _)
  have hb : Hp * rexp (-(H:ℝ)) ≤ μ.real (box (rr α k H)) := by
    apply box_ge hμ _ H
    intro n hn
    rw [← Finset.prod_range_mul_prod_Ico _ hn]
    exact mul_le_mul_of_nonneg_left (tail_bound hα hH n) hHp0
  have hhead := head_bound hα hk hH
  have h0 : 0 ≤ Hp * rexp (-(H:ℝ)) := by positivity
  have hsq := pow_le_pow_left₀ h0 hb 2
  refine le_trans ?_ hsq
  have e : (2 / π * W * rexp (-W - α - 2)) ^ H =
      (2 / π * rexp (-W) * W * rexp (-α)) ^ H * (rexp (-(H:ℝ))) ^ 2 := by
    have : (rexp (-(H:ℝ))) ^ 2 = (rexp (-2)) ^ H := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; ring_nf
    rw [this, ← mul_pow]
    congr 1
    rw [show -W - α - 2 = -W + -α + -2 by ring, Real.exp_add, Real.exp_add]; ring
  rw [e, mul_pow Hp]
  exact mul_le_mul_of_nonneg_right hhead (by positivity)

end
end OMA.Aux172

namespace OMA.Aux172
open OMA.S_mo_172315
noncomputable section

lemma N_pow {α k : ℝ} (hα : 1 < α) (hk : 0 < k) : (k ^ (-(2 / (α - 1)))) ^ (α - 1) * k ^ 2 = 1 := by
  rw [← Real.rpow_mul hk.le]
  have hne : α - 1 ≠ 0 := by linarith
  have : -(2 / (α - 1)) * (α - 1) = -2 := by field_simp
  rw [this, Real.rpow_neg hk.le, show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  have : k ^ 2 ≠ 0 := by positivity
  field_simp

def c3 (α : ℝ) : ℝ := 2 / π * Dα α * rexp (-((2:ℝ) ^ (α - 1)) * Dα α - α - 2)

def C1 (α : ℝ) : ℝ := -((2 * Dα α) ^ (1 / (α - 1))) * Real.log (c3 α)

lemma Dα_pos {α : ℝ} (hα : 1 < α) : 0 < Dα α := by
  unfold Dα; have : 0 < α - 1 := by linarith
  positivity

lemma c3_pos {α : ℝ} (hα : 1 < α) : 0 < c3 α := by
  unfold c3; have := Dα_pos hα; positivity

lemma c3_lt_one {α : ℝ} (hα : 1 < α) : c3 α < 1 := by
  unfold c3
  have hD := Dα_pos hα
  have h2 : 1 ≤ (2:ℝ) ^ (α - 1) := Real.one_le_rpow (by norm_num) (by linarith)
  have h3 : rexp (-((2:ℝ) ^ (α - 1)) * Dα α - α - 2) ≤ rexp (-Dα α) * rexp (-3) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
  have h4 : Dα α * rexp (-Dα α) ≤ 1 := by
    have := Real.add_one_le_exp (Dα α)
    rw [Real.exp_neg]; rw [mul_inv_le_iff₀ (Real.exp_pos _)]; linarith
  have h5 : rexp (-3) < 1 := by
    have := Real.exp_lt_exp.mpr (show (-3:ℝ) < 0 by norm_num); simpa using this
  have hpi : 2 / π < 1 := by rw [div_lt_one Real.pi_pos]; linarith [Real.pi_gt_three]
  have h6 : 0 ≤ rexp (-Dα α) := (Real.exp_pos _).le
  calc 2 / π * Dα α * rexp (-((2:ℝ) ^ (α - 1)) * Dα α - α - 2)
      ≤ 2 / π * Dα α * (rexp (-Dα α) * rexp (-3)) := by
        apply mul_le_mul_of_nonneg_left h3; positivity
    _ = 2 / π * (Dα α * rexp (-Dα α)) * rexp (-3) := by ring
    _ ≤ 2 / π * 1 * rexp (-3) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_left h4 (by positivity)
    _ < 1 := by
        have : 2 / π * 1 * rexp (-3) < 1 * 1 := by
          rw [mul_one]; exact mul_lt_mul'' hpi h5 (by positivity) (Real.exp_pos _).le
        linarith

lemma C1_pos {α : ℝ} (hα : 1 < α) : 0 < C1 α := by
  unfold C1
  have h1 : 0 < (2 * Dα α) ^ (1 / (α - 1)) := Real.rpow_pos_of_pos (by linarith [Dα_pos hα]) _
  have h2 : Real.log (c3 α) < 0 := Real.log_neg (c3_pos hα) (c3_lt_one hα)
  nlinarith

lemma claim1 {α : ℝ} {μ : Measure Coordinates} [IsProbabilityMeasure μ]
    (hμ : GaussianCoordinates α μ) (hα : 1 < α) {k : ℝ} (hk : 0 < k) (hkD : k ^ 2 ≤ 2 * Dα α) :
    ∃ r, Budget k r ∧ rexp (-C1 α * k ^ (-(2 / (α - 1)))) ≤ μ.real (box r) := by
  have hδ : 0 < α - 1 := by linarith
  have hD := Dα_pos hα
  have hk2 : 0 < k ^ 2 := by positivity
  set X := (2 * Dα α / k ^ 2) ^ (1 / (α - 1)) with hXdef
  have hX1 : 1 ≤ X := Real.one_le_rpow (by rw [le_div_iff₀ hk2]; linarith) (by positivity)
  have hXδ : X ^ (α - 1) = 2 * Dα α / k ^ 2 := by
    rw [hXdef, ← Real.rpow_mul (by positivity)]
    rw [show 1 / (α - 1) * (α - 1) = 1 by field_simp, Real.rpow_one]
  set H := ⌈X⌉₊
  have hXH : X ≤ H := Nat.le_ceil X
  have hH1 : 1 ≤ H := by
    have : (1:ℝ) ≤ H := le_trans hX1 hXH
    exact_mod_cast this
  have hHX : (H:ℝ) ≤ 2 * X := by
    have := Nat.ceil_lt_add_one (show 0 ≤ X by linarith); linarith
  have hHpos : (0:ℝ) < H := by exact_mod_cast hH1
  set W := k ^ 2 * (H : ℝ) ^ (α - 1) / 2
  have hWlo : Dα α ≤ W := by
    have : X ^ (α - 1) ≤ (H:ℝ) ^ (α - 1) := Real.rpow_le_rpow (by linarith) hXH hδ.le
    rw [hXδ] at this
    have : k ^ 2 * (2 * Dα α / k ^ 2) ≤ k ^ 2 * (H : ℝ) ^ (α - 1) :=
      mul_le_mul_of_nonneg_left this hk2.le
    rw [mul_div_cancel₀ _ hk2.ne'] at this
    simp only [W]; linarith
  have hWhi : W ≤ (2:ℝ) ^ (α - 1) * Dα α := by
    have : (H:ℝ) ^ (α - 1) ≤ (2 * X) ^ (α - 1) := Real.rpow_le_rpow hHpos.le hHX hδ.le
    rw [Real.mul_rpow (by norm_num) (by linarith), hXδ] at this
    have : k ^ 2 * (H : ℝ) ^ (α - 1) ≤ k ^ 2 * ((2:ℝ) ^ (α - 1) * (2 * Dα α / k ^ 2)) :=
      mul_le_mul_of_nonneg_left this hk2.le
    have e : k ^ 2 * ((2:ℝ) ^ (α - 1) * (2 * Dα α / k ^ 2)) = 2 * ((2:ℝ) ^ (α - 1) * Dα α) := by
      field_simp
    simp only [W]; linarith
  refine ⟨rr α k H, rr_budget hα hk hH1 hWlo, ?_⟩
  have hbox := rr_box hμ hα hk hH1
  have hc3W : c3 α ≤ 2 / π * W * rexp (-W - α - 2) := by
    unfold c3
    have : rexp (-((2:ℝ) ^ (α - 1)) * Dα α - α - 2) ≤ rexp (-W - α - 2) :=
      Real.exp_le_exp.mpr (by linarith)
    apply mul_le_mul _ this (Real.exp_pos _).le (by positivity)
    exact mul_le_mul_of_nonneg_left hWlo (by positivity)
  have hc0 := c3_pos hα
  have hc1 := c3_lt_one hα
  have h1 : (c3 α) ^ H ≤ (μ.real (box (rr α k H))) ^ 2 :=
    (pow_le_pow_left₀ hc0.le hc3W H).trans hbox
  have h2 : (c3 α) ^ (2 * X) ≤ (c3 α) ^ H := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hc0 hc1.le hHX
  have h3 : (c3 α) ^ (2 * X) = ((c3 α) ^ X) ^ 2 := by
    rw [mul_comm, Real.rpow_mul hc0.le, show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  rw [h3] at h2
  have h4 : (c3 α) ^ X ≤ μ.real (box (rr α k H)) :=
    (pow_le_pow_iff_left₀ (Real.rpow_nonneg hc0.le _) measureReal_nonneg (by norm_num)).mp (h2.trans h1)
  refine le_trans (le_of_eq ?_) h4
  have hXN : X = (2 * Dα α) ^ (1 / (α - 1)) * k ^ (-(2 / (α - 1))) := by
    rw [hXdef, Real.div_rpow (by positivity) hk2.le, show (k ^ 2) = k ^ ((2:ℕ):ℝ) by
      rw [Real.rpow_natCast], ← Real.rpow_mul hk.le, Real.rpow_neg hk.le]
    push_cast; ring_nf
  rw [Real.rpow_def_of_pos hc0, hXN, C1]
  ring_nf

def c4 (α : ℝ) : ℝ := ((2:ℝ) ^ (-α - 2)) ^ (1 / (α - 1))

def c2 (α : ℝ) : ℝ := c4 α * Real.log (51 / 50) / 4

lemma c4_pos (α : ℝ) : 0 < c4 α := Real.rpow_pos_of_pos (Real.rpow_pos_of_pos (by norm_num) _) _

lemma c2_pos (α : ℝ) : 0 < c2 α := by
  unfold c2
  have := c4_pos α
  have : 0 < Real.log (51 / 50) := Real.log_pos (by norm_num)
  positivity

lemma claim2 {α : ℝ} {μ : Measure Coordinates} [IsProbabilityMeasure μ]
    (hμ : GaussianCoordinates α μ) (hα : 1 < α) {k : ℝ} (hk : 0 < k)
    (hN1 : 2 / c4 α ≤ k ^ (-(2 / (α - 1)))) (hN2 : 14 / c2 α ≤ k ^ (-(2 / (α - 1)))) :
    best μ k ≤ rexp (-c2 α * k ^ (-(2 / (α - 1)))) * μ.real (ball k) := by
  have hδ : 0 < α - 1 := by linarith
  set N := k ^ (-(2 / (α - 1))) with hNdef
  have hNk := N_pow hα hk
  rw [← hNdef] at hNk
  have hc4 := c4_pos α
  have hc2 := c2_pos α
  have hNpos : 0 < N := Real.rpow_pos_of_pos hk _
  have hc4N : 2 ≤ c4 α * N := by rw [div_le_iff₀ hc4] at hN1; linarith
  set m := ⌊c4 α * N⌋₊
  have hm1 : (c4 α * N) - 1 < m := Nat.sub_one_lt_floor _
  have hmle : (m:ℝ) ≤ c4 α * N := Nat.floor_le (by positivity)
  have hmpos : (1:ℝ) ≤ m := by linarith
  have hmpos' : (0:ℝ) < m := by linarith
  -- k^2 m^δ ≤ 2^(-α-2)
  have hkm : k ^ 2 * (m:ℝ) ^ (α - 1) ≤ (2:ℝ) ^ (-α - 2) := by
    have h1 : (m:ℝ) ^ (α - 1) ≤ (c4 α * N) ^ (α - 1) := Real.rpow_le_rpow hmpos'.le hmle hδ.le
    rw [Real.mul_rpow hc4.le hNpos.le] at h1
    have h2 : (c4 α) ^ (α - 1) = (2:ℝ) ^ (-α - 2) := by
      unfold c4; rw [← Real.rpow_mul (by positivity), show 1 / (α - 1) * (α - 1) = 1 by field_simp,
        Real.rpow_one]
    rw [h2] at h1
    have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg k)
    have : k ^ 2 * ((2:ℝ) ^ (-α - 2) * N ^ (α - 1)) = (2:ℝ) ^ (-α - 2) * (N ^ (α - 1) * k ^ 2) := by ring
    rw [this, hNk, mul_one] at h3
    exact h3
  have hm : k ^ 2 < (m + 1) * (((2 * m : ℕ) : ℝ)) ^ (-α) / 4 := by
    have e1 : (((2 * m : ℕ) : ℝ)) ^ (-α) = (2:ℝ) ^ (-α) * (m:ℝ) ^ (-α) := by
      push_cast; rw [Real.mul_rpow (by norm_num) hmpos'.le]
    have e2 : (m:ℝ) * (m:ℝ) ^ (-α) * (m:ℝ) ^ (α - 1) = 1 := by
      rw [mul_assoc, ← Real.rpow_add hmpos', show -α + (α - 1) = -1 by ring, Real.rpow_neg_one]
      field_simp
    have e3 : (2:ℝ) ^ (-α - 2) = (2:ℝ) ^ (-α) / 4 := by
      rw [Real.rpow_sub (by norm_num), show (2:ℝ) ^ (2:ℝ) = 4 by norm_num]
    rw [e1]
    have hpa : 0 < (2:ℝ) ^ (-α) := Real.rpow_pos_of_pos (by norm_num) _
    have hma : 0 < (m:ℝ) ^ (-α) := Real.rpow_pos_of_pos hmpos' _
    have hmd : 0 < (m:ℝ) ^ (α - 1) := Real.rpow_pos_of_pos hmpos' _
    rw [e3] at hkm
    -- k^2 * m^δ ≤ 2^-α/4, and (m+1) 2^-α m^-α /4 > m 2^-α m^-α / 4 = 2^-α/(4 m^δ)
    have key : k ^ 2 * (m:ℝ) ^ (α - 1) < (m + 1) * ((2:ℝ) ^ (-α) * (m:ℝ) ^ (-α)) / 4 * (m:ℝ) ^ (α - 1) := by
      have : (m + 1) * ((2:ℝ) ^ (-α) * (m:ℝ) ^ (-α)) / 4 * (m:ℝ) ^ (α - 1) =
          (2:ℝ) ^ (-α) / 4 * ((m:ℝ) * (m:ℝ) ^ (-α) * (m:ℝ) ^ (α - 1)) +
            (2:ℝ) ^ (-α) / 4 * ((m:ℝ) ^ (-α) * (m:ℝ) ^ (α - 1)) := by ring
      rw [this, e2]
      have : 0 < (2:ℝ) ^ (-α) / 4 * ((m:ℝ) ^ (-α) * (m:ℝ) ^ (α - 1)) := by positivity
      linarith
    exact lt_of_mul_lt_mul_right key hmd.le
  -- conclude
  have hfac : 15 * (50 / 51 : ℝ) ^ m ≤ rexp (-c2 α * N) := by
    have hl : 0 < Real.log (51 / 50) := Real.log_pos (by norm_num)
    have e : (50 / 51 : ℝ) ^ m = rexp (-(m * Real.log (51 / 50))) := by
      rw [show -((m:ℝ) * Real.log (51/50)) = (m:ℝ) * Real.log (50/51) by
        rw [show (50/51:ℝ) = (51/50)⁻¹ by norm_num, Real.log_inv]; ring,
        Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [e]
    have hmN : c4 α * N / 2 ≤ m := by linarith
    have h1 : rexp (-(m * Real.log (51 / 50))) ≤ rexp (-(2 * c2 α * N)) := by
      apply Real.exp_le_exp.mpr
      have : 2 * c2 α * N = (c4 α * N / 2) * Real.log (51 / 50) := by unfold c2; ring
      rw [this]; nlinarith
    have h2 : 15 * rexp (-(2 * c2 α * N)) ≤ rexp (-c2 α * N) := by
      have hcN : 14 ≤ c2 α * N := by rw [div_le_iff₀ hc2] at hN2; linarith
      have h3 : 15 ≤ rexp (c2 α * N) := by linarith [Real.add_one_le_exp (c2 α * N)]
      have : rexp (-c2 α * N) = rexp (c2 α * N) * rexp (-(2 * c2 α * N)) := by
        rw [← Real.exp_add]; ring_nf
      rw [this]
      exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    linarith
  unfold best
  apply csSup_le
  · exact ⟨μ.real (box 0), 0, ⟨fun _ => le_refl 0, fun n => by simp; positivity⟩, rfl⟩
  · rintro p ⟨r, hr, rfl⟩
    have hb := ball_bound hμ hα hk hr m hm
    have hball := measureReal_nonneg (μ := μ) (s := ball k)
    calc μ.real (box r) ≤ 15 * (50 / 51) ^ m * μ.real (ball k) := hb
      _ ≤ rexp (-c2 α * N) * μ.real (ball k) := mul_le_mul_of_nonneg_right hfac hball

end
end OMA.Aux172

namespace OMA.Aux172
open OMA.S_mo_172315
noncomputable section

theorem final : ∀ (α : ℝ) (hα : 1<α) (μ : Measure Coordinates) [IsProbabilityMeasure μ],
    GaussianCoordinates α μ →
    ∃ C c k₀ : ℝ, 0<C ∧ 0<c ∧ 0<k₀ ∧ ∀ k : ℝ, 0<k → k≤k₀ →
      Real.exp (-C * k^(-(2/(α-1)))) ≤ best μ k ∧
      best μ k ≤ Real.exp (-c * k^(-(2/(α-1)))) * μ.real (ball k) := by
  intro α hα μ _ hμ
  have hδ : 0 < α - 1 := by linarith
  set N₀ := max (2 / c4 α) (14 / c2 α)
  have hN₀ : 0 < N₀ := lt_max_of_lt_left (div_pos (by norm_num) (c4_pos α))
  set k₁ := N₀ ^ (-((α - 1) / 2))
  have hk₁ : 0 < k₁ := Real.rpow_pos_of_pos hN₀ _
  have hD := Dα_pos hα
  set k₀ := min k₁ (Real.sqrt (2 * Dα α))
  have hk₀ : 0 < k₀ := lt_min hk₁ (Real.sqrt_pos.mpr (by linarith))
  refine ⟨C1 α, c2 α, k₀, C1_pos hα, c2_pos α, hk₀, ?_⟩
  intro k hk hkk
  have hN : N₀ ≤ k ^ (-(2 / (α - 1))) := by
    have h1 : k₁ ^ (-(2 / (α - 1))) ≤ k ^ (-(2 / (α - 1))) :=
      Real.rpow_le_rpow_of_nonpos hk (hkk.trans (min_le_left _ _)) (by
        have : 0 < 2 / (α - 1) := by positivity
        linarith)
    have h2 : k₁ ^ (-(2 / (α - 1))) = N₀ := by
      simp only [k₁]
      rw [← Real.rpow_mul hN₀.le]
      have hne : α - 1 ≠ 0 := by linarith
      rw [show -((α - 1) / 2) * -(2 / (α - 1)) = 1 by field_simp, Real.rpow_one]
    linarith
  have hkD : k ^ 2 ≤ 2 * Dα α := by
    have h := hkk.trans (min_le_right _ _)
    have := pow_le_pow_left₀ hk.le h 2
    rwa [Real.sq_sqrt (by linarith)] at this
  have hbdd : BddAbove {p : ℝ | ∃ r : ℕ → ℝ, Budget k r ∧ p = μ.real (box r)} :=
    ⟨1, by rintro p ⟨r, _, rfl⟩; exact measureReal_le_one⟩
  constructor
  · obtain ⟨r, hr, hb⟩ := claim1 hμ hα hk hkD
    exact hb.trans (le_csSup hbdd ⟨r, hr, rfl⟩)
  · exact claim2 hμ hα hk ((le_max_left _ _).trans hN) ((le_max_right _ _).trans hN)

end
end OMA.Aux172

theorem OMA.solution : type_of% @OMA.S_mo_172315.main := by
  exact OMA.Aux172.final
