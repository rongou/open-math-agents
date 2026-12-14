import OMAReductions.R_mo_196711_R1
import Mathlib

-- Step mo-196711.R1.H1: projection of the merged root proof proofs/mo-196711.lean,
-- copied verbatim below (credit to its authors as stated in its header), with its final
-- theorem renamed from OMA.solution to OMA.rootSolution_mo_196711.
/-!
A dyadic construction of one-sided fast times. Each successful upward test
leaves a short interval before the tested increment for the next generation.
Gaussian regression bounds the chance of a large downward increment between
two successive scales. The uniform modulus transfers the resulting bounds
from the grid points to a point in the intersection of the nested intervals.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology ProbabilityTheory BigOperators

namespace OMA.FastTimes196711

private noncomputable def step (n : ℕ) : ℝ≥0 := (2⁻¹ : ℝ≥0) ^ n

private noncomputable def gauge (h : ℝ≥0) : ℝ :=
  Real.sqrt (2 * (h : ℝ) * Real.log (1 / (h : ℝ)))

private def inc {Ω : Type} (B : ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) : Ω → ℝ :=
  fun ω ↦ B t ω - B s ω

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure P] in
private theorem inc_law (hB : IsPreBrownianReal B P) (s h : ℝ≥0) :
    HasLaw (inc B s (s + h)) (gaussianReal 0 h) P := by
  have hd : nndist ((s + h : ℝ≥0) : ℝ) (s : ℝ) = h := by
    apply NNReal.coe_injective
    push_cast
    rw [Real.dist_eq]
    ring_nf
    exact abs_of_nonneg h.coe_nonneg
  have H := hB.hasLaw_sub (s + h) s
  change HasLaw (inc B s (s + h)) (gaussianReal 0 (nndist ((s + h : ℝ≥0) : ℝ) (s : ℝ))) P at H
  exact Eq.mp (congrArg (fun v ↦ HasLaw (inc B s (s + h)) (gaussianReal 0 v) P) hd) H

omit [IsProbabilityMeasure P] in
private theorem inc_gaussian (hB : IsPreBrownianReal B P) (s t : ℝ≥0) :
    HasGaussianLaw (inc B s t) P :=
  hB.isGaussianProcess.hasGaussianLaw_fun_sub

private theorem inc_cov (hB : IsPreBrownianReal B P) (s t u v : ℝ≥0) :
    cov[inc B s t, inc B u v; P] =
      (min (t : ℝ) v) - min (t : ℝ) u - (min (s : ℝ) v - min (s : ℝ) u) := by
  change cov[fun ω ↦ B t ω - B s ω, fun ω ↦ B v ω - B u ω; P] = _
  rw [covariance_fun_sub_fun_sub]
  · simp only [hB.covariance_fun_eval, NNReal.coe_min]
    ring
  all_goals exact (hB.isGaussianProcess.hasGaussianLaw_eval _).memLp_two

private theorem inc_cov_nonneg (hB : IsPreBrownianReal B P) {s t u v : ℝ≥0}
    (hst : s ≤ t) (huv : u ≤ v) :
    0 ≤ cov[inc B s t, inc B u v; P] := by
  rw [inc_cov hB]
  have hs : (s : ℝ) ≤ t := NNReal.coe_le_coe.mpr hst
  have hu : (u : ℝ) ≤ v := NNReal.coe_le_coe.mpr huv
  simp only [min_def]
  split_ifs <;> linarith

private theorem inc_cov_zero (hB : IsPreBrownianReal B P) {s t u v : ℝ≥0}
    (hst : s ≤ t) (htu : t ≤ u) (huv : u ≤ v) :
    cov[inc B s t, inc B u v; P] = 0 := by
  rw [inc_cov hB]
  have h₁ : (s : ℝ) ≤ t := NNReal.coe_le_coe.mpr hst
  have h₂ : (t : ℝ) ≤ u := NNReal.coe_le_coe.mpr htu
  have h₃ : (u : ℝ) ≤ v := NNReal.coe_le_coe.mpr huv
  rw [min_eq_left h₂, min_eq_left (h₂.trans h₃), min_eq_left (h₁.trans h₂),
    min_eq_left (h₁.trans (h₂.trans h₃))]
  ring

omit [IsProbabilityMeasure P] in
private theorem incs_gaussian {ι : Type} [Finite ι] (hB : IsPreBrownianReal B P)
    (s t : ι → ℝ≥0) : HasGaussianLaw (fun ω i ↦ inc B (s i) (t i) ω) P := by
  classical
  let _ := Fintype.ofFinite ι
  let I := Finset.univ.image s ∪ Finset.univ.image t
  let L : (I → ℝ) →L[ℝ] (ι → ℝ) :=
    ContinuousLinearMap.pi fun i ↦
      ContinuousLinearMap.proj ⟨t i, by simp [I]⟩ -
        ContinuousLinearMap.proj ⟨s i, by simp [I]⟩
  exact (hB.isGaussianProcess.hasGaussianLaw I).map_fun L

private theorem gaussian_tail {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P)
    {a w : ℝ} (ha : 0 ≤ a) (hw : 0 < w) (hv : (v : ℝ) ≤ w) :
    P.real {ω | a ≤ X ω} ≤ Real.exp (-(a ^ 2) / (2 * w)) ∧
    P.real {ω | X ω ≤ -a} ≤ Real.exp (-(a ^ 2) / (2 * w)) := by
  have hint (r : ℝ) : Integrable (fun ω ↦ Real.exp (r * X ω)) P := by
    have hg : Integrable (fun x : ℝ ↦ Real.exp (r * x)) (gaussianReal (0 : ℝ) v) :=
      integrable_of_mem_integrableExpSet (by
        change r ∈ integrableExpSet id (gaussianReal 0 v)
        rw [integrableExpSet_id_gaussianReal]
        trivial)
    rw [← hX.map_eq] at hg
    exact (integrable_map_measure (by fun_prop) hX.aemeasurable).mp hg
  have hmgf (r : ℝ) : mgf X P r = Real.exp ((v : ℝ) * r ^ 2 / 2) := by
    simpa using mgf_gaussianReal hX.map_eq r
  constructor
  · have H := measure_ge_le_exp_mul_mgf (X := X) a (div_nonneg ha hw.le) (hint (a / w))
    rw [hmgf, ← Real.exp_add]
      at H
    refine H.trans (Real.exp_le_exp.mpr ?_)
    field_simp
    nlinarith [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hv)]
  · have H := measure_le_le_exp_mul_mgf (X := X) (-a)
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) hw.le) (hint (-a / w))
    rw [hmgf, ← Real.exp_add] at H
    refine H.trans (Real.exp_le_exp.mpr ?_)
    field_simp
    nlinarith [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hv)]

private theorem inc_tail (hB : IsPreBrownianReal B P) (s : ℝ≥0)
    {h : ℝ≥0} (hh : 0 < h) {a : ℝ} (ha : 0 ≤ a) :
    P.real {ω | a ≤ inc B s (s + h) ω} ≤ Real.exp (-(a ^ 2) / (2 * h)) ∧
    P.real {ω | inc B s (s + h) ω ≤ -a} ≤ Real.exp (-(a ^ 2) / (2 * h)) :=
  gaussian_tail (inc_law hB s h) ha (NNReal.coe_pos.mpr hh) le_rfl

private theorem centered_tail {X : Ω → ℝ} (hX : HasGaussianLaw X P)
    (hmean : ∫ ω, X ω ∂P = 0) {a w : ℝ} (ha : 0 ≤ a) (hw : 0 < w)
    (hvar : variance X P ≤ w) :
    P.real {ω | X ω ≤ -a} ≤ Real.exp (-(a ^ 2) / (2 * w)) := by
  apply (gaussian_tail (v := (variance X P).toNNReal) ?_ ha hw ?_).2
  · exact ⟨hX.aemeasurable, by simpa only [hmean] using hX.map_eq_gaussianReal⟩
  · simpa [Real.coe_toNNReal _ (variance_nonneg _ _)] using hvar

omit [IsProbabilityMeasure P] in
private theorem indep_measure_real {ι : Type} [Fintype ι] {X : ι → Ω → ℝ}
    (hX : iIndepFun X P) (U : ι → Set ℝ) (hU : ∀ i, MeasurableSet (U i)) :
    P.real (⋂ i, X i ⁻¹' U i) = ∏ i, P.real (X i ⁻¹' U i) := by
  classical
  simpa [Measure.real, ENNReal.toReal_prod] using congrArg ENNReal.toReal
    (hX.measure_inter_preimage_eq_mul Finset.univ (sets := U) (fun i _ ↦ hU i))

/-- Orthogonal projection onto two disjoint increments gives a Gaussian residual
independent of both. Its variance is at most that of the original increment. -/
private theorem joint_tail {X Y Z : Ω → ℝ}
    (hG : HasGaussianLaw (fun ω i ↦ (![X, Y, Z] : Fin 3 → Ω → ℝ) i ω) P)
    (mX : ∫ ω, X ω ∂P = 0) (mY : ∫ ω, Y ω ∂P = 0) (mZ : ∫ ω, Z ω ∂P = 0)
    (vX : 0 < variance X P) (vY : 0 < variance Y P)
    (hXY : cov[X, Y; P] = 0) (hZX : 0 ≤ cov[Z, X; P]) (hZY : 0 ≤ cov[Z, Y; P])
    {a b c w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hw : 0 < w)
    (hwZ : variance Z P ≤ w) :
    P.real {ω | a ≤ X ω ∧ b ≤ Y ω ∧ Z ω ≤ -c} ≤
      P.real {ω | a ≤ X ω} * P.real {ω | b ≤ Y ω} * Real.exp (-(c ^ 2) / (2 * w)) := by
  let k := cov[Z, X; P] / variance X P
  let l := cov[Z, Y; P] / variance Y P
  let W := Z - k • X - l • Y
  have hk : 0 ≤ k := div_nonneg hZX vX.le
  have hl : 0 ≤ l := div_nonneg hZY vY.le
  have gX : HasGaussianLaw X P := hG.eval 0
  have gY : HasGaussianLaw Y P := hG.eval 1
  have gZ : HasGaussianLaw Z P := hG.eval 2
  have pX := gX.memLp_two
  have pY := gY.memLp_two
  have pZ := gZ.memLp_two
  have pK := pX.const_smul k
  have pL := pY.const_smul l
  let L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearMap.pi ![ContinuousLinearMap.proj 0, ContinuousLinearMap.proj 1,
      ContinuousLinearMap.proj 2 - k • ContinuousLinearMap.proj 0 -
        l • ContinuousLinearMap.proj 1]
  have gW : HasGaussianLaw (fun ω i ↦ (![X, Y, W] : Fin 3 → Ω → ℝ) i ω) P := by
    refine (hG.map_fun L).congr (ae_of_all _ fun ω ↦ funext fun i ↦ ?_)
    fin_cases i <;> simp [L, W]
  have gR : HasGaussianLaw W P := gW.eval 2
  have cw (U : Ω → ℝ) (pU : MemLp U 2 P) :
      cov[W, U; P] = cov[Z, U; P] - k * cov[X, U; P] - l * cov[Y, U; P] := by
    rw [show W = Z - k • X - l • Y from rfl, covariance_sub_left (pZ.sub pK) pL pU,
      covariance_sub_left pZ pK pU, covariance_smul_left, covariance_smul_left]
  have cX : cov[W, X; P] = 0 := by
    rw [cw _ pX, covariance_self gX.aemeasurable, covariance_comm Y X, hXY,
      show k * variance X P = cov[Z, X; P] from div_mul_cancel₀ _ vX.ne']
    ring
  have cY : cov[W, Y; P] = 0 := by
    rw [cw _ pY, covariance_self gY.aemeasurable, hXY,
      show l * variance Y P = cov[Z, Y; P] from div_mul_cancel₀ _ vY.ne']
    ring
  have vR : variance W P ≤ variance Z P := by
    rw [← covariance_self gR.aemeasurable, show W = Z - k • X - l • Y from rfl] at ⊢
    change cov[W, Z - k • X - l • Y; P] ≤ variance Z P
    rw [covariance_sub_right gR.memLp_two (pZ.sub pK) pL,
      covariance_sub_right gR.memLp_two pZ pK, covariance_smul_right,
      covariance_smul_right, cX, cY, cw _ pZ, covariance_self gZ.aemeasurable,
      covariance_comm X Z, covariance_comm Y Z]
    nlinarith [mul_nonneg hk hZX, mul_nonneg hl hZY]
  have mR : ∫ ω, W ω ∂P = 0 := by
    change (∫ ω, (Z - k • X - l • Y) ω ∂P) = 0
    rw [integral_sub' (pZ.sub pK |>.integrable (by norm_num))
      (pL.integrable (by norm_num)), integral_sub' gZ.integrable
      (pK.integrable (by norm_num))]
    simp [Pi.smul_apply, integral_const_mul, mZ, mX, mY]
  have hind := gW.iIndepFun_of_covariance_eq_zero (fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [covariance_comm X W, covariance_comm Y W,
      covariance_comm Y X])
  let U : Fin 3 → Set ℝ := ![Ici a, Ici b, Iic (-c)]
  have heq : (⋂ i, (![X, Y, W] : Fin 3 → Ω → ℝ) i ⁻¹' U i) =
      {ω | a ≤ X ω ∧ b ≤ Y ω ∧ W ω ≤ -c} := by
    ext ω
    simp only [mem_iInter, mem_preimage, Fin.forall_fin_succ, Fin.isValue]
    simp [U]
  have hp := indep_measure_real hind U (fun i ↦ by fin_cases i <;> simp [U])
  rw [heq, Fin.prod_univ_three] at hp
  change _ = P.real {ω | a ≤ X ω} * P.real {ω | b ≤ Y ω} * P.real {ω | W ω ≤ -c} at hp
  calc
    _ ≤ P.real {ω | a ≤ X ω ∧ b ≤ Y ω ∧ W ω ≤ -c} := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro ω h
      exact ⟨h.1, h.2.1, by
        change Z ω - k * X ω - l * Y ω ≤ -c
        have := mul_nonneg hk (ha.trans h.1)
        have := mul_nonneg hl (hb.trans h.2.1)
        linarith [h.2.2]⟩
    _ ≤ _ := hp.trans_le (mul_le_mul_of_nonneg_left
      (centered_tail gR mR hc hw (vR.trans hwZ)) (by positivity))

private theorem step_pos (n : ℕ) : 0 < step n := by
  unfold step
  positivity

private theorem step_coe (n : ℕ) : (step n : ℝ) = (2⁻¹ : ℝ) ^ n := by
  simp [step]

private theorem step_add (n m : ℕ) : step (n + m) = step n * step m :=
  pow_add _ _ _

private theorem step_succ (n : ℕ) : step (n + 1) = step n / 2 := by
  simp [step, pow_succ, div_eq_mul_inv]

private theorem step_antitone : Antitone step :=
  fun _ _ h ↦ pow_le_pow_of_le_one (by positivity) (by norm_num) h

private theorem step_tendsto : Tendsto step atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)

private theorem step_log (n : ℕ) : Real.log (1 / (step n : ℝ)) = n * Real.log 2 := by
  simp [step_coe, Real.log_pow]

private theorem gauge_step (n : ℕ) :
    gauge (step n) = Real.sqrt (2 * (step n : ℝ) * (n * Real.log 2)) := by
  rw [gauge, step_log]

private theorem gauge_pos {h : ℝ≥0} (hh : 0 < h) (hh' : h < 1) : 0 < gauge h := by
  unfold gauge
  exact Real.sqrt_pos.2 (mul_pos (by exact_mod_cast mul_pos (by norm_num : (0 : ℝ≥0) < 2) hh)
    (Real.log_pos ((one_lt_div (NNReal.coe_pos.mpr hh)).2 (by exact_mod_cast hh'))))

private noncomputable def grid (n i : ℕ) : ℝ≥0 := i * step n

private theorem grid_add (n i j : ℕ) : grid n (i + j) = grid n i + grid n j := by
  simp [grid, add_mul]

private theorem grid_unit (n : ℕ) : grid n (2 ^ n) = 1 := by
  simp [grid, step]

private theorem grid_mono (n : ℕ) : Monotone (grid n) :=
  fun _ _ h ↦ mul_le_mul_of_nonneg_right (by exact_mod_cast h) zero_le

omit [IsProbabilityMeasure P] in
private theorem inc_mean (hB : IsPreBrownianReal B P) (s h : ℝ≥0) :
    ∫ ω, inc B s (s + h) ω ∂P = 0 := by
  rw [(inc_law hB s h).integral_eq, integral_id_gaussianReal]

omit [IsProbabilityMeasure P] in
private theorem inc_variance (hB : IsPreBrownianReal B P) (s h : ℝ≥0) :
    variance (inc B s (s + h)) P = h := by
  rw [(inc_law hB s h).variance_eq, variance_id_gaussianReal]

private theorem borel_cantelli_real (E : ℕ → Set Ω) (b : ℕ → ℝ)
    (hb : Summable b) (hb₀ : ∀ n, 0 ≤ b n) (hE : ∀ n, P.real (E n) ≤ b n) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ E n := by
  refine ae_eventually_notMem ((lt_of_le_of_lt (ENNReal.tsum_le_tsum (g := fun n ↦ ENNReal.ofReal (b n)) (fun n ↦ ?_)) ?_).ne)
  · rw [← ENNReal.ofReal_toReal (measure_ne_top P (E n))]
    exact ENNReal.ofReal_le_ofReal (hE n)
  · rw [← ENNReal.ofReal_tsum_of_nonneg hb₀ hb]
    exact ENNReal.ofReal_lt_top

/-- All short grid increments satisfy the Gaussian upper bound, simultaneously for
any fixed maximum number of grid steps. -/
private theorem ae_grid_bound (hB : IsPreBrownianReal B P) {a : ℝ} (ha : 1 < a) (M : ℕ) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ i ≤ 2 ^ (n + 1), ∀ j ≤ M,
      |inc B (grid n i) (grid n (i + j)) ω| ≤
        a * Real.sqrt (2 * (grid n j : ℝ) * (n * Real.log 2)) := by
  let E (n : ℕ) := ⋃ i : Fin (2 ^ (n + 1) + 1), ⋃ j : Fin (M + 1),
    {ω | a * Real.sqrt (2 * (grid n j : ℝ) * (n * Real.log 2)) <
      |inc B (grid n i) (grid n (i + j)) ω|}
  let r := Real.exp ((1 - a ^ 2) * Real.log 2)
  have hr₀ : 0 ≤ r := (Real.exp_pos _).le
  have hr : r < 1 := by
    refine Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos ?_ (Real.log_pos (by norm_num)))
    nlinarith
  have hexp : ∀ n : ℕ, (2 : ℝ) ^ n * Real.exp (-(a ^ 2) * (n * Real.log 2)) = r ^ n := by
    intro n
    have h2 : (2 : ℝ) ^ n = Real.exp (n * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [h2, ← Real.exp_add, ← Real.exp_nat_mul]
    change Real.exp _ = Real.exp (n * ((1 - a ^ 2) * Real.log 2))
    congr 1
    ring
  have H : ∀ n i j : ℕ, P.real
      {ω | a * Real.sqrt (2 * (grid n j : ℝ) * (n * Real.log 2)) <
        |inc B (grid n i) (grid n (i + j)) ω|} ≤
      2 * Real.exp (-(a ^ 2) * (n * Real.log 2)) := by
    intro n i j
    by_cases hj : j = 0
    · simp [hj, inc, grid]
      positivity
    rw [grid_add]
    let d := grid n j
    let x := a * Real.sqrt (2 * (d : ℝ) * (n * Real.log 2))
    have hd : 0 < d := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj)) (step_pos n)
    have hx : 0 ≤ x := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    have he : -(x ^ 2) / (2 * d) = -(a ^ 2) * (n * Real.log 2) := by
      have hd' : (0 : ℝ) < d := NNReal.coe_pos.mpr hd
      have hnon : 0 ≤ 2 * (d : ℝ) * (n * Real.log 2) := by positivity
      dsimp [x]
      rw [mul_pow, Real.sq_sqrt hnon]
      field_simp
    have H := inc_tail hB (grid n i) hd hx
    rw [he] at H
    calc
      _ ≤ P.real ({ω | x ≤ inc B (grid n i) (grid n i + d) ω} ∪
          {ω | inc B (grid n i) (grid n i + d) ω ≤ -x}) := by
        refine measureReal_mono (fun ω h ↦ ?_) (measure_ne_top _ _)
        rcases abs_cases (inc B (grid n i) (grid n i + d) ω) with ⟨heq, _⟩ | ⟨heq, _⟩
        · exact Or.inl (h.le.trans_eq heq)
        · refine Or.inr ?_
          change inc B (grid n i) (grid n i + d) ω ≤ -x
          change x < _ at h
          rw [heq] at h
          linarith
      _ ≤ _ := (measureReal_union_le _ _).trans (by linarith [H.1, H.2])
  have hE (n : ℕ) : P.real (E n) ≤ (6 * (M + 1) : ℝ) * r ^ n := by
    refine (measureReal_iUnion_fintype_le _).trans ?_
    calc
      _ ≤ ∑ _ : Fin (2 ^ (n + 1) + 1), ∑ _ : Fin (M + 1),
          2 * Real.exp (-(a ^ 2) * (n * Real.log 2)) := by
        exact Finset.sum_le_sum fun i _ ↦ (measureReal_iUnion_fintype_le _).trans
          (Finset.sum_le_sum fun j _ ↦ H n i j)
      _ ≤ _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, pow_succ]
        rw [← hexp]
        have hpow : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
        have hcount : (2 : ℝ) ^ n * 2 + 1 ≤ 3 * 2 ^ n := by linarith
        calc
          _ ≤ (3 * (2 : ℝ) ^ n) * (((M : ℝ) + 1) *
              (2 * Real.exp (-(a ^ 2) * (n * Real.log 2)))) := by
            simp only [pow_zero, one_mul, ← pow_two]
            exact mul_le_mul_of_nonneg_right hcount (by positivity)
          _ = _ := by ring
  have Hae := borel_cantelli_real E _ ((summable_geometric_of_lt_one hr₀ hr).mul_left _)
    (fun n ↦ by positivity) hE
  filter_upwards [Hae] with ω hω
  filter_upwards [hω] with n hn i hi j hj
  by_contra! h
  exact hn (mem_iUnion.2 ⟨⟨i, by omega⟩, mem_iUnion.2 ⟨⟨j, by omega⟩, h⟩⟩)

private noncomputable def standardThreshold (n : ℕ) : ℝ :=
  Real.sqrt (2 * (n * Real.log 2))

private noncomputable def upProbability (a : ℝ) (n : ℕ) : ℝ :=
  (gaussianReal 0 1).real (Ici (a * standardThreshold n))

omit [IsProbabilityMeasure P] in
private theorem up_probability (hB : IsPreBrownianReal B P) (s : ℝ≥0) (a : ℝ) (n : ℕ) :
    P.real {ω | a * gauge (step n) ≤ inc B s (s + step n) ω} = upProbability a n := by
  let c := Real.sqrt (step n : ℝ)
  have hc : 0 < c := Real.sqrt_pos.2 (NNReal.coe_pos.mpr (step_pos n))
  have hs : c ^ 2 = (step n : ℝ) := Real.sq_sqrt NNReal.zero_le_coe
  have H := gaussianReal_div_const (inc_law hB s (step n)) c
  have hvar : step n / NNReal.mk (c ^ 2) (sq_nonneg _) = 1 := by
    apply NNReal.coe_injective
    change (step n : ℝ) / c ^ 2 = 1
    rw [hs, div_self (NNReal.coe_ne_zero.mpr (step_pos n).ne')]
  rw [hvar, zero_div] at H
  have heq : gauge (step n) = c * standardThreshold n := by
    rw [gauge_step, standardThreshold, ← Real.sqrt_mul NNReal.zero_le_coe]
    congr 1
    ring
  change _ = (gaussianReal 0 1).real {x | a * standardThreshold n ≤ x}
  rw [← H.measureReal_eq (p := fun x ↦ a * standardThreshold n ≤ x)
    measurableSet_Ici]
  congr 1 with ω
  simp only [mem_ofPred_eq, le_div_iff₀ hc, heq]
  rw [mul_left_comm a c, mul_comm c]

private theorem up_probability_le_one (a : ℝ) (n : ℕ) : upProbability a n ≤ 1 := by
  exact (measureReal_mono (subset_univ _) (measure_ne_top _ _)).trans_eq (by simp)

private theorem standardThreshold_tendsto : Tendsto standardThreshold atTop atTop := by
  refine Real.tendsto_sqrt_atTop.comp ?_
  simpa only [standardThreshold, mul_left_comm] using
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const
      (show 0 < 2 * Real.log 2 by positivity)

private theorem up_probability_lower {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∀ᶠ n : ℕ in atTop, (Real.sqrt (2 * Real.pi))⁻¹ *
      Real.exp (-(b ^ 2) * (n * Real.log 2)) ≤ upProbability a n := by
  have ht := standardThreshold_tendsto.eventually_ge_atTop (1 / (b - a))
  filter_upwards [ht] with n hn
  let t := standardThreshold n
  let u := a * t
  let C := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(b ^ 2) * (n * Real.log 2))
  have ht₀ : 0 ≤ t := Real.sqrt_nonneg _
  have hu : 0 ≤ u := mul_nonneg ha ht₀
  have hupper : u + 1 ≤ b * t := by
    have H := (div_le_iff₀ (sub_pos.mpr hab)).mp hn
    dsimp [u]
    linarith
  have hpdf : ∀ x ∈ Icc u (u + 1), C ≤ gaussianPDFReal 0 1 x := by
    intro x hx
    have hx₀ := hu.trans hx.1
    have hx₁ := hx.2.trans hupper
    have ht2 : t ^ 2 = 2 * (n * Real.log 2) := by
      exact Real.sq_sqrt (by positivity)
    have hsq : x ^ 2 ≤ (b * t) ^ 2 := by gcongr
    rw [mul_pow, ht2] at hsq
    unfold C
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    gcongr
    linarith
  calc
    C = ∫ x in Icc u (u + 1), C := by
      rw [setIntegral_const, Real.volume_real_Icc]
      simp
    _ ≤ ∫ x in Icc u (u + 1), gaussianPDFReal 0 1 x := by
      exact setIntegral_mono_on
        (integrableOn_const (by simp [Real.volume_Icc])) (integrable_gaussianPDFReal _ _).integrableOn
        measurableSet_Icc hpdf
    _ = (gaussianReal 0 1).real (Icc u (u + 1)) := by
      rw [Measure.real, gaussianReal_apply_eq_integral 0 one_ne_zero,
        ENNReal.toReal_ofReal (integral_nonneg (fun x ↦ gaussianPDFReal_nonneg _ _ _))]
    _ ≤ upProbability a n := measureReal_mono (fun _ hx ↦ hx.1) (measure_ne_top _ _)

private theorem up_probability_stride {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      0 < upProbability a n ∧ (step n : ℝ) / upProbability a n < δ := by
  intro δ hδ
  let b := (a + 1) / 2
  have hab : a < b := by dsimp [b]; linarith
  have hb₀ : 0 ≤ b := ha.trans hab.le
  have hb₁ : b < 1 := by dsimp [b]; linarith
  let C := (Real.sqrt (2 * Real.pi))⁻¹
  have hC : 0 < C := by dsimp [C]; positivity
  let r := Real.exp ((b ^ 2 - 1) * Real.log 2)
  have hr₀ : 0 ≤ r := (Real.exp_pos _).le
  have hr : r < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by nlinarith)
    (Real.log_pos (by norm_num)))
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr).div_const C
  have he : ∀ n : ℕ, (step n : ℝ) / (C * Real.exp (-(b ^ 2) * (n * Real.log 2))) =
      r ^ n / C := by
    intro n
    have hd : (step n : ℝ) = Real.exp (-(n * Real.log 2)) := by
      rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), step_coe, inv_pow]
    rw [hd, div_mul_eq_div_div_swap, ← Real.exp_sub, ← Real.exp_nat_mul]
    congr 2
    ring
  have hδt := ht.eventually (gt_mem_nhds (show (0 : ℝ) / C < δ by simpa using hδ))
  filter_upwards [up_probability_lower ha hab, hδt] with n hlow hsmall
  have hpos : 0 < C * Real.exp (-(b ^ 2) * (n * Real.log 2)) := by positivity
  refine ⟨hpos.trans_le hlow, ?_⟩
  exact (div_le_div_of_nonneg_left NNReal.zero_le_coe hpos hlow).trans_lt ((he n).symm ▸ hsmall)

private noncomputable def index (n : ℕ) (x : ℝ≥0) : ℕ := ⌊x / step n⌋₊

private noncomputable def roundDown (n : ℕ) (x : ℝ≥0) : ℝ≥0 := grid n (index n x)

private theorem roundDown_bounds (n : ℕ) (x : ℝ≥0) :
    roundDown n x ≤ x ∧ x < roundDown n x + step n := by
  constructor
  · exact (le_div_iff₀ (step_pos n)).mp (Nat.floor_le zero_le)
  · have H := (div_lt_iff₀ (step_pos n)).mp (Nat.lt_floor_add_one (x / step n))
    simpa [roundDown, grid, index, add_mul] using H

private theorem grid_two (n : ℕ) : grid n (2 ^ (n + 1)) = 2 := by
  rw [pow_succ]
  calc
    grid n (2 ^ n * 2) = 2 * grid n (2 ^ n) := by simp [grid]; ring
    _ = _ := by simp [grid_unit]

private theorem index_le (n : ℕ) {x : ℝ≥0} (hx : x ≤ 2) : index n x ≤ 2 ^ (n + 1) := by
  have H := (roundDown_bounds n x).1.trans (hx.trans_eq (grid_two n).symm)
  have H' : (index n x : ℝ≥0) * step n ≤ (↑(2 ^ (n + 1) : ℕ) : ℝ≥0) * step n := H
  exact_mod_cast (le_of_mul_le_mul_right H' (step_pos n))

private theorem roundDown_adjacent (n : ℕ) (x : ℝ≥0) :
    ∃ j ≤ 1, index (n + 1) x = 2 * index n x + j := by
  have hd : grid (n + 1) (2 * index n x) = roundDown n x := by
    simp [grid, roundDown, step_succ]
    ring
  have h₀ : 2 * index n x ≤ index (n + 1) x := by
    apply (Nat.le_floor_iff zero_le).mpr
    apply (le_div_iff₀ (step_pos (n + 1))).mpr
    change grid (n + 1) (2 * index n x) ≤ x
    rw [hd]
    exact (roundDown_bounds n x).1
  have h₁ : index (n + 1) x < 2 * index n x + 2 := by
    apply (Nat.floor_lt zero_le).mpr
    apply (div_lt_iff₀ (step_pos (n + 1))).mpr
    change x < grid (n + 1) (2 * index n x + 2)
    rw [grid_add, hd]
    have H : grid (n + 1) 2 = step n := by simp [grid, step_succ]; ring
    rw [H]
    exact (roundDown_bounds n x).2
  exact ⟨index (n + 1) x - 2 * index n x, by omega, by omega⟩

private theorem roundDown_tendsto (x : ℝ≥0) :
    Tendsto (fun n ↦ roundDown n x) atTop (𝓝 x) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (g := fun n ↦ (step n : ℝ)) (fun _ ↦ dist_nonneg) (fun n ↦ ?_) ?_
  · rw [dist_comm, NNReal.dist_eq, abs_of_nonneg
      (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (roundDown_bounds n x).1))]
    exact sub_le_iff_le_add.mpr (by rw [add_comm]; exact_mod_cast (roundDown_bounds n x).2.le)
  · exact NNReal.continuous_coe.tendsto 0 |>.comp step_tendsto

private theorem gauge_step_succ_le {n : ℕ} (hn : 2 ≤ n) :
    gauge (step (n + 1)) ≤ (9 / 10 : ℝ) * gauge (step n) := by
  rw [gauge_step, gauge_step, step_succ]
  push_cast
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 10), ← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp := mul_nonneg (show 0 ≤ (31 / 50 : ℝ) * n - 1 by linarith)
    (mul_nonneg (show 0 ≤ (step n : ℝ) from NNReal.zero_le_coe) (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)))
  nlinarith

private theorem roundDown_error {f : ℝ≥0 → ℝ} (hf : Continuous f) {a : ℝ} (ha : 0 ≤ a)
    {N : ℕ} (hN : 2 ≤ N)
    (H : ∀ n ≥ N, ∀ i ≤ 2 ^ (n + 1), ∀ j ≤ 1,
      |f (grid n (i + j)) - f (grid n i)| ≤
        a * Real.sqrt (2 * (grid n j : ℝ) * (n * Real.log 2)))
    {x : ℝ≥0} (hx : x ≤ 2) {m : ℕ} (hm : N ≤ m) :
    |f (roundDown m x) - f x| ≤ 10 * a * gauge (step m) := by
  have ha₀ : Tendsto (fun k : ℕ ↦ f (roundDown (m + k) x)) atTop (𝓝 (f x)) :=
    (hf.tendsto x).comp ((roundDown_tendsto x).comp (by simpa only [add_comm] using tendsto_add_atTop_nat m))
  have hg (k : ℕ) : gauge (step (m + k)) ≤ gauge (step m) * (9 / 10 : ℝ) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc, pow_succ, ← mul_assoc, mul_comm _ (9 / 10 : ℝ)]
      exact (gauge_step_succ_le (by omega)).trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  have hu (k : ℕ) :
      dist (f (roundDown (m + k) x)) (f (roundDown (m + (k + 1)) x)) ≤
        (a * gauge (step m)) * (9 / 10 : ℝ) ^ k := by
    let n := m + k
    obtain ⟨j, hj, hj'⟩ := roundDown_adjacent n x
    have heq : grid (n + 1) (2 * index n x) = roundDown n x := by
      simp [grid, roundDown, step_succ]
      ring
    have hi : 2 * index n x ≤ 2 ^ (n + 1 + 1) := by
      have hh := index_le (n + 1) hx
      omega
    change dist (f (roundDown n x)) (f (roundDown (n + 1) x)) ≤ _
    rw [Real.dist_eq, abs_sub_comm, show roundDown (n + 1) x =
      grid (n + 1) (2 * index n x + j) by rw [roundDown, hj'], ← heq]
    have Hb := H (n + 1) (by omega) _ hi j hj
    have hd : grid (n + 1) j ≤ step (n + 1) := by
      simpa [grid] using grid_mono (n + 1) hj
    have hW : Real.sqrt (2 * (grid (n + 1) j : ℝ) * ((n + 1 : ℕ) * Real.log 2)) ≤
        gauge (step (n + 1)) := by
      rw [gauge_step]
      gcongr
    calc
      _ ≤ _ := Hb
      _ ≤ a * gauge (step (n + 1)) := mul_le_mul_of_nonneg_left hW ha
      _ ≤ a * gauge (step n) := by
        apply mul_le_mul_of_nonneg_left _ ha
        exact (gauge_step_succ_le (by omega)).trans
          (mul_le_of_le_one_left (Real.sqrt_nonneg _) (by norm_num))
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hg k) ha
  have H' := dist_le_of_le_geometric_of_tendsto₀ (9 / 10) _ (by norm_num) hu ha₀
  rw [Nat.add_zero, Real.dist_eq, show (1 - 9 / 10 : ℝ) = 1 / 10 by norm_num] at H'
  linarith

private theorem step_band {h : ℝ≥0} (hh : 0 < h) (hh' : h ≤ 1) :
    ∃ n : ℕ, step (n + 1) < h ∧ h ≤ step n := by
  have H : ∃ n : ℕ, step (n + 1) < h :=
    ((step_tendsto.comp (tendsto_add_atTop_nat 1)).eventually (gt_mem_nhds hh)).exists
  refine ⟨Nat.find H, Nat.find_spec H, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find H) with h0 | hp
  · rw [h0]; simpa [step] using hh'
  · have hlt : Nat.find H - 1 < Nat.find H := by omega
    have hn := Nat.find_min H hlt
    simpa [Nat.sub_add_cancel hp, not_lt] using hn

/-- The upper bound in Lévy's uniform modulus of continuity follows from the
short grid increments and the geometric bound on the rounding error. -/
private theorem ae_modulus (hB : IsBrownianReal B P) {z : ℝ} (hz : 1 < z) :
    ∀ᵐ ω ∂P, ∃ d : ℝ≥0, 0 < d ∧
      ∀ s h : ℝ≥0, s + h ≤ 2 → h ≤ d →
        |inc B s (s + h) ω| ≤ z * gauge h := by
  let a := (z + 1) / 2
  let e := (z - a) / (2 * (a + 1))
  have ha : 1 < a := by dsimp [a]; linarith
  have ha₀ : 0 < a := by linarith
  have He : 0 < z - a := by dsimp [a]; linarith
  have he : 0 < e := by dsimp [e]; positivity
  have hza : a * (1 + e) + e ≤ z := by
    dsimp [e]
    have hne : a + 1 ≠ 0 := by positivity
    field_simp
    nlinarith [mul_pos He ha₀]
  let d₀ := min (e / 2) ((e / (20 * a)) ^ 2 / (2 * (1 + e)))
  have hd₀ : 0 < d₀ := lt_min (by positivity) (by positivity)
  have ht : Tendsto (fun J ↦ (step J : ℝ)) atTop (𝓝 0) :=
    NNReal.continuous_coe.tendsto 0 |>.comp step_tendsto
  obtain ⟨J, hJ⟩ := (ht.eventually (gt_mem_nhds hd₀)).exists
  have hJ₁ : 2 * (step J : ℝ) ≤ e := by linarith [hJ.le.trans (min_le_left _ _)]
  have hJ₂ : 20 * a * Real.sqrt (2 * (step J : ℝ) * (1 + e)) ≤ e := by
    have H := hJ.le.trans (min_le_right _ _)
    have hden : 0 < 2 * (1 + e) := by positivity
    have H' : 2 * (step J : ℝ) * (1 + e) ≤ (e / (20 * a)) ^ 2 := by
      linarith [(le_div_iff₀ hden).mp H]
    have hs := Real.sqrt_le_sqrt H'
    rw [Real.sqrt_sq (by positivity)] at hs
    exact (le_div_iff₀' (by positivity : 0 < 20 * a)).mp hs
  have hM : 1 ≤ 2 ^ J + 1 := Nat.succ_le_succ (Nat.zero_le _)
  filter_upwards [hB.cont, ae_grid_bound hB.toIsPreBrownianReal ha (2 ^ J + 1)]
    with ω hcont hgrid
  obtain ⟨N, hN⟩ := eventually_atTop.1 hgrid
  obtain ⟨K : ℕ, hK⟩ := exists_nat_ge ((J : ℝ) / e)
  let L := max (max N 2) K
  refine ⟨step L, step_pos _, fun s h hsh hsmall ↦ ?_⟩
  rcases eq_or_lt_of_le (zero_le : 0 ≤ h) with rfl | hh
  · simp [inc, gauge]
  have hle : h ≤ 1 := hsmall.trans (by simpa [step] using step_antitone (Nat.zero_le L))
  obtain ⟨n, hn₁, hn₂⟩ := step_band hh hle
  have hn : L ≤ n := by
    by_contra! h
    exact (not_lt_of_ge (hsmall.trans (step_antitone (by omega)))) hn₁
  let m := n + J
  have hm : max N 2 ≤ m := by dsimp [m, L] at *; omega
  have hmn : (m : ℝ) ≤ (1 + e) * n := by
    have H : K ≤ n := by dsimp [L] at hn; omega
    have H' : (J : ℝ) ≤ (n : ℝ) * e :=
      (div_le_iff₀ he).mp (hK.trans (by exact_mod_cast H))
    dsimp [m]
    push_cast
    linarith
  have hlog : (n : ℝ) * Real.log 2 ≤ Real.log (1 / (h : ℝ)) := by
    rw [← step_log]
    exact Real.log_le_log (one_div_pos.mpr (NNReal.coe_pos.mpr (step_pos n)))
      (one_div_le_one_div_of_le (NNReal.coe_pos.mpr hh) (NNReal.coe_le_coe.mpr hn₂))
  have hmesh : (step m : ℝ) ≤ 2 * (step J : ℝ) * h := by
    have hstep : (step n : ℝ) < 2 * h := by
      have H := NNReal.coe_lt_coe.mpr hn₁
      rw [step_succ, NNReal.coe_div] at H
      norm_num at H ⊢
      linarith
    dsimp [m]
    rw [step_add, NNReal.coe_mul]
    linarith [mul_le_mul_of_nonneg_right hstep.le (show 0 ≤ (step J : ℝ) by positivity)]
  have hW : gauge (step m) ≤ Real.sqrt (2 * (step J : ℝ) * (1 + e)) * gauge h := by
    rw [gauge_step, gauge, ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    have H : (m : ℝ) * Real.log 2 ≤ (1 + e) * Real.log (1 / (h : ℝ)) := by
      calc
        _ ≤ ((1 + e) * n) * Real.log 2 := by gcongr
        _ = (1 + e) * (n * Real.log 2) := by ring
        _ ≤ _ := by gcongr
    calc
      _ ≤ 2 * (2 * (step J : ℝ) * h) * ((1 + e) * Real.log (1 / (h : ℝ))) := by
        gcongr
      _ = _ := by ring
  let i := index m s
  let k := index m (s + h)
  let j := k - i
  have hik : i ≤ k := Nat.floor_mono (by gcongr; exact le_self_add)
  have hs : s ≤ 2 := le_self_add.trans hsh
  have hij : k = i + j := by dsimp [j]; omega
  have hdist : grid m j ≤ h + step m := by
    have H₀ := (roundDown_bounds m s).2.le
    have H₁ := (roundDown_bounds m (s + h)).1
    change grid m k ≤ s + h at H₁
    rw [hij, grid_add] at H₁
    change s ≤ grid m i + step m at H₀
    exact le_of_add_le_add_left (H₁.trans (by linarith))
  have hj : j ≤ 2 ^ J + 1 := by
    have H : (j : ℝ≥0) * step m ≤ (↑(2 ^ J + 1 : ℕ) : ℝ≥0) * step m := by
      change grid m j ≤ grid m (2 ^ J + 1)
      rw [grid_add]
      have hscale : grid m (2 ^ J) = step n := by
        change (↑(2 ^ J : ℕ) : ℝ≥0) * step (n + J) = step n
        rw [step_add, mul_left_comm]
        change step n * grid J (2 ^ J) = step n
        rw [grid_unit, mul_one]
      rw [hscale, show grid m 1 = step m by simp [grid]]
      exact hdist.trans (add_le_add_left hn₂ _)
    exact_mod_cast le_of_mul_le_mul_right H (step_pos m)
  have hdist' : (grid m j : ℝ) ≤ (1 + e) * h := by
    have H := NNReal.coe_le_coe.mpr hdist
    push_cast at H
    have H' := mul_le_mul_of_nonneg_right hJ₁ (show 0 ≤ (h : ℝ) by positivity)
    linarith
  have hgrid' := hN m (by omega) i (index_le m hs) j hj
  change |B (grid m (i + j)) ω - B (grid m i) ω| ≤ _ at hgrid'
  rw [← hij] at hgrid'
  have hg : |B (roundDown m (s + h)) ω - B (roundDown m s) ω| ≤
      a * (1 + e) * gauge h := by
    refine hgrid'.trans ?_
    rw [mul_assoc a (1 + e)]
    apply mul_le_mul_of_nonneg_left _ ha₀.le
    rw [gauge, ← Real.sqrt_sq (show 0 ≤ 1 + e by positivity), ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    calc
      _ ≤ 2 * ((1 + e) * (h : ℝ)) * (((1 + e) * n) * Real.log 2) := by gcongr
      _ = (1 + e) ^ 2 * (2 * h * (n * Real.log 2)) := by ring
      _ ≤ _ := by gcongr
  have hr (x : ℝ≥0) (hx : x ≤ 2) :=
    roundDown_error hcont ha₀.le (N := max N 2) (by omega)
      (fun l hl i hi j hj ↦ hN l (by omega) i hi j (hj.trans hM)) hx hm
  have hsum : |B (s + h) ω - B s ω| ≤
      a * (1 + e) * gauge h + 20 * a * gauge (step m) := by
    calc
      _ ≤ |B (s + h) ω - B (roundDown m (s + h)) ω| +
        |B (roundDown m (s + h)) ω - B (roundDown m s) ω| +
        |B (roundDown m s) ω - B s ω| := by
          exact (abs_sub_le _ (B (roundDown m s) ω) _).trans
            (add_le_add_left (abs_sub_le _ _ _) _)
      _ ≤ _ := by rw [abs_sub_comm (B (s + h) ω)]; linarith [hr _ hsh, hr _ hs]
  change |B (s + h) ω - B s ω| ≤ _
  refine hsum.trans ?_
  have hw₀ : 0 ≤ gauge h := Real.sqrt_nonneg _
  calc
    _ ≤ a * (1 + e) * gauge h + e * gauge h := by
      apply add_le_add_right
      calc
        _ ≤ 20 * a * (Real.sqrt (2 * (step J : ℝ) * (1 + e)) * gauge h) := mul_le_mul_of_nonneg_left hW (by positivity)
        _ = (20 * a * Real.sqrt (2 * (step J : ℝ) * (1 + e))) * gauge h := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hJ₂ hw₀
    _ = (a * (1 + e) + e) * gauge h := by ring
    _ ≤ _ := by gcongr

/-- The time interval reserved before an upward test at scale `step n` has
length `(step n)^2`. -/
private noncomputable def window (n : ℕ) := step (n + n)

private noncomputable def child (x : ℝ≥0) (m j : ℕ) := x + grid m (2 * j)

private def upward (B : ℝ≥0 → Ω → ℝ) (a : ℝ) (n : ℕ) (x : ℝ≥0) (ω : Ω) : Prop :=
  a * gauge (step n) ≤ inc B (x + window n) (x + window n + step n) ω

private def downwardBound (B : ℝ≥0 → Ω → ℝ) (k : ℕ) (x : ℝ≥0) (ω : Ω) : Prop :=
  -(1 / 16 : ℝ) * gauge (step k) ≤ inc B x (x + step k) ω

private theorem window_le_step (n : ℕ) : window n ≤ step n :=
  step_antitone (Nat.le_add_right _ _)

private theorem child_fit {M m n : ℕ} (h : grid m (2 * M) ≤ window n)
    (x : ℝ≥0) (j : Fin M) :
    child x m j + window m + step m ≤ x + window n := by
  calc
    _ ≤ x + (grid m (2 * j) + grid m 2) := by
      have H := window_le_step m
      have H' : grid m 2 = step m + step m := by simp [grid, two_mul]
      dsimp [child]
      rw [H']
      linarith
    _ = x + grid m (2 * (j + 1)) := by rw [Nat.mul_add, mul_one, grid_add]
    _ ≤ _ := by
      gcongr
      exact (grid_mono m (Nat.mul_le_mul_left 2 j.isLt)).trans h

private theorem independent_children (hB : IsPreBrownianReal B P)
    (M m : ℕ) (x : ℝ≥0) :
    iIndepFun (fun j : Fin M ↦ inc B (child x m j + window m)
      (child x m j + window m + step m)) P := by
  apply (incs_gaussian hB _ _).iIndepFun_of_covariance_eq_zero
  have H (i j : Fin M) (hij : i < j) : child x m i + window m + step m ≤
      child x m j + window m := by
    have H := grid_mono m (show 2 * (i : ℕ) + 1 ≤ 2 * (j : ℕ) by
      have := Fin.val_fin_lt.mp hij
      omega)
    rw [grid_add, show grid m 1 = step m by simp [grid]] at H
    dsimp [child]
    linarith
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact inc_cov_zero hB le_self_add (H i j h) le_self_add
  · rw [covariance_comm]
    exact inc_cov_zero hB le_self_add (H j i h) le_self_add

private theorem no_success (hB : IsPreBrownianReal B P) (x : ℝ≥0) (a : ℝ) (m M : ℕ) :
    P.real {ω | ∀ j : Fin M, ¬ upward B a m (child x m j) ω} =
      (1 - upProbability a m) ^ M := by
  have H := indep_measure_real (independent_children hB M m x)
    (fun _ ↦ Iio (a * gauge (step m))) (fun _ ↦ measurableSet_Iio)
  rw [show (⋂ j : Fin M, (inc B (child x m j + window m)
      (child x m j + window m + step m)) ⁻¹' Iio (a * gauge (step m))) =
      {ω | ∀ j : Fin M, ¬ upward B a m (child x m j) ω} by
    ext ω
    simp [upward, not_le]] at H
  rw [H]
  have Heq (j : Fin M) :
      P.real (inc B (child x m j + window m) (child x m j + window m + step m)
        ⁻¹' Iio (a * gauge (step m))) = 1 - upProbability a m := by
    rw [← compl_Ici, preimage_compl]
    rw [measureReal_compl₀ ((inc_gaussian hB _ _).aemeasurable.nullMeasurableSet_preimage
      measurableSet_Ici)]
    have hOne : P.real univ = 1 := by simp
    rw [hOne]
    rw [← up_probability hB (child x m j + window m) a m]
    rfl
  simp [Heq]

private theorem gauge_exp (n : ℕ) (a : ℝ) :
    -(a * gauge (step n)) ^ 2 / (2 * (step n : ℝ)) =
      -(a ^ 2) * (n * Real.log 2) := by
  rw [gauge_step, mul_pow, Real.sq_sqrt (by positivity)]
  have hn := NNReal.coe_pos.mpr (step_pos n)
  field_simp

private theorem upward_chernoff (hB : IsPreBrownianReal B P) (x : ℝ≥0) (n : ℕ) {a : ℝ}
    (ha : 0 ≤ a) : P.real {ω | upward B a n x ω} ≤
      Real.exp (-(a ^ 2) * (n * Real.log 2)) := by
  exact ((inc_tail hB (x + window n) (step_pos n)
    (mul_nonneg ha (Real.sqrt_nonneg _))).1).trans_eq (congrArg _ (gauge_exp n a))

private theorem joint_chernoff (hB : IsPreBrownianReal B P)
    {n m k : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {x y : ℝ≥0}
    (hxy : y + window m + step m ≤ x + window n) :
    P.real {ω | upward B a n x ω ∧ upward B b m y ω ∧ ¬ downwardBound B k y ω} ≤
      P.real {ω | upward B a n x ω} * upProbability b m *
        Real.exp (-((1 / 16 : ℝ) ^ 2) * (k * Real.log 2)) := by
  let s : Fin 3 → ℝ≥0 := ![x + window n, y + window m, y]
  let t : Fin 3 → ℝ≥0 := ![x + window n + step n, y + window m + step m, y + step k]
  have HG := incs_gaussian hB s t
  let X := inc B (x + window n) (x + window n + step n)
  let Y := inc B (y + window m) (y + window m + step m)
  let Z := inc B y (y + step k)
  have HG' : HasGaussianLaw (fun ω i ↦ (![X, Y, Z] : Fin 3 → Ω → ℝ) i ω) P := by
    exact HG.congr (ae_of_all _ fun ω ↦ funext fun i ↦ by fin_cases i <;> rfl)
  have cXY : cov[X, Y; P] = 0 := by
    rw [covariance_comm]
    exact inc_cov_zero hB le_self_add hxy le_self_add
  have vx : 0 < variance X P := by
    rw [inc_variance hB]
    exact NNReal.coe_pos.mpr (step_pos n)
  have vy : 0 < variance Y P := by
    rw [inc_variance hB]
    exact NNReal.coe_pos.mpr (step_pos m)
  have H := joint_tail (a := a * gauge (step n)) (b := b * gauge (step m))
    (c := (1 / 16) * gauge (step k)) HG' (inc_mean hB _ _) (inc_mean hB _ _) (inc_mean hB _ _)
    vx vy cXY (inc_cov_nonneg hB le_self_add le_self_add)
    (inc_cov_nonneg hB le_self_add le_self_add)
    (mul_nonneg ha (Real.sqrt_nonneg _)) (mul_nonneg hb (Real.sqrt_nonneg _))
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 16) (Real.sqrt_nonneg
      (2 * (step k : ℝ) * Real.log (1 / (step k : ℝ)))))
    (NNReal.coe_pos.mpr (step_pos k)) (le_of_eq (inc_variance hB y _))
  have hY := up_probability hB (y + window m) b m
  change P.real {ω | b * gauge (step m) ≤ Y ω} = _ at hY
  rw [gauge_exp, hY] at H
  have H' : P.real {ω | upward B a n x ω ∧ upward B b m y ω ∧
      inc B y (y + step k) ω ≤ -((1 / 16) * gauge (step k))} ≤ _ := H
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans H'
  intro ω h
  exact ⟨h.1, h.2.1, (not_le.mp h.2.2).le.trans_eq (neg_mul _ _)⟩

private noncomputable def minimumUp : ℝ := 1023 / 1024

private noncomputable def targetUp (l : ℕ) : ℝ := 1 - (1024 + (l : ℝ))⁻¹

private theorem targetUp_bounds (l : ℕ) : minimumUp ≤ targetUp l ∧ targetUp l < 1 := by
  unfold minimumUp targetUp
  constructor
  · have H : (1024 + (l : ℝ))⁻¹ ≤ (1024 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) (le_add_of_nonneg_right (by positivity))
    linarith
  · have H : 0 < (1024 + (l : ℝ))⁻¹ := by positivity
    linarith

private theorem targetUp_tendsto : Tendsto targetUp atTop (𝓝 1) := by
  have H : Tendsto (fun l : ℕ ↦ (1024 + (l : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
  change Tendsto (fun l : ℕ ↦ (1 : ℝ) - (1024 + (l : ℝ))⁻¹) atTop (𝓝 1)
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub H

private theorem exists_trials (n : ℕ) {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) :
    ∃ m M : ℕ, n < m ∧ 0 < M ∧ grid m (2 * M) ≤ window n ∧
      2 * (n : ℝ) + 1 ≤ M * upProbability a m ∧
      (M : ℝ) * upProbability a m ≤ 2 * (n : ℝ) + 2 := by
  let C := 2 * (n : ℝ) + 1
  let δ := (window n : ℝ) / (2 * (C + 1))
  have hC : 0 < C := by dsimp [C]; positivity
  have hδ : 0 < δ := by
    exact div_pos (NNReal.coe_pos.mpr (step_pos _)) (by positivity)
  have he := up_probability_stride ha ha' δ hδ
  obtain ⟨m, hm, hp, hstride⟩ := ((eventually_gt_atTop n).and he).exists
  let p := upProbability a m
  have hp₁ : p ≤ 1 := up_probability_le_one a m
  let M := ⌈C / p⌉₊
  have hM : 0 < M := Nat.ceil_pos.mpr (div_pos hC hp)
  have hM₀ : C ≤ (M : ℝ) * p := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have hM₁ : (M : ℝ) * p ≤ C + 1 := by
    have H := mul_le_mul_of_nonneg_right
      (Nat.ceil_lt_add_one ((div_pos hC hp).le)).le hp.le
    rw [add_mul, div_mul_cancel₀ _ hp.ne', one_mul] at H
    linarith
  refine ⟨m, M, hm, hM, ?_, hM₀, by dsimp [C] at hM₁; linarith⟩
  have hgrid : ((grid m (2 * M) : ℝ≥0) : ℝ) = 2 * ((M : ℝ) * p) *
      ((step m : ℝ) / p) := by
    have H : ((grid m (2 * M) : ℝ≥0) : ℝ) = 2 * (M : ℝ) * (step m : ℝ) := by
      simp [grid]
    rw [H]
    field_simp [show p ≠ 0 from hp.ne']
  apply NNReal.coe_le_coe.mp
  rw [hgrid]
  calc
    _ ≤ 2 * (C + 1) * δ := by
      exact mul_le_mul (by linarith) hstride.le (by positivity) (by positivity)
    _ = _ := by dsimp [δ]; field_simp

private noncomputable def downRate : ℝ := Real.exp (-((1 / 16 : ℝ) ^ 2) * Real.log 2)

private noncomputable def badRate : ℝ :=
  Real.exp ((1 - minimumUp ^ 2 - (1 / 16) ^ 2) * Real.log 2)

private noncomputable def missRate : ℝ := Real.exp (Real.log 2 - 2)

private theorem rates : (0 < downRate ∧ downRate < 1) ∧ (0 < badRate ∧ badRate < 1) ∧
    (0 < missRate ∧ missRate < 1) := by
  have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  exact ⟨⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩,
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by unfold minimumUp; linarith)⟩,
    Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith [Real.log_two_lt_d9])⟩

private def badLevel (B : ℝ≥0 → Ω → ℝ) (a b : ℝ) (n m M : ℕ) : Set Ω :=
  ⋃ i : Fin (2 ^ n),
    let x := grid n i
    {ω | ∀ j : Fin M, ¬ upward B b m (child x m j) ω} ∪
      ⋃ j : Fin M, ⋃ k ∈ Finset.Icc n m,
        {ω | upward B a n x ω ∧ upward B b m (child x m j) ω ∧
          ¬ downwardBound B k (child x m j) ω}

private noncomputable def levelCost (n : ℕ) :=
  missRate ^ n + ((2 * (n : ℝ) + 2) / (1 - downRate)) * badRate ^ n

private theorem levelCost_nonneg (n : ℕ) : 0 ≤ levelCost n := by
  unfold levelCost
  have := rates.1.1
  have := rates.2.1.1
  have := rates.2.2.1
  have := rates.1.2
  positivity

private theorem levelCost_summable : Summable levelCost := by
  unfold levelCost
  have hr := rates.2.1
  have H := (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
    (r := badRate) (by simpa [Real.norm_eq_abs, abs_of_pos hr.1] using hr.2)).mul_left
      (2 / (1 - downRate))
  have H' := (summable_geometric_of_lt_one hr.1.le hr.2).mul_left (2 / (1 - downRate))
  refine (summable_geometric_of_lt_one rates.2.2.1.le rates.2.2.2).add
    ((H.add H').congr (fun n ↦ ?_))
  simp only [pow_one]
  ring

/-- A level can fail if a window has no successful child test, or if a
successful parent and child are accompanied by a large downward increment
at the child. The latter bound sums over all intervening dyadic scales. -/
private theorem bad_level_measure (hB : IsPreBrownianReal B P)
    {a b : ℝ} (ha : minimumUp ≤ a) (hb : 0 ≤ b) {n m M : ℕ} (hM : 0 < M)
    (hnm : n ≤ m) (hfit : grid m (2 * M) ≤ window n)
    (hc₁ : 2 * (n : ℝ) + 1 ≤ M * upProbability b m)
    (hc₂ : (M : ℝ) * upProbability b m ≤ 2 * (n : ℝ) + 2) :
    P.real (badLevel B a b n m M) ≤ levelCost n := by
  have ha₀ : 0 ≤ a := (by norm_num [minimumUp] : 0 ≤ minimumUp).trans ha
  have hr := rates.1
  let p := upProbability b m
  have hp₁ : p ≤ 1 := up_probability_le_one _ _
  let U := Real.exp (-(minimumUp ^ 2) * (n * Real.log 2))
  have hU (x : ℝ≥0) : P.real {ω | upward B a n x ω} ≤ U := by
    apply (upward_chernoff hB x n ha₀).trans (Real.exp_le_exp.mpr _)
    have H : minimumUp ^ 2 ≤ a ^ 2 :=
      pow_le_pow_left₀ (by norm_num [minimumUp]) ha 2
    exact mul_le_mul_of_nonneg_right (neg_le_neg H) (by positivity)
  have hmiss (x : ℝ≥0) :
      P.real {ω | ∀ j : Fin M, ¬ upward B b m (child x m j) ω} ≤
        Real.exp (-2 * n) := by
    rw [no_success hB]
    have H := Real.one_sub_div_pow_le_exp_neg (n := M) (t := (M : ℝ) * p)
      (mul_le_of_le_one_right (by positivity) hp₁)
    rw [mul_div_cancel_left₀ _ (by exact_mod_cast hM.ne')] at H
    exact H.trans (Real.exp_le_exp.mpr (by dsimp [p]; linarith))
  have hdown (x : ℝ≥0) (j : Fin M) :
      P.real (⋃ k ∈ Finset.Icc n m, {ω | upward B a n x ω ∧
          upward B b m (child x m j) ω ∧ ¬ downwardBound B k (child x m j) ω}) ≤
        U * p * (downRate ^ n / (1 - downRate)) := by
    have hsum : ∑ k ∈ Finset.Icc n m, downRate ^ k ≤ downRate ^ n / (1 - downRate) := by
      have H := ((summable_geometric_of_lt_one hr.1.le hr.2).mul_left (downRate ^ n))
      calc
        _ = ∑ d ∈ Finset.Icc 0 (m - n), downRate ^ n * downRate ^ d := by
          refine Finset.sum_bij (fun k _ ↦ k - n) ?_ ?_ ?_ ?_
          · intro k hk
            simp only [Finset.mem_Icc] at hk ⊢
            omega
          · intro k hk l hl h
            simp only [Finset.mem_Icc] at hk hl
            omega
          · intro d hd
            simp only [Finset.mem_Icc] at hd
            exact ⟨n + d, Finset.mem_Icc.mpr (by omega), by omega⟩
          · intro k hk
            have hh := (Finset.mem_Icc.mp hk).1
            rw [← pow_add, Nat.add_sub_of_le hh]
        _ ≤ ∑' d : ℕ, downRate ^ n * downRate ^ d := H.sum_le_tsum _ (fun _ _ ↦ mul_nonneg (pow_nonneg hr.1.le _) (pow_nonneg hr.1.le _))
        _ = _ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hr.1.le hr.2, div_eq_mul_inv]
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    calc
      _ ≤ ∑ k ∈ Finset.Icc n m, U * p * downRate ^ k := by
        apply Finset.sum_le_sum
        intro k hk
        have H := joint_chernoff hB ha₀ hb (child_fit hfit x j) (k := k)
        have he : Real.exp (-((1 / 16 : ℝ) ^ 2) * (k * Real.log 2)) = downRate ^ k := by
          rw [downRate, ← Real.exp_nat_mul]
          congr 1
          ring
        rw [he] at H
        exact H.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hU x) measureReal_nonneg) (pow_nonneg hr.1.le _))
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hsum (by dsimp [U, p, upProbability]; positivity)
  have hper (x : ℝ≥0) :
      P.real ({ω | ∀ j : Fin M, ¬ upward B b m (child x m j) ω} ∪
        ⋃ j : Fin M, ⋃ k ∈ Finset.Icc n m,
          {ω | upward B a n x ω ∧ upward B b m (child x m j) ω ∧
            ¬ downwardBound B k (child x m j) ω}) ≤
        Real.exp (-2 * n) + U * (2 * (n : ℝ) + 2) * (downRate ^ n / (1 - downRate)) := by
    refine (measureReal_union_le _ _).trans (add_le_add (hmiss x) ?_)
    refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum
      (fun j _ ↦ hdown x j)).trans ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show (M : ℝ) * (U * p * (downRate ^ n / (1 - downRate))) =
      U * ((M : ℝ) * p) * (downRate ^ n / (1 - downRate)) by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc₂ (Real.exp_nonneg _))
      (div_nonneg (pow_nonneg hr.1.le _) (sub_nonneg.mpr hr.2.le))
  have hscale : (2 : ℝ) ^ n = Real.exp (n * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have he₁ : (2 : ℝ) ^ n * Real.exp (-2 * n) = missRate ^ n := by
    rw [hscale, ← Real.exp_add, missRate, ← Real.exp_nat_mul]
    congr 1
    ring
  have he₂ : (2 : ℝ) ^ n * U * downRate ^ n = badRate ^ n := by
    rw [hscale, downRate, ← Real.exp_nat_mul, badRate, ← Real.exp_nat_mul]
    dsimp [U]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  unfold badLevel
  refine (measureReal_iUnion_fintype_le _).trans ?_
  refine (Finset.sum_le_sum (fun (i : Fin (2 ^ n)) _ ↦ hper (grid n i))).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  unfold levelCost
  rw [← he₁, ← he₂]
  ring_nf
  exact le_rfl

private theorem grid_scale (n m i : ℕ) :
    grid (n + m) (i * 2 ^ m) = grid n i := by
  unfold grid
  rw [Nat.cast_mul, step_add]
  calc
    _ = (i : ℝ≥0) * step n * ((↑(2 ^ m : ℕ) : ℝ≥0) * step m) := by ring
    _ = _ := by change _ * grid m (2 ^ m) = _; rw [grid_unit, mul_one]

private theorem grid_window_le_one {n : ℕ} (i : Fin (2 ^ n)) :
    grid n i + window n ≤ 1 := by
  calc
    _ ≤ grid n i + step n := by gcongr; exact window_le_step n
    _ = grid n (i + 1) := by rw [grid_add]; simp [grid]
    _ ≤ _ := (grid_mono n i.isLt).trans_eq (grid_unit n)

private theorem child_grid {n m M : ℕ} (hnm : n ≤ m) (hfit : grid m (2 * M) ≤ window n)
    (i : Fin (2 ^ n)) (j : Fin M) :
    ∃ k : Fin (2 ^ m), grid m k = child (grid n i) m j := by
  let k := (i : ℕ) * 2 ^ (m - n) + 2 * (j : ℕ)
  have he : grid m k = child (grid n i) m j := by
    rw [show grid m k = grid m ((i : ℕ) * 2 ^ (m - n)) + grid m (2 * (j : ℕ)) from
      grid_add _ _ _]
    rw [show grid m ((i : ℕ) * 2 ^ (m - n)) = grid n i by
      simpa only [Nat.add_sub_of_le hnm] using grid_scale n (m - n) i]
    rfl
  have H := (child_fit hfit (grid n i) j).trans (grid_window_le_one i)
  have hk : grid m k < grid m (2 ^ m) := by
    rw [he, grid_unit]
    exact (lt_add_of_pos_right _ (step_pos m)).trans_le
      ((add_le_add_left (show child (grid n i) m j ≤ child (grid n i) m j + window m
        from le_self_add) (step m)).trans H)
  exact ⟨⟨k, lt_of_not_ge (fun h ↦ not_le_of_gt hk (grid_mono m h))⟩, he⟩

omit [MeasurableSpace Ω] in
private theorem good_level_child {a b : ℝ} {n m M : ℕ} (hnm : n ≤ m)
    (hfit : grid m (2 * M) ≤ window n)
    {ω : Ω} (hω : ω ∉ badLevel B a b n m M) (i : Fin (2 ^ n)) :
    ∃ j : Fin (2 ^ m),
      grid n i ≤ grid m j ∧ grid m j + window m ≤ grid n i + window n ∧
      upward B b m (grid m j) ω ∧ (upward B a n (grid n i) ω →
        ∀ k, n ≤ k → k ≤ m → downwardBound B k (grid m j) ω) := by
  classical
  have hex : ∃ j : Fin M, upward B b m (child (grid n i) m j) ω := by
    by_contra! h
    exact hω (mem_iUnion.mpr ⟨i, Or.inl h⟩)
  obtain ⟨j, hj⟩ := hex
  obtain ⟨k, hk⟩ := child_grid hnm hfit i j
  refine ⟨k, ?_⟩
  rw [hk]
  refine ⟨le_self_add, le_self_add.trans (child_fit hfit (grid n i) j), hj, ?_⟩
  intro hi l hl hl'
  by_contra hdown
  exact hω (mem_iUnion.mpr ⟨i, Or.inr (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨l,
    mem_iUnion.mpr ⟨Finset.mem_Icc.mpr ⟨hl, hl'⟩, hi, hj, hdown⟩⟩⟩)⟩)

/-- After the last failed level, a chain starts at a successful child of the
grid point zero and extends inside the reserved windows. -/
private theorem ae_chain (hB : IsPreBrownianReal B P) :
    ∀ᵐ ω ∂P, ∃ (n : ℕ → ℕ) (a : ℕ → ℝ) (x : ℕ → ℝ≥0),
      StrictMono n ∧ Tendsto a atTop (𝓝 1) ∧ (∀ j, x j + window (n j) ≤ 1) ∧
      (∀ j, upward B (a j) (n j) (x j) ω) ∧
      (∀ j, x j ≤ x (j + 1) ∧ x (j + 1) + window (n (j + 1)) ≤ x j + window (n j)) ∧
      (∀ j k, n j ≤ k → k ≤ n (j + 1) → downwardBound B k (x (j + 1)) ω) := by
  classical
  have htarget (l : ℕ) : 0 ≤ targetUp l :=
    (by norm_num [minimumUp] : 0 ≤ minimumUp).trans (targetUp_bounds l).1
  choose next count hnext hcount hfit hmin hmax using fun l n : ℕ ↦
    exists_trials n (htarget (l + 1)) (targetUp_bounds (l + 1)).2
  let s : ℕ → ℕ := Nat.rec 2 (fun l n ↦ next l n)
  let M (l : ℕ) := count l (s l)
  have hs (l : ℕ) : s l < s (l + 1) := hnext l (s l)
  have hs' : StrictMono s := strictMono_nat_of_lt_succ hs
  have hF (l : ℕ) : grid (s (l + 1)) (2 * M l) ≤ window (s l) := hfit l (s l)
  let E (l : ℕ) := badLevel B (targetUp l) (targetUp (l + 1)) (s l) (s (l + 1)) (M l)
  have hE (l : ℕ) : P.real (E l) ≤ levelCost (s l) :=
    bad_level_measure hB (targetUp_bounds l).1 (htarget (l + 1)) (hcount l (s l))
      (hs l).le (hF l) (hmin l (s l)) (hmax l (s l))
  have HB := borel_cantelli_real E _ (levelCost_summable.comp_injective hs'.injective)
    (fun l ↦ levelCost_nonneg (s l)) hE
  filter_upwards [HB] with ω hω
  obtain ⟨L, hL⟩ := eventually_atTop.1 hω
  have G (l : ℕ) (hl : L ≤ l) :=
    good_level_child (hs l).le (hF l) (hL l hl)
  obtain ⟨i₀, _, _, hi₀, _⟩ := G L le_rfl ⟨0, by positivity⟩
  let n (j : ℕ) := s (L + 1 + j)
  let a (j : ℕ) := targetUp (L + 1 + j)
  let State (j : ℕ) := {i : Fin (2 ^ n j) // upward B (a j) (n j) (grid (n j) i) ω}
  let x (j : ℕ) (i : State j) := grid (n j) i.1
  have ext (j : ℕ) (i : State j) : ∃ k : State (j + 1),
      x j i ≤ x (j + 1) k ∧ x (j + 1) k + window (n (j + 1)) ≤ x j i + window (n j) ∧
      ∀ l, n j ≤ l → l ≤ n (j + 1) → downwardBound B l (x (j + 1) k) ω := by
    obtain ⟨k, h₁, h₂, hk, h₃⟩ := G (L + 1 + j) (by omega) i.1
    exact ⟨⟨k, hk⟩, h₁, h₂, h₃ i.2⟩
  choose nextState hState using ext
  let chosen : ∀ j, State j := Nat.rec ⟨i₀, hi₀⟩ nextState
  refine ⟨n, a, fun j ↦ x j (chosen j), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hs'.comp (strictMono_id.const_add _)
  · have Ht : Tendsto (fun j : ℕ ↦ L + 1 + j) atTop atTop := by
      convert tendsto_add_atTop_nat (L + 1) using 1
      exact funext fun j ↦ Nat.add_comm _ _
    exact targetUp_tendsto.comp Ht
  · exact fun j ↦ grid_window_le_one (chosen j).1
  · exact fun j ↦ (chosen j).2
  · exact fun j ↦ ⟨(hState j (chosen j)).1, (hState j (chosen j)).2.1⟩
  · exact fun j ↦ (hState j (chosen j)).2.2

private theorem ae_all_moduli (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, ∀ z : ℝ, 1 < z → ∃ d : ℝ≥0, 0 < d ∧
      ∀ s h : ℝ≥0, s + h ≤ 2 → h ≤ d → |inc B s (s + h) ω| ≤ z * gauge h := by
  have H (q : ℚ) : ∀ᵐ ω ∂P, 1 < (q : ℝ) → ∃ d : ℝ≥0, 0 < d ∧
      ∀ s h : ℝ≥0, s + h ≤ 2 → h ≤ d → |inc B s (s + h) ω| ≤ (q : ℝ) * gauge h := by
    by_cases hq : (1 : ℝ) < q
    · exact (ae_modulus hB hq).mono (fun _ h _ ↦ h)
    · exact ae_of_all _ (fun _ h ↦ False.elim (hq h))
  filter_upwards [ae_all_iff.mpr H] with ω hω z hz
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hz
  obtain ⟨d, hd, H'⟩ := hω q hq
  exact ⟨d, hd, fun s h hsh hhd ↦ (H' s h hsh hhd).trans
    (mul_le_mul_of_nonneg_right hq'.le (Real.sqrt_nonneg _))⟩

private theorem log_small {h : ℝ≥0} (hh : 0 < h) (hh₈ : h ≤ step 8) :
    8 * Real.log 2 ≤ Real.log (1 / (h : ℝ)) := by
  rw [← show Real.log (1 / (step 8 : ℝ)) = 8 * Real.log 2 by rw [step_log]; norm_num]
  exact Real.log_le_log (one_div_pos.mpr (NNReal.coe_pos.mpr (step_pos 8)))
    (one_div_le_one_div_of_le (NNReal.coe_pos.mpr hh) (NNReal.coe_le_coe.mpr hh₈))

private theorem gauge_mono {h k : ℝ≥0} (hhk : h ≤ k) (hk : k ≤ step 8) :
    gauge h ≤ gauge k := by
  have H : (step 8 : ℝ) ≤ Real.exp (-1) := by
    have H' := log_small (step_pos 8) (le_refl (step 8))
    rw [one_div, Real.log_inv] at H'
    exact (Real.log_le_iff_le_exp (NNReal.coe_pos.mpr (step_pos 8))).mp
      (by linarith [Real.log_two_gt_d9])
  have hk' : (k : ℝ) ≤ Real.exp (-1) := (NNReal.coe_le_coe.mpr hk).trans H
  have Hr := Real.mul_log_strictAntiOn.antitoneOn
    (show (h : ℝ) ∈ Icc 0 (Real.exp (-1)) from
      ⟨NNReal.zero_le_coe, (NNReal.coe_le_coe.mpr hhk).trans hk'⟩)
    (show (k : ℝ) ∈ Icc 0 (Real.exp (-1)) from ⟨NNReal.zero_le_coe, hk'⟩)
    (NNReal.coe_le_coe.mpr hhk)
  simp only [gauge, one_div, Real.log_inv]
  apply Real.sqrt_le_sqrt
  linarith

private theorem gauge_half {h : ℝ≥0} (hh : 0 < h) (hh₈ : h ≤ step 8) :
    gauge (h / 2) ≤ (3 / 4 : ℝ) * gauge h := by
  have hl := log_small hh hh₈
  have hg : Real.log (1 / ((h / 2 : ℝ≥0) : ℝ)) = Real.log (1 / (h : ℝ)) + Real.log 2 := by
    rw [NNReal.coe_div, NNReal.coe_ofNat, show (1 : ℝ) / ((h : ℝ) / 2) = 1 / h * 2 by ring]
    exact Real.log_mul (one_div_ne_zero (NNReal.coe_pos.mpr hh).ne') (by norm_num)
  rw [gauge, gauge, hg, NNReal.coe_div, NNReal.coe_ofNat,
    ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 4), ← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  have H := mul_le_mul_of_nonneg_right hl (show 0 ≤ (h : ℝ) by positivity)
  nlinarith

private theorem window_gauge (n : ℕ) :
    gauge (window n) = Real.sqrt (2 * (step n : ℝ)) * gauge (step n) := by
  rw [window, gauge_step, gauge_step, step_add, NNReal.coe_mul, Nat.cast_add,
    ← Real.sqrt_mul (by positivity)]
  congr 1
  ring

private theorem window_tendsto : Tendsto window atTop (𝓝 0) := by
  have H : ∀ n : ℕ, window n ≤ step n := window_le_step
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds step_tendsto
    (fun _ ↦ zero_le) H

private noncomputable def shiftLoss (z : ℝ) (n : ℕ) : ℝ :=
  2 * z * Real.sqrt (2 * (step n : ℝ))

private theorem shiftLoss_tendsto (z : ℝ) : Tendsto (shiftLoss z) atTop (𝓝 0) := by
  have H : Tendsto (fun n ↦ (step n : ℝ)) atTop (𝓝 0) :=
    NNReal.continuous_coe.tendsto 0 |>.comp step_tendsto
  change Tendsto (fun n ↦ 2 * z * Real.sqrt (2 * (step n : ℝ))) atTop (𝓝 0)
  simpa only [mul_zero, Real.sqrt_zero] using ((H.const_mul (2 : ℝ)).sqrt.const_mul (2 * z))

omit [MeasurableSpace Ω] in
private theorem shift_increment {ω : Ω} {z : ℝ} (hz : 0 ≤ z) {d : ℝ≥0}
    (H : ∀ s h : ℝ≥0, s + h ≤ 2 → h ≤ d → |inc B s (s + h) ω| ≤ z * gauge h)
    {x y h w : ℝ≥0} (hxy : x ≤ y) (hy : y ≤ x + w) (hyh : y + h ≤ 2)
    (hw : w ≤ d) (hw₈ : w ≤ step 8) :
    |inc B x (x + h) ω - inc B y (y + h) ω| ≤ 2 * z * gauge w := by
  obtain ⟨a, rfl⟩ := exists_add_of_le hxy
  have ha : a ≤ w := le_of_add_le_add_left hy
  have h₀ := H x a ((le_self_add : x + a ≤ x + a + h).trans hyh) (ha.trans hw)
  have h₁ := H (x + h) a (by simpa only [add_right_comm] using hyh) (ha.trans hw)
  change |B (x + a) ω - B x ω| ≤ _ at h₀
  change |B (x + h + a) ω - B (x + h) ω| ≤ _ at h₁
  rw [show inc B x (x + h) ω - inc B (x + a) (x + a + h) ω =
    (B (x + h) ω - B (x + h + a) ω) + (B (x + a) ω - B x ω) by
      simp only [inc, add_right_comm x a h]
      ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_sub_comm (B (x + h) ω)]
  have H' := mul_le_mul_of_nonneg_left (gauge_mono ha hw₈) hz
  linarith

private theorem step_index_band {n : ℕ → ℕ} (hn : StrictMono n) (J k : ℕ) (hk : n J ≤ k) :
    ∃ j ≥ J, n j ≤ k ∧ k ≤ n (j + 1) := by
  have H : ∃ a : ℕ, k ≤ n (J + a + 1) := ⟨k, by
    exact (show k ≤ J + k + 1 by omega).trans (hn.id_le (J + k + 1))⟩
  let a := Nat.find H
  refine ⟨J + a, by omega, ?_, Nat.find_spec H⟩
  rcases Nat.eq_zero_or_pos a with h | h
  · simpa only [h, Nat.add_zero] using hk
  · have hh : a - 1 < Nat.find H := by change a - 1 < a; omega
    have H' := not_le.mp (Nat.find_min H hh)
    have hc : J + (a - 1) + 1 = J + a := by omega
    exact (hc ▸ H').le

omit [MeasurableSpace Ω] in
open OMA.S_mo_196711 in
private theorem fast_of_chain {ω : Ω}
    (H : ∀ z : ℝ, 1 < z → ∃ d : ℝ≥0, 0 < d ∧
      ∀ s h : ℝ≥0, s + h ≤ 2 → h ≤ d → |inc B s (s + h) ω| ≤ z * gauge h)
    {n : ℕ → ℕ} {a : ℕ → ℝ} {x : ℕ → ℝ≥0} (hn : StrictMono n)
    (ha : Tendsto a atTop (𝓝 1)) (hx : ∀ j, x j + window (n j) ≤ 1)
    (hup : ∀ j, upward B (a j) (n j) (x j) ω)
    (hnest : ∀ j, x j ≤ x (j + 1) ∧ x (j + 1) + window (n (j + 1)) ≤ x j + window (n j))
    (hdown : ∀ j k, n j ≤ k → k ≤ n (j + 1) → downwardBound B k (x (j + 1)) ω) :
    ∃ t : ℝ≥0, t ≤ 1 ∧ FastUp B ω t ∧ ¬ FastDown B ω t := by
  let I (j : ℕ) := Icc (x j) (x j + window (n j))
  obtain ⟨t, ht⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed I
    (fun j ↦ Icc_subset_Icc (hnest j).1 (hnest j).2) (fun _ ↦ nonempty_Icc.mpr le_self_add)
    isCompact_Icc (fun _ ↦ isClosed_Icc)
  have htI (j : ℕ) : t ∈ I j := mem_iInter.mp ht j
  have ht₁ : t ≤ 1 := (htI 0).2.trans (hx 0)
  have hh₁ : ∀ n : ℕ, step n ≤ 1 := fun q ↦ by
    simpa [step] using step_antitone (Nat.zero_le q)
  let z : ℝ := 101 / 100
  obtain ⟨d, hd, hmod⟩ := H z (by norm_num [z])
  have hz : 0 ≤ z := by norm_num [z]
  have hw : ∀ᶠ j in atTop, window (n j) ≤ d ∧ window (n j) ≤ step 8 := by
    have H' := window_tendsto.comp hn.tendsto_atTop
    filter_upwards [H'.eventually (gt_mem_nhds hd), H'.eventually (gt_mem_nhds (step_pos 8))]
      with j h₁ h₂ using ⟨h₁.le, h₂.le⟩
  have hshift := (shiftLoss_tendsto z).comp hn.tendsto_atTop
  have htstep : Tendsto (fun j ↦ step (n j)) atTop (𝓝[>] (0 : ℝ≥0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨step_tendsto.comp hn.tendsto_atTop,
      Eventually.of_forall fun j ↦ step_pos (n j)⟩
  have eventually_small {δ : ℝ≥0} (hδ : 0 < δ) :
      ∀ᶠ h in 𝓝[>] (0 : ℝ≥0), 0 < h ∧ h < δ :=
    mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨δ, hδ, Subset.rfl⟩
  refine ⟨t, ht₁, ⟨?_, ?_⟩, ?_⟩
  · intro ε hε
    obtain ⟨d', hd', hmod'⟩ := H (1 + ε) (by linarith)
    filter_upwards [eventually_small (lt_min hd' (by norm_num : (0 : ℝ≥0) < 1))]
      with h hh
    have hh' := hh.2.trans_le (min_le_right _ _)
    have H' := hmod' t h (by simpa only [one_add_one_eq_two] using add_le_add ht₁ hh'.le)
      (hh.2.le.trans (min_le_left _ _))
    exact (div_le_iff₀ (gauge_pos hh.1 hh')).mpr ((le_abs_self _).trans H')
  · intro ε hε
    have hlim := ha.sub hshift
    have hgood : ∀ᶠ j in atTop, 1 - ε < a j - shiftLoss z (n j) :=
      hlim.eventually (lt_mem_nhds (by simpa using sub_lt_self (1 : ℝ) hε))
    have hpos : ∀ᶠ j in atTop, 0 < n j := hn.tendsto_atTop.eventually (eventually_gt_atTop 0)
    have hf : ∀ᶠ j in atTop, 1 - ε ≤ ratio B ω t (step (n j)) := by
      filter_upwards [hw, hgood, hpos] with j hj hgood' hj'
      let m := n j
      have hh := step_pos m
      have hm : step m < 1 := by
        have := (pow_lt_pow_iff_right_of_lt_one₀ (by norm_num : (0 : ℝ≥0) < 2⁻¹)
          (by norm_num : (2⁻¹ : ℝ≥0) < 1)).2 hj'
        simpa [step] using this
      have hs := shift_increment hz hmod (htI j).2
        (add_le_add_left (htI j).1 (window m))
        (by simpa only [one_add_one_eq_two] using add_le_add (hx j) (hh₁ m)) hj.1 hj.2
      have hup' := hup j
      change a j * gauge (step m) ≤ inc B (x j + window m) (x j + window m + step m) ω at hup'
      change _ ≤ inc B t (t + step m) ω / gauge (step m)
      rw [le_div_iff₀ (gauge_pos hh hm)]
      rw [window_gauge, ← mul_assoc] at hs
      have H' : -(shiftLoss z m * gauge (step m)) ≤
          inc B t (t + step m) ω - inc B (x j + window m) (x j + window m + step m) ω :=
        (abs_le.mp hs).1
      have H'' := mul_le_mul_of_nonneg_right hgood'.le
        (show 0 ≤ gauge (step m) from Real.sqrt_nonneg _)
      rw [sub_mul] at H''
      linarith only [H', H'', hup']
    by_contra! h
    have H' := (htstep.eventually h).and hf
    exact H'.exists.elim (fun _ hcontra ↦ (not_le_of_gt hcontra.1) hcontra.2)
  · intro hFast
    have hsmall : ∀ᶠ j in atTop, shiftLoss z (n j) ≤ 1 / 16 := by
      filter_upwards [hshift.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))]
        with j hj using hj.le
    obtain ⟨J, hJ⟩ := eventually_atTop.mp (hw.and hsmall)
    let K := max (n J) 8
    have HD (k : ℕ) (hk : K ≤ k) :
        -(1 / 8 : ℝ) * gauge (step k) ≤ inc B t (t + step k) ω := by
      obtain ⟨j, hj, hjk, hkj⟩ := step_index_band hn J k (by dsimp [K] at hk; omega)
      have hm := hJ (j + 1) (by omega)
      have hs := shift_increment hz hmod (htI (j + 1)).1 (htI (j + 1)).2
        (by simpa only [one_add_one_eq_two] using add_le_add ht₁ (hh₁ k)) hm.1.1 hm.1.2
      have hd' := hdown j k hjk hkj
      have HG := gauge_mono (step_antitone hkj) (step_antitone (show 8 ≤ k by
        dsimp [K] at hk; omega))
      have HL : 2 * z * gauge (window (n (j + 1))) ≤ (1 / 16) * gauge (step (n (j + 1))) := by
        rw [window_gauge, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hm.2 (Real.sqrt_nonneg _)
      unfold downwardBound at hd'
      have hs' := (abs_le.mp hs).2.trans HL
      linarith only [HG, hd', hs']
    have hfinal : ∀ᶠ h in 𝓝[>] (0 : ℝ≥0), -(9 / 10 : ℝ) ≤ ratio B ω t h := by
      filter_upwards [eventually_small (lt_min (step_pos K) (lt_min hd (step_pos 8)))]
        with h hh
      have hk₀ := hh.2.le.trans (min_le_left _ _)
      have hh₀ := hh.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
      have hd₀ := hh.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
      have h₁ : h < 1 := hh₀.trans_lt (by norm_num [step])
      obtain ⟨k, hk, hk'⟩ := step_band hh.1 h₁.le
      have hkK : K ≤ k := by
        by_contra! hK
        exact (not_lt_of_ge (hk₀.trans (step_antitone (by omega)))) hk
      obtain ⟨u, hu⟩ := exists_add_of_le hk.le
      have hu₁ : u ≤ h / 2 := by
        rw [step_succ] at hu
        linarith [hk']
      have hu₂ : u ≤ h := hu ▸ le_add_of_nonneg_left zero_le
      have H' := hmod (t + step (k + 1)) u (by
        rw [add_assoc, ← hu]
        simpa only [one_add_one_eq_two] using add_le_add ht₁ h₁.le) (hu₂.trans hd₀)
      have HG₀ := gauge_mono hk.le hh₀
      have HG₁ := (gauge_mono hu₁ ((div_le_self zero_le (by norm_num : (1 : ℝ≥0) ≤ 2)).trans hh₀)).trans
        (gauge_half hh.1 hh₀)
      have HDown := HD (k + 1) (by omega)
      have Hsplit : inc B t (t + h) ω = inc B t (t + step (k + 1)) ω +
          inc B (t + step (k + 1)) (t + step (k + 1) + u) ω := by
        simp only [inc, add_assoc, ← hu]
        ring
      rw [show ratio B ω t h = inc B t (t + h) ω / gauge h from rfl,
        le_div_iff₀ (gauge_pos hh.1 h₁), Hsplit]
      have := (abs_le.mp H').1
      have : 0 ≤ gauge h := Real.sqrt_nonneg _
      dsimp [z] at *
      linarith
    have hBoth := (hFast.2 (1 / 20) (by norm_num)).and_eventually hfinal
    exact hBoth.exists.elim (fun _ ht' ↦ by linarith [ht'.1, ht'.2])

end OMA.FastTimes196711

theorem OMA.rootSolution_mo_196711 : type_of% @OMA.S_mo_196711.main := by
  intro Ω _ P _ B hB
  open OMA.FastTimes196711 in
    filter_upwards [ae_all_moduli hB, ae_chain hB.toIsPreBrownianReal] with ω H h
    obtain ⟨n, a, x, hn, ha, hx, hu, he, hd⟩ := h
    exact fast_of_chain H hn ha hx hu he hd

open MeasureTheory ProbabilityTheory Filter Set OMA.S_mo_196711 in
open scoped NNReal ENNReal Topology in
theorem OMA.solution : OMA.R_mo_196711_R1.H1 :=
  by
  intro Ω _ P _ B hB
  filter_upwards [OMA.FastTimes196711.ae_all_moduli hB] with ω hω t ht ε hε
  obtain ⟨d, hd, H⟩ := hω (1 + ε) (by linarith)
  have hlt : (0 : ℝ≥0) < min d (1 / 2) := lt_min hd (by norm_num)
  filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hlt), self_mem_nhdsWithin] with h hh hh0
  have hh0 : 0 < h := hh0
  have hhd : h ≤ d := (lt_of_lt_of_le hh (min_le_left _ _)).le
  have hh2 : h < 1 / 2 := lt_of_lt_of_le hh (min_le_right _ _)
  have hh1 : h < 1 := lt_trans hh2 (by norm_num)
  have hsum : t + h ≤ 2 := by
    have e1 : (t : ℝ) ≤ 1 := by exact_mod_cast ht
    have e2 : (h : ℝ) < 1 / 2 := by exact_mod_cast hh2
    have e3 : ((t + h : ℝ≥0) : ℝ) ≤ 2 := by push_cast; linarith
    exact_mod_cast e3
  have hb := H t h hsum hhd
  have hg := OMA.FastTimes196711.gauge_pos hh0 hh1
  have hb2 : B (t + h) ω - B t ω ≤ (1 + ε) * OMA.FastTimes196711.gauge h :=
    (le_abs_self _).trans hb
  show (B (t + h) ω - B t ω) / OMA.FastTimes196711.gauge h ≤ 1 + ε
  rw [div_le_iff₀ hg]
  exact hb2
