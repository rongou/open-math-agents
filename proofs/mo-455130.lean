import OMAStatements.S_mo_455130

open OMA.S_mo_455130

namespace OMA.P_mo_455130

open scoped lp unitInterval
open Topology Filter Set ContinuousMap

private lemma width_pos (n : ℕ) : 0 < width n := by
  unfold width
  positivity

private lemma width_sq_eq (n : ℕ) : (width n) ^ 2 = 1 / ((n + 1 : ℕ) : ℝ) ^ 4 := by
  unfold width
  push_cast
  rw [div_pow, one_pow, ← pow_mul]

private lemma summable_width_sq : Summable (fun n : ℕ => (width n) ^ 2) := by
  have h1 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 4) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have h2 : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ 4) :=
    h1.comp_injective Nat.succ_injective
  simpa only [width_sq_eq] using h2

private lemma memℓp_of_bounds {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n ∧ f n ≤ width n) :
    Memℓp f 2 := by
  apply memℓp_gen
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  rw [h2]
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) summable_width_sq
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  exact pow_le_pow_left₀ (hf n).1 (hf n).2 2

private noncomputable def mkQ (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n ∧ f n ≤ width n) : ℓ²(ℕ, ℝ) :=
  ⟨f, memℓp_of_bounds hf⟩

private lemma norm_sq_eq_tsum (u : ℓ²(ℕ, ℝ)) : ‖u‖ ^ 2 = ∑' n : ℕ, (u n) ^ 2 := by
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  have h := lp.norm_rpow_eq_tsum hp u
  rw [h2] at h
  simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs] using h

private lemma summable_sq (u : ℓ²(ℕ, ℝ)) : Summable (fun n : ℕ => (u n) ^ 2) := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  have h := (lp.memℓp u).summable hp
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  rw [h2] at h
  simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs] using h

private lemma exists_tail_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∑' k : ℕ, (width (k + N)) ^ 2 < ε := by
  have ht := summable_width_sq.hasSum.tendsto_sum_nat
  rw [Metric.tendsto_atTop] at ht
  obtain ⟨N, hN⟩ := ht ε hε
  refine ⟨N, ?_⟩
  have hsplit := summable_width_sq.sum_add_tsum_nat_add N
  have hdist := hN N le_rfl
  rw [Real.dist_eq, abs_lt] at hdist
  linarith

private lemma dist_sq_le_finset_add_tail {x y : ℓ²(ℕ, ℝ)}
    (hx : ∀ n, 0 ≤ x n ∧ x n ≤ width n) (hy : ∀ n, 0 ≤ y n ∧ y n ≤ width n) (N : ℕ) :
    (dist x y) ^ 2 ≤ (∑ n ∈ Finset.range N, (x n - y n) ^ 2) + ∑' k : ℕ, (width (k + N)) ^ 2 := by
  rw [dist_eq_norm, norm_sq_eq_tsum]
  have hs : Summable (fun n : ℕ => ((x - y) n) ^ 2) := summable_sq (x - y)
  rw [← hs.sum_add_tsum_nat_add N]
  have hfin : ∑ n ∈ Finset.range N, ((x - y) n) ^ 2 = ∑ n ∈ Finset.range N, (x n - y n) ^ 2 := by
    rfl
  rw [hfin]
  have htail : ∑' k : ℕ, ((x - y) (k + N)) ^ 2 ≤ ∑' k : ℕ, (width (k + N)) ^ 2 := by
    refine Summable.tsum_le_tsum (fun k => ?_) (hs.comp_injective (add_left_injective N))
      (summable_width_sq.comp_injective (add_left_injective N))
    have hdiff : |x (k + N) - y (k + N)| ≤ width (k + N) := by
      rw [abs_le]
      constructor <;> linarith [(hx (k + N)).1, (hx (k + N)).2, (hy (k + N)).1, (hy (k + N)).2]
    have hsq : (x (k + N) - y (k + N)) ^ 2 ≤ (width (k + N)) ^ 2 := by
      rw [← sq_abs (x (k + N) - y (k + N))]
      exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
    exact hsq
  linarith

private lemma continuous_mkQ {X : Type*} [TopologicalSpace X]
    (f : X → ℕ → ℝ) (hf : ∀ x n, 0 ≤ f x n ∧ f x n ≤ width n)
    (hcont : ∀ n, Continuous (fun x => f x n)) :
    Continuous (fun x => mkQ (f x) (hf x)) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [Metric.continuousAt_iff']
  intro ε hε
  obtain ⟨N, hN⟩ := exists_tail_lt (by positivity : 0 < ε ^ 2 / 2)
  have hfin_cont : Continuous (fun x => ∑ n ∈ Finset.range N, (f x n - f x₀ n) ^ 2) := by
    refine continuous_finsetSum _ fun n _ => ?_
    exact ((hcont n).sub continuous_const).pow 2
  have h0 : (∑ n ∈ Finset.range N, (f x₀ n - f x₀ n) ^ 2) < ε ^ 2 / 2 := by
    simp [hε]
  have hmem : {x | (∑ n ∈ Finset.range N, (f x n - f x₀ n) ^ 2) < ε ^ 2 / 2} ∈ 𝓝 x₀ :=
    (isOpen_lt hfin_cont continuous_const).mem_nhds h0
  filter_upwards [hmem] with x hx
  have hdsq := dist_sq_le_finset_add_tail (x := mkQ (f x) (hf x)) (y := mkQ (f x₀) (hf x₀))
    (hf x) (hf x₀) N
  have hlt : (dist (mkQ (f x) (hf x)) (mkQ (f x₀) (hf x₀))) ^ 2 < ε ^ 2 := by
    have : (∑ n ∈ Finset.range N, ((mkQ (f x) (hf x)) n - (mkQ (f x₀) (hf x₀)) n) ^ 2) =
        ∑ n ∈ Finset.range N, (f x n - f x₀ n) ^ 2 := rfl
    linarith
  nlinarith [dist_nonneg (x := mkQ (f x) (hf x)) (y := mkQ (f x₀) (hf x₀))]

private noncomputable def coeffA (k : ℕ) (t : ℝ) : ℝ :=
  min 1 (max 0 (3 - (2 : ℝ) ^ (k + 2) * t))

private noncomputable def coeffB (k : ℕ) (t : ℝ) : ℝ :=
  min 1 (max 0 ((2 : ℝ) ^ (k + 1) * t - 3))

private lemma coeffA_nonneg (k : ℕ) (t : ℝ) : 0 ≤ coeffA k t := by
  unfold coeffA
  exact le_min zero_le_one (le_max_left _ _)

private lemma coeffA_le_one (k : ℕ) (t : ℝ) : coeffA k t ≤ 1 :=
  min_le_left _ _

private lemma coeffB_nonneg (k : ℕ) (t : ℝ) : 0 ≤ coeffB k t := by
  unfold coeffB
  exact le_min zero_le_one (le_max_left _ _)

private lemma coeffB_le_one (k : ℕ) (t : ℝ) : coeffB k t ≤ 1 :=
  min_le_left _ _

private lemma coeffA_add_coeffB_le_one (k : ℕ) (t : ℝ) : coeffA k t + coeffB k t ≤ 1 := by
  by_cases h : (2 : ℝ) ^ (k + 1) * t ≤ 3
  · have hb : coeffB k t = 0 := by
      unfold coeffB
      have : max 0 ((2 : ℝ) ^ (k + 1) * t - 3) = 0 := max_eq_left (by linarith)
      rw [this, min_eq_right zero_le_one]
    rw [hb, add_zero]
    exact coeffA_le_one k t
  · push Not at h
    have ha : coeffA k t = 0 := by
      unfold coeffA
      have hpow : (2 : ℝ) ^ (k + 2) * t = 2 * ((2 : ℝ) ^ (k + 1) * t) := by ring
      have : max 0 (3 - (2 : ℝ) ^ (k + 2) * t) = 0 := max_eq_left (by linarith)
      rw [this, min_eq_right zero_le_one]
    rw [ha, zero_add]
    exact coeffB_le_one k t

private lemma coeffA_zero (k : ℕ) : coeffA k 0 = 1 := by
  unfold coeffA
  norm_num

private lemma coeffB_zero (k : ℕ) : coeffB k 0 = 0 := by
  unfold coeffB
  norm_num

private lemma coeffA_zero_one : coeffA 0 1 = 0 := by
  unfold coeffA
  norm_num

private noncomputable def shiftCoord (N : ℕ) (t : ℝ) (x : ℓ²(ℕ, ℝ)) (n : ℕ) : ℝ :=
  if n < N then x n
  else if n = N then coeffA 0 t * x N
  else coeffA (n - N) t * x n + coeffB (n - N) t * (x (n - 1) * (width n / width (n - 1)))

private lemma shiftCoord_bounds (N : ℕ) (t : ℝ) {x : ℓ²(ℕ, ℝ)}
    (hx : ∀ n, 0 ≤ x n ∧ x n ≤ width n) (n : ℕ) :
    0 ≤ shiftCoord N t x n ∧ shiftCoord N t x n ≤ width n := by
  unfold shiftCoord
  split_ifs with hlt heq
  · exact hx n
  · rw [heq]
    constructor
    · exact mul_nonneg (coeffA_nonneg 0 t) (hx N).1
    · calc coeffA 0 t * x N ≤ 1 * width N :=
            mul_le_mul (coeffA_le_one 0 t) (hx N).2 (hx N).1 zero_le_one
        _ = width N := one_mul _
  · have hwn : 0 < width n := width_pos n
    have hwp : 0 < width (n - 1) := width_pos (n - 1)
    have hscaled_nonneg : 0 ≤ x (n - 1) * (width n / width (n - 1)) := by
      exact mul_nonneg (hx (n - 1)).1 (div_nonneg hwn.le hwp.le)
    have hscaled_le : x (n - 1) * (width n / width (n - 1)) ≤ width n := by
      calc x (n - 1) * (width n / width (n - 1))
          ≤ width (n - 1) * (width n / width (n - 1)) :=
            mul_le_mul_of_nonneg_right (hx (n - 1)).2 (div_nonneg hwn.le hwp.le)
        _ = width n := mul_div_cancel₀ _ hwp.ne'
    constructor
    · exact add_nonneg (mul_nonneg (coeffA_nonneg _ t) (hx n).1)
        (mul_nonneg (coeffB_nonneg _ t) hscaled_nonneg)
    · calc coeffA (n - N) t * x n + coeffB (n - N) t * (x (n - 1) * (width n / width (n - 1)))
          ≤ coeffA (n - N) t * width n + coeffB (n - N) t * width n := by
            gcongr
            · exact coeffA_nonneg _ t
            · exact (hx n).2
            · exact coeffB_nonneg _ t
        _ = (coeffA (n - N) t + coeffB (n - N) t) * width n := by ring
        _ ≤ 1 * width n := mul_le_mul_of_nonneg_right (coeffA_add_coeffB_le_one _ t) hwn.le
        _ = width n := one_mul _

private lemma shiftCoord_at_zero (N : ℕ) (x : ℓ²(ℕ, ℝ)) (n : ℕ) :
    shiftCoord N 0 x n = x n := by
  unfold shiftCoord
  split_ifs with hlt heq
  · rfl
  · subst heq; simp [coeffA_zero]
  · simp [coeffA_zero, coeffB_zero]

private lemma shiftCoord_at_one_N (N : ℕ) (x : ℓ²(ℕ, ℝ)) :
    shiftCoord N 1 x N = 0 := by
  unfold shiftCoord
  simp [coeffA_zero_one]

private lemma shiftCoord_exists_zero (N : ℕ) {t : ℝ} (ht : 0 < t) (x : ℓ²(ℕ, ℝ)) :
    ∃ m : ℕ, shiftCoord N t x m = 0 := by
  by_cases h34 : (3 : ℝ) / 4 ≤ t
  · refine ⟨N, ?_⟩
    unfold shiftCoord
    rw [if_neg (lt_irrefl N), if_pos rfl]
    have ha : coeffA 0 t = 0 := by
      unfold coeffA
      have : max 0 (3 - (2 : ℝ) ^ (0 + 2) * t) = 0 := max_eq_left (by norm_num; linarith)
      rw [this, min_eq_right zero_le_one]
    rw [ha, zero_mul]
  · push Not at h34
    have hex : ∃ k : ℕ, 3 / (2 : ℝ) ^ (k + 2) ≤ t := by
      have htend : Tendsto (fun k : ℕ => 3 / (2 : ℝ) ^ (k + 2)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k : ℕ => ((1 / 2 : ℝ) ^ k)) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        have h2 : Tendsto (fun k : ℕ => (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) atTop (𝓝 ((3 / 4 : ℝ) * 0)) :=
          h1.const_mul _
        simp only [mul_zero] at h2
        refine h2.congr fun k => ?_
        rw [pow_add, one_div, inv_pow]
        ring
      have hev := (htend.eventually (gt_mem_nhds ht)).exists
      obtain ⟨k, hk⟩ := hev
      exact ⟨k, hk.le⟩
    classical
    let k := Nat.find hex
    have hk_le : 3 / (2 : ℝ) ^ (k + 2) ≤ t := Nat.find_spec hex
    have hk_pos : 0 < k := by
      by_contra hk0
      have hk0' : k = 0 := Nat.eq_zero_of_not_pos hk0
      rw [hk0'] at hk_le
      norm_num at hk_le
      linarith
    have hk_prev : t < 3 / (2 : ℝ) ^ (k + 1) := by
      have hnot := Nat.find_min hex (Nat.sub_lt hk_pos Nat.one_pos)
      push Not at hnot
      have hsub : k - 1 + 2 = k + 1 := by omega
      rwa [hsub] at hnot
    refine ⟨N + k, ?_⟩
    unfold shiftCoord
    have hnotlt : ¬ (N + k < N) := by omega
    have hnoteq : ¬ (N + k = N) := by omega
    rw [if_neg hnotlt, if_neg hnoteq]
    have hsub : N + k - N = k := by omega
    rw [hsub]
    have ha : coeffA k t = 0 := by
      unfold coeffA
      have hpow : (0 : ℝ) < (2 : ℝ) ^ (k + 2) := by positivity
      have hmul : 3 ≤ (2 : ℝ) ^ (k + 2) * t := by
        have := (div_le_iff₀ hpow).mp hk_le
        linarith
      have : max 0 (3 - (2 : ℝ) ^ (k + 2) * t) = 0 := max_eq_left (by linarith)
      rw [this, min_eq_right zero_le_one]
    have hb : coeffB k t = 0 := by
      unfold coeffB
      have hpow : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
      have hmul : (2 : ℝ) ^ (k + 1) * t ≤ 3 := by
        have := (lt_div_iff₀ hpow).mp hk_prev
        linarith
      have : max 0 ((2 : ℝ) ^ (k + 1) * t - 3) = 0 := max_eq_left (by linarith)
      rw [this, min_eq_right zero_le_one]
    rw [ha, hb]
    ring

private lemma continuous_shiftCoord (N : ℕ) (n : ℕ) :
    Continuous (fun p : ℝ × ℓ²(ℕ, ℝ) => shiftCoord N p.1 p.2 n) := by
  unfold shiftCoord
  split_ifs with hlt heq
  · exact (lp.lipschitzWith_one_eval 2 n).continuous.comp continuous_snd
  · unfold coeffA
    have h1 : Continuous (fun p : ℝ × ℓ²(ℕ, ℝ) =>
        min (1 : ℝ) (max 0 (3 - (2 : ℝ) ^ (0 + 2) * p.1))) := by fun_prop
    exact h1.mul ((lp.lipschitzWith_one_eval 2 N).continuous.comp continuous_snd)
  · unfold coeffA coeffB
    have h1 : Continuous (fun p : ℝ × ℓ²(ℕ, ℝ) =>
        min (1 : ℝ) (max 0 (3 - (2 : ℝ) ^ (n - N + 2) * p.1))) := by fun_prop
    have h2 : Continuous (fun p : ℝ × ℓ²(ℕ, ℝ) =>
        min (1 : ℝ) (max 0 ((2 : ℝ) ^ (n - N + 1) * p.1 - 3))) := by fun_prop
    have he1 : Continuous (fun p : ℝ × ℓ²(ℕ, ℝ) => p.2 n) :=
      (lp.lipschitzWith_one_eval 2 n).continuous.comp continuous_snd
    have he2 : Continuous (fun p : ℝ × ℓ²(ℕ, ℝ) => p.2 (n - 1)) :=
      (lp.lipschitzWith_one_eval 2 (n - 1)).continuous.comp continuous_snd
    exact (h1.mul he1).add (h2.mul (he2.mul continuous_const))

private noncomputable def contractCoord (N : ℕ) (target : ℓ²(ℕ, ℝ)) (t : ℝ)
    (x : ℓ²(ℕ, ℝ)) (n : ℕ) : ℝ :=
  if t ≤ 1 / 2 then shiftCoord N (2 * t) x n
  else (2 - 2 * t) * shiftCoord N 1 x n + (2 * t - 1) * target n

private lemma contractCoord_bounds (N : ℕ) {target x : ℓ²(ℕ, ℝ)}
    (htarget : ∀ n, 0 ≤ target n ∧ target n ≤ width n)
    (hx : ∀ n, 0 ≤ x n ∧ x n ≤ width n)
    {t : ℝ} (_ht0 : 0 ≤ t) (ht1 : t ≤ 1) (n : ℕ) :
    0 ≤ contractCoord N target t x n ∧ contractCoord N target t x n ≤ width n := by
  unfold contractCoord
  split_ifs with hhalf
  · exact shiftCoord_bounds N (2 * t) hx n
  · push Not at hhalf
    have hs := shiftCoord_bounds N 1 hx n
    have h1 : 0 ≤ 2 - 2 * t := by linarith
    have h2 : 0 ≤ 2 * t - 1 := by linarith
    constructor
    · exact add_nonneg (mul_nonneg h1 hs.1) (mul_nonneg h2 (htarget n).1)
    · calc (2 - 2 * t) * shiftCoord N 1 x n + (2 * t - 1) * target n
          ≤ (2 - 2 * t) * width n + (2 * t - 1) * width n := by
            gcongr
            · exact hs.2
            · exact (htarget n).2
        _ = width n := by ring

private lemma contractCoord_mem_pseudoBoundary (N : ℕ) {target x : ℓ²(ℕ, ℝ)}
    (htarget : ∀ n, 0 ≤ target n ∧ target n ≤ width n)
    (htargetN : target N = 0)
    (hx : x ∈ pseudoBoundary)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    mkQ (contractCoord N target t x) (contractCoord_bounds N htarget hx.1 ht0 ht1) ∈
      pseudoBoundary := by
  refine ⟨contractCoord_bounds N htarget hx.1 ht0 ht1, ?_⟩
  by_cases ht_eq : t = 0
  · subst ht_eq
    obtain ⟨m, hm⟩ := hx.2
    refine ⟨m, ?_⟩
    show contractCoord N target 0 x m = 0 ∨ contractCoord N target 0 x m = width m
    unfold contractCoord
    rw [if_pos (by norm_num)]
    simpa [shiftCoord_at_zero] using hm
  · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_eq)
    by_cases hhalf : t ≤ 1 / 2
    · obtain ⟨m, hm⟩ := shiftCoord_exists_zero N (by linarith : 0 < 2 * t) x
      refine ⟨m, Or.inl ?_⟩
      show contractCoord N target t x m = 0
      unfold contractCoord
      rw [if_pos hhalf]
      exact hm
    · refine ⟨N, Or.inl ?_⟩
      show contractCoord N target t x N = 0
      unfold contractCoord
      rw [if_neg hhalf, shiftCoord_at_one_N, htargetN]
      ring

private lemma continuous_contractCoord (N : ℕ) (target : ℓ²(ℕ, ℝ)) (n : ℕ) :
    Continuous (fun p : I × ℓ²(ℕ, ℝ) => contractCoord N target p.1 p.2 n) := by
  have h1 : Continuous (fun p : I × ℓ²(ℕ, ℝ) => shiftCoord N (2 * (p.1 : ℝ)) p.2 n) :=
    (continuous_shiftCoord N n).comp
      ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)
  have h2 : Continuous (fun p : I × ℓ²(ℕ, ℝ) =>
      (2 - 2 * (p.1 : ℝ)) * shiftCoord N 1 p.2 n + (2 * (p.1 : ℝ) - 1) * target n) := by
    have ha : Continuous (fun p : I × ℓ²(ℕ, ℝ) => 2 - 2 * (p.1 : ℝ)) :=
      continuous_const.sub (continuous_const.mul (continuous_subtype_val.comp continuous_fst))
    have hb : Continuous (fun p : I × ℓ²(ℕ, ℝ) => 2 * (p.1 : ℝ) - 1) :=
      (continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const
    have hs : Continuous (fun p : I × ℓ²(ℕ, ℝ) => shiftCoord N 1 p.2 n) :=
      (continuous_shiftCoord N n).comp (continuous_const.prodMk continuous_snd)
    exact (ha.mul hs).add (hb.mul continuous_const)
  refine Continuous.if_le h1 h2 (continuous_subtype_val.comp continuous_fst) continuous_const ?_
  intro p hp
  have h2t : 2 * (p.1 : ℝ) = 1 := by linarith
  rw [h2t]
  ring

private lemma contractible_pseudoBoundary : ContractibleSpace pseudoBoundary := by
  rw [contractible_iff_id_nullhomotopic]
  have h0_bounds : ∀ n, 0 ≤ (0 : ℓ²(ℕ, ℝ)) n ∧ (0 : ℓ²(ℕ, ℝ)) n ≤ width n := fun n =>
    ⟨le_rfl, (width_pos n).le⟩
  have h0_mem : (0 : ℓ²(ℕ, ℝ)) ∈ pseudoBoundary := ⟨h0_bounds, ⟨0, Or.inl rfl⟩⟩
  refine ⟨⟨0, h0_mem⟩, ⟨{
    toFun := fun p =>
      ⟨mkQ (contractCoord 0 0 p.1 p.2.1)
          (contractCoord_bounds 0 h0_bounds p.2.2.1 p.1.2.1 p.1.2.2),
        contractCoord_mem_pseudoBoundary 0 h0_bounds rfl p.2.2 p.1.2.1 p.1.2.2⟩
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      refine continuous_mkQ
        (fun p : I × pseudoBoundary => contractCoord 0 0 p.1 p.2.1)
        (fun p => contractCoord_bounds 0 h0_bounds p.2.2.1 p.1.2.1 p.1.2.2)
        (fun n => ?_)
      exact (continuous_contractCoord 0 0 n).comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    map_zero_left := fun x => by
      apply Subtype.ext
      ext n
      show contractCoord 0 0 0 x.1 n = x.1 n
      unfold contractCoord
      rw [if_pos (by norm_num)]
      simpa using shiftCoord_at_zero 0 x.1 n
    map_one_left := fun x => by
      apply Subtype.ext
      ext n
      show contractCoord 0 0 1 x.1 n = (0 : ℓ²(ℕ, ℝ)) n
      unfold contractCoord
      rw [if_neg (by norm_num)]
      ring
  }⟩⟩

private lemma locallyContractible_pseudoBoundary : LocallyContractibleSpace pseudoBoundary := by
  intro x U hU
  rw [Metric.mem_nhds_iff] at hU
  obtain ⟨r, hr, hball⟩ := hU
  obtain ⟨N, hN⟩ := exists_tail_lt (by positivity : 0 < r ^ 2 / 2)
  let δ : ℝ := r / (2 * ((N : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  let V : Set pseudoBoundary := {y | ∀ n < N, |y.1 n - x.1 n| < δ}
  have hV_open : IsOpen V := by
    have hV_eq : V = ⋂ n ∈ Finset.range N, {y : pseudoBoundary | |y.1 n - x.1 n| < δ} := by
      ext y
      simp [V]
    rw [hV_eq]
    refine isOpen_biInter_finset fun n _ => ?_
    have hc : Continuous (fun y : pseudoBoundary => |y.1 n - x.1 n|) :=
      (((lp.lipschitzWith_one_eval 2 n).continuous.comp continuous_subtype_val).sub
        continuous_const).abs
    exact isOpen_lt hc continuous_const
  have hxV : x ∈ V := by
    intro n _
    simpa using hδ
  have hVU : V ⊆ U := by
    intro y hy
    apply hball
    rw [Metric.mem_ball]
    show dist y.1 x.1 < r
    have hdsq := dist_sq_le_finset_add_tail y.2.1 x.2.1 N
    have hfin : ∑ n ∈ Finset.range N, (y.1 n - x.1 n) ^ 2 ≤ (N : ℝ) * δ ^ 2 := by
      calc ∑ n ∈ Finset.range N, (y.1 n - x.1 n) ^ 2
          ≤ ∑ _n ∈ Finset.range N, δ ^ 2 := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hn' : n < N := Finset.mem_range.mp hn
            rw [← sq_abs (y.1 n - x.1 n)]
            exact pow_le_pow_left₀ (abs_nonneg _) (hy n hn').le 2
        _ = (N : ℝ) * δ ^ 2 := by simp
    have hNδ : (N : ℝ) * δ ^ 2 < r ^ 2 / 2 := by
      dsimp only [δ]
      have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have h1 : (N : ℝ) < 2 * ((N : ℝ) + 1) ^ 2 := by nlinarith
      rw [div_pow, mul_pow]
      have hden : (0 : ℝ) < 2 ^ 2 * ((N : ℝ) + 1) ^ 2 := by positivity
      rw [← mul_div_assoc, div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
      nlinarith [sq_pos_of_pos hr]
    have hlt : (dist y.1 x.1) ^ 2 < r ^ 2 := by linarith
    nlinarith [dist_nonneg (x := y.1) (y := x.1)]
  refine ⟨V, hVU, hV_open.mem_nhds hxV, ?_⟩
  let targetFun : ℕ → ℝ := fun n => if n = N then 0 else x.1 n
  have htarget_bounds : ∀ n, 0 ≤ targetFun n ∧ targetFun n ≤ width n := by
    intro n
    dsimp only [targetFun]
    split_ifs
    · exact ⟨le_rfl, (width_pos n).le⟩
    · exact x.2.1 n
  let target : ℓ²(ℕ, ℝ) := mkQ targetFun htarget_bounds
  have htargetN : target N = 0 := by
    show targetFun N = 0
    simp [targetFun]
  have htarget_mem : target ∈ pseudoBoundary := ⟨htarget_bounds, ⟨N, Or.inl htargetN⟩⟩
  have htarget_V : (⟨target, htarget_mem⟩ : pseudoBoundary) ∈ V := by
    intro n hn
    have hne : n ≠ N := hn.ne
    show |targetFun n - x.1 n| < δ
    simp [targetFun, hne, hδ]
  have hV_contract : ContractibleSpace V := by
    rw [contractible_iff_id_nullhomotopic]
    refine ⟨⟨⟨target, htarget_mem⟩, htarget_V⟩, ⟨{
      toFun := fun p =>
        let z : ℓ²(ℕ, ℝ) := mkQ (contractCoord N target p.1 p.2.1.1)
          (contractCoord_bounds N htarget_bounds p.2.1.2.1 p.1.2.1 p.1.2.2)
        have hz_pb : z ∈ pseudoBoundary :=
          contractCoord_mem_pseudoBoundary N htarget_bounds htargetN p.2.1.2 p.1.2.1 p.1.2.2
        have hz_V : (⟨z, hz_pb⟩ : pseudoBoundary) ∈ V := by
          intro n hn
          show |contractCoord N target p.1 p.2.1.1 n - x.1 n| < δ
          unfold contractCoord
          split_ifs with hhalf
          · unfold shiftCoord
            rw [if_pos hn]
            exact p.2.2 n hn
          · push Not at hhalf
            unfold shiftCoord
            rw [if_pos hn]
            have htn : target n = x.1 n := by
              show targetFun n = x.1 n
              simp [targetFun, hn.ne]
            rw [htn]
            have hrew : (2 - 2 * (p.1 : ℝ)) * p.2.1.1 n + (2 * (p.1 : ℝ) - 1) * x.1 n - x.1 n =
                (2 - 2 * (p.1 : ℝ)) * (p.2.1.1 n - x.1 n) := by ring
            rw [hrew, abs_mul, abs_of_nonneg (by linarith [p.1.2.2])]
            calc (2 - 2 * (p.1 : ℝ)) * |p.2.1.1 n - x.1 n|
                ≤ 1 * |p.2.1.1 n - x.1 n| :=
                  mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
              _ = |p.2.1.1 n - x.1 n| := one_mul _
              _ < δ := p.2.2 n hn
        ⟨⟨z, hz_pb⟩, hz_V⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        refine continuous_mkQ
          (fun p : I × V => contractCoord N target p.1 p.2.1.1)
          (fun p => contractCoord_bounds N htarget_bounds p.2.1.2.1 p.1.2.1 p.1.2.2)
          (fun n => ?_)
        exact (continuous_contractCoord N target n).comp
          (continuous_fst.prodMk
            (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))
      map_zero_left := fun y => by
        apply Subtype.ext
        apply Subtype.ext
        ext n
        show contractCoord N target 0 y.1.1 n = y.1.1 n
        unfold contractCoord
        rw [if_pos (by norm_num)]
        simpa using shiftCoord_at_zero N y.1.1 n
      map_one_left := fun y => by
        apply Subtype.ext
        apply Subtype.ext
        ext n
        show contractCoord N target 1 y.1.1 n = target n
        unfold contractCoord
        rw [if_neg (by norm_num)]
        ring
    }⟩⟩
  obtain ⟨p, hp⟩ := id_nullhomotopic V
  refine ⟨ContinuousMap.inclusion hVU p, ?_⟩
  simpa using (Homotopic.refl (ContinuousMap.inclusion hVU)).comp hp

end OMA.P_mo_455130

theorem OMA.solution : type_of% @OMA.S_mo_455130.main :=
  ⟨OMA.P_mo_455130.contractible_pseudoBoundary,
   OMA.P_mo_455130.locallyContractible_pseudoBoundary⟩
