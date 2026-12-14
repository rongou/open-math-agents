import OMAStatements.S_mo_472391

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal

namespace CantorCounterexample

-- The two-branch Cantor construction with contraction ratio c.
private noncomputable def shift (c : ℝ) (b : Bool) : ℝ := if b then 1 - c else 0

private noncomputable def left (c : ℝ) : (n : ℕ) → (Fin n → Bool) → ℝ
  | 0, _ => 0
  | n + 1, w => shift c (w 0) + c * left c n (Fin.tail w)

private noncomputable def cell (c : ℝ) (n : ℕ) (w : Fin n → Bool) : Set ℝ :=
  Icc (left c n w) (left c n w + c ^ n)

private noncomputable def level (c : ℝ) (n : ℕ) : Set ℝ := ⋃ w, cell c n w

private noncomputable def cantor (c : ℝ) : Set ℝ := ⋂ n, level c n

private lemma level_zero (c : ℝ) : level c 0 = Icc 0 1 := by
  ext x
  simp [level, cell, left]

private lemma level_succ {c : ℝ} (hc : 0 < c) (n : ℕ) (x : ℝ) :
    x ∈ level c (n+1) ↔ ∃ b : Bool, (x - shift c b) / c ∈ level c n := by
  simp only [level, mem_iUnion, cell, mem_Icc, left, pow_succ]
  constructor
  · rintro ⟨w, h₁, h₂⟩
    exact ⟨w 0, Fin.tail w, (le_div_iff₀ hc).2 (by linarith),
      (div_le_iff₀ hc).2 (by linarith)⟩
  · rintro ⟨b, w, h₁, h₂⟩
    refine ⟨Fin.cons b w, ?_, ?_⟩
    · simp only [Fin.cons_zero, Fin.tail_cons]
      have := (le_div_iff₀ hc).1 h₁
      linarith
    · simp only [Fin.cons_zero, Fin.tail_cons]
      have := (div_le_iff₀ hc).1 h₂
      linarith

private lemma level_unit {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1) (n : ℕ) :
    level c n ⊆ Icc 0 1 := by
  induction n with
  | zero => rw [level_zero]
  | succ n ih =>
    intro x hx
    obtain ⟨b, hb⟩ := (level_succ hc n x).1 hx
    obtain ⟨h₁, h₂⟩ := ih hb
    have h₁' := (le_div_iff₀ hc).1 h₁
    have h₂' := (div_le_iff₀ hc).1 h₂
    cases b <;> simp [shift] at h₁' h₂' <;> constructor <;> linarith

private lemma endpoints_mem {c : ℝ} (hc : 0 < c) : 0 ∈ cantor c ∧ 1 ∈ cantor c := by
  simp only [cantor, mem_iInter, ← forall_and]
  intro n
  induction n with
  | zero => simp [level_zero]
  | succ n ih =>
    constructor
    · exact (level_succ hc n 0).2 ⟨false, by simpa [shift] using ih.1⟩
    · refine (level_succ hc n 1).2 ⟨true, ?_⟩
      convert ih.2 using 1
      simp [shift, hc.ne']

private lemma cantor_closed (c : ℝ) : IsClosed (cantor c) :=
  isClosed_iInter fun _ => isClosed_iUnion_of_finite fun _ => isClosed_Icc

private lemma cantor_null {c d : ℝ} (hc : 0 < c) (hc' : c < 1) (hd : 0 ≤ d)
    (h : 2 * c ^ d < 1) : (Measure.hausdorffMeasure d) (cantor c) = 0 := by
  have hr (a : ℝ) (ha : 0 < a) (ha' : a < 1) :
      Tendsto (fun n : ℕ => ENNReal.ofReal (a ^ n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp
      (tendsto_pow_atTop_nhds_zero_of_lt_one ha.le ha')
  have hdiam (n : ℕ) (w : Fin n → Bool) : ediam (cell c n w) = ENNReal.ofReal (c ^ n) := by
    rw [cell, Real.ediam_Icc]
    congr 1
    ring
  apply le_antisymm _ bot_le
  refine (Measure.hausdorffMeasure_le_liminf_sum d (cantor c) _ (hr c hc hc') (cell c)
    (.of_forall fun n w => (hdiam n w).le) (.of_forall fun n => iInter_subset _ n)).trans ?_
  suffices hs : Tendsto (fun n : ℕ => ∑ w : Fin n → Bool, ediam (cell c n w) ^ d) atTop (𝓝 0) by
    rw [hs.liminf_eq]
    exact le_rfl
  convert hr (2 * c ^ d) (by positivity) h using 1
  ext n
  simp only [hdiam, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hd, ← Real.rpow_natCast_mul (by positivity),
    mul_comm (n : ℝ) d, Real.rpow_mul (by positivity), Real.rpow_natCast, mul_pow,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_pow (by positivity)]
  norm_num

-- Start with the clipped identity and average its two rescaled copies.
private noncomputable def approx (c : ℝ) : ℕ → ℝ → ℝ
  | 0, x => max 0 (min 1 x)
  | n+1, x => (approx c n (x / c) + approx c n ((x - (1 - c)) / c)) / 2

private lemma approx_bounds {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1) (n : ℕ) (x : ℝ) :
    approx c n x ∈ Icc 0 1 ∧ (x ≤ 0 → approx c n x = 0) ∧
      (1 ≤ x → approx c n x = 1) := by
  induction n generalizing x with
  | zero =>
    refine ⟨⟨le_max_left .., max_le (by norm_num) (min_le_left ..)⟩, ?_, ?_⟩
    · intro hx
      simp [approx, min_eq_right (show x ≤ 1 by linarith), max_eq_left hx]
    · intro hx
      simp [approx, min_eq_left hx]
  | succ n ih =>
    have h₁ := ih (x / c)
    have h₂ := ih ((x - (1 - c)) / c)
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · exact div_nonneg (add_nonneg h₁.1.1 h₂.1.1) (by norm_num)
    · change (_ + _) / 2 ≤ (1 : ℝ)
      linarith [h₁.1.2, h₂.1.2]
    · intro hx
      simp [approx, h₁.2.1 (div_nonpos_of_nonpos_of_nonneg hx hc.le),
        h₂.2.1 (div_nonpos_of_nonpos_of_nonneg (by linarith) hc.le)]
    · intro hx
      norm_num [approx, h₁.2.2 ((le_div_iff₀ hc).2 (by linarith)),
        h₂.2.2 ((le_div_iff₀ hc).2 (by linarith))]

private lemma approx_mono {c : ℝ} (hc : 0 < c) (n : ℕ) : Monotone (approx c n) := by
  induction n with
  | zero => exact fun _ _ h => max_le_max_left _ (min_le_min_left _ h)
  | succ n ih =>
    intro x y h
    exact div_le_div_of_nonneg_right (add_le_add
      (ih (div_le_div_of_nonneg_right h hc.le))
      (ih (div_le_div_of_nonneg_right (sub_le_sub_right h _) hc.le))) (by norm_num)

private lemma approx_cont (c : ℝ) (n : ℕ) : Continuous (approx c n) := by
  induction n with
  | zero => exact continuous_const.max (continuous_const.min continuous_id)
  | succ n ih =>
    exact ((ih.comp (continuous_id.div_const _)).add
      (ih.comp ((continuous_id.sub continuous_const).div_const _))).div_const _

private lemma approx_close {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1/2) (n m : ℕ) (hm : n ≤ m)
    (x : ℝ) : |approx c m x - approx c n x| ≤ (1/2 : ℝ) ^ n := by
  induction n generalizing m x with
  | zero =>
    simp only [pow_zero, abs_le]
    have h₁ := (approx_bounds hc (by linarith) m x).1
    have h₂ := (approx_bounds hc (by linarith) 0 x).1
    exact ⟨by linarith [h₁.1, h₂.2], by linarith [h₂.1, h₁.2]⟩
  | succ n ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    simp only [approx, pow_succ]
    rcases le_or_gt x (1 - c) with h | h
    · have hs (k : ℕ) : approx c k ((x - (1 - c)) / c) = 0 :=
        (approx_bounds hc (by linarith) k _).2.1
          (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) hc.le)
      rw [hs, hs, add_zero, add_zero, ← sub_div, abs_div]
      norm_num
      linarith [ih m (by omega) (x / c)]
    · have hs (k : ℕ) : approx c k (x / c) = 1 :=
        (approx_bounds hc (by linarith) k _).2.2 ((le_div_iff₀ hc).2 (by linarith))
      rw [hs, hs, ← sub_div, add_sub_add_left_eq_sub, abs_div]
      norm_num
      linarith [ih m (by omega) ((x - (1 - c)) / c)]

private theorem staircase_exists {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1/2) :
    ∃ S : ℝ → ℝ, Continuous S ∧ Monotone S ∧
      (∀ x, S x ∈ Icc 0 1 ∧ (x ≤ 0 → S x = 0) ∧ (1 ≤ x → S x = 1)) ∧
      (∀ x, S x = (S (x/c) + S ((x-(1-c))/c))/2) ∧
      ∀ x, Tendsto (fun n => approx c n x) atTop (𝓝 (S x)) := by
  have hsmall : Tendsto (fun n : ℕ => (1/2 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hcau : UniformCauchySeqOn (approx c) atTop (univ : Set ℝ) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hsmall (gt_mem_nhds hε))
    refine ⟨N, fun n hn m hm x _ => ?_⟩
    rw [Real.dist_eq]
    rcases le_total n m with h | h
    · rw [abs_sub_comm]
      exact (approx_close hc hc' n m h x).trans_lt (hN n hn)
    · exact (approx_close hc hc' m n h x).trans_lt (hN m hm)
  have hpoint (x : ℝ) : ∃ y, Tendsto (fun n => approx c n x) atTop (𝓝 y) := by
    apply cauchySeq_tendsto_of_complete
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hsmall (gt_mem_nhds hε))
    refine ⟨N, fun n hn m hm => ?_⟩
    rw [Real.dist_eq]
    rcases le_total n m with h | h
    · rw [abs_sub_comm]
      exact (approx_close hc hc' n m h x).trans_lt (hN n hn)
    · exact (approx_close hc hc' m n h x).trans_lt (hN m hm)
  choose S hS using hpoint
  have hu := hcau.tendstoUniformlyOn_of_tendsto (f := S) (fun x _ => hS x)
  refine ⟨S, continuousOn_univ.1 (hu.continuousOn (.of_forall fun n => (approx_cont c n).continuousOn)),
    fun x y h => le_of_tendsto_of_tendsto (hS x) (hS y) (.of_forall fun n => approx_mono hc n h),
    ?_, ?_, hS⟩
  · intro x
    refine ⟨isClosed_Icc.mem_of_tendsto (hS x) (.of_forall fun n =>
      (approx_bounds hc (by linarith) n x).1), ?_, ?_⟩
    · intro hx
      exact tendsto_nhds_unique (hS x) (by
        simp only [(approx_bounds hc (by linarith) _ x).2.1 hx, tendsto_const_nhds])
    · intro hx
      exact tendsto_nhds_unique (hS x) (by
        simp only [(approx_bounds hc (by linarith) _ x).2.2 hx, tendsto_const_nhds])
  · intro x
    apply tendsto_nhds_unique ((hS x).comp (tendsto_add_atTop_nat 1))
    exact ((hS (x/c)).add (hS ((x-(1-c))/c))).div_const 2


private lemma staircase_locally_constant {c : ℝ} (hc : 0 < c)
    {S : ℝ → ℝ}
    (hb : ∀ x, S x ∈ Icc 0 1 ∧ (x ≤ 0 → S x = 0) ∧ (1 ≤ x → S x = 1))
    (hs : ∀ x, S x = (S (x/c) + S ((x-(1-c))/c))/2)
    {x : ℝ} (hx : x ∉ cantor c) : S =ᶠ[𝓝 x] fun _ => S x := by
  simp only [cantor, mem_iInter, not_forall] at hx
  obtain ⟨n, hn⟩ := hx
  induction n generalizing x with
  | zero =>
    rw [level_zero] at hn
    by_cases h : x < 0
    · filter_upwards [Iio_mem_nhds h] with y hy
      exact ((hb y).2.1 hy.le).trans ((hb x).2.1 h.le).symm
    · have h' : 1 < x := lt_of_not_ge fun hh => hn ⟨le_of_not_gt h, hh⟩
      filter_upwards [Ioi_mem_nhds h'] with y hy
      exact ((hb y).2.2 hy.le).trans ((hb x).2.2 h'.le).symm
  | succ n ih =>
    have hn' (b : Bool) : (x - shift c b) / c ∉ level c n :=
      fun h => hn ((level_succ hc n x).2 ⟨b, h⟩)
    have h₀ := ih (by simpa [shift] using hn' false)
    have h₁ := ih (by simpa [shift] using hn' true)
    have h₀' := (continuous_id.div_const c).continuousAt.preimage_mem_nhds h₀
    have h₁' := ((continuous_id.sub continuous_const).div_const c).continuousAt.preimage_mem_nhds h₁
    filter_upwards [h₀', h₁'] with y hy₀ hy₁
    change S (y/c) = S (x/c) at hy₀
    change S ((y-(1-c))/c) = S ((x-(1-c))/c) at hy₁
    exact (hs y).trans (by rw [hy₀, hy₁, ← hs x])

-- For c = 1/4, dividing the vertical oscillation by two preserves the square-root bound.
private lemma approx_holder (n : ℕ) {x y : ℝ} (hx : x ∈ level (1/4) n)
    (hy : y ∈ level (1/4) n) :
    |approx (1/4) n x - approx (1/4) n y| ≤ 2 * √|x-y| := by
  induction n generalizing x y with
  | zero =>
    rw [level_zero] at hx hy
    have h₁ : |x-y| ≤ 1 := abs_le.2 ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
    have h₂ : |x-y| ≤ √|x-y| := Real.le_sqrt_of_sq_le (by nlinarith [abs_nonneg (x-y)])
    simpa [approx, min_eq_right hx.2, min_eq_right hy.2, max_eq_right hx.1, max_eq_right hy.1]
      using h₂.trans (show √|x-y| ≤ 2 * √|x-y| by linarith [Real.sqrt_nonneg |x-y|])
  | succ n ih =>
    have hq : (0 : ℝ) < 1/4 := by norm_num
    obtain ⟨a, ha⟩ := (level_succ hq n x).1 hx
    obtain ⟨b, hb⟩ := (level_succ hq n y).1 hy
    have hzero (z : ℝ) (hz : z ≤ 1/4) : approx (1/4) n ((z-(1-1/4))/(1/4)) = 0 :=
      (approx_bounds hq (by norm_num) n _).2.1 (div_nonpos_of_nonpos_of_nonneg (by linarith) hq.le)
    have hone (z : ℝ) (hz : 3/4 ≤ z) : approx (1/4) n (z/(1/4)) = 1 :=
      (approx_bounds hq (by norm_num) n _).2.2 ((le_div_iff₀ hq).2 (by linarith))
    have hl (z : ℝ) (hz : (z - shift (1/4) false) / (1/4) ∈ level (1/4) n) : z ≤ 1/4 := by
      have h := (level_unit hq (by norm_num) n hz).2
      have h' := (div_le_iff₀ hq).1 h
      simpa [shift] using h'
    have hr (z : ℝ) (hz : (z - shift (1/4) true) / (1/4) ∈ level (1/4) n) : 3/4 ≤ z := by
      have h := (level_unit hq (by norm_num) n hz).1
      have h' := (le_div_iff₀ hq).1 h
      simp [shift] at h'
      linarith
    have hs (t : ℝ) : √|((x-t)/(1/4) - (y-t)/(1/4))| = 2 * √|x-y| := by
      rw [show (x-t)/(1/4) - (y-t)/(1/4) = 4*(x-y) by ring, abs_mul, abs_of_pos (by norm_num),
        Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
      rw [show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]]
    have hsep (h : (1/4 : ℝ) ≤ |x-y|) : 1 ≤ 2 * √|x-y| := by
      have ht := Real.sqrt_le_sqrt h
      have hq' : √(1 / 4 : ℝ) = 1 / 2 := by rw [Real.sqrt_div (by norm_num)]; norm_num
      linarith
    cases a <;> cases b
    · have h := ih ha hb
      rw [hs (shift (1/4) false)] at h
      simp only [shift, Bool.false_eq_true, ↓reduceIte, sub_zero] at h
      simp only [approx, hzero x (hl x ha), hzero y (hl y hb), add_zero, ← sub_div, abs_div]
      norm_num
      linarith
    · exact (abs_le.2 ⟨by linarith [(approx_bounds hq (by norm_num) (n+1) x).1.1,
          (approx_bounds hq (by norm_num) (n+1) y).1.2],
        by linarith [(approx_bounds hq (by norm_num) (n+1) x).1.2,
          (approx_bounds hq (by norm_num) (n+1) y).1.1]⟩).trans
        (hsep ((le_abs.2 (Or.inr (by linarith [hl x ha, hr y hb])))))
    · exact (abs_le.2 ⟨by linarith [(approx_bounds hq (by norm_num) (n+1) x).1.1,
          (approx_bounds hq (by norm_num) (n+1) y).1.2],
        by linarith [(approx_bounds hq (by norm_num) (n+1) x).1.2,
          (approx_bounds hq (by norm_num) (n+1) y).1.1]⟩).trans
        (hsep ((le_abs.2 (Or.inl (by linarith [hr x ha, hl y hb])))))
    · have h := ih ha hb
      rw [hs (shift (1/4) true)] at h
      simp only [shift, ↓reduceIte] at h
      simp only [approx, hone x (hr x ha), hone y (hr y hb), ← sub_div, add_sub_add_left_eq_sub,
        abs_div]
      norm_num
      linarith

private lemma cantor_quarter_positive : (Measure.hausdorffMeasure (1/2)) (cantor (1/4)) ≠ 0 := by
  have hc : (0 : ℝ) < 1/4 := by norm_num
  obtain ⟨S, hcont, _, hb, hs, ht⟩ := staircase_exists hc (by norm_num)
  have him : Icc 0 1 ⊆ S '' cantor (1/4) := by
    intro y hy
    let A := Icc (0 : ℝ) 1 ∩ S ⁻¹' {y}
    have hA : IsCompact A := isCompact_Icc.inter_right (isClosed_singleton.preimage hcont)
    have hsurj := intermediate_value_Icc (f := S) (by norm_num : (0 : ℝ) ≤ 1) hcont.continuousOn
    rw [(hb 0).2.1 le_rfl, (hb 1).2.2 le_rfl] at hsurj
    obtain ⟨x, hx, hxy⟩ := hsurj hy
    have hne : A.Nonempty := ⟨x, hx, hxy⟩
    have hmin := hA.sInf_mem hne
    refine ⟨sInf A, ?_, hmin.2⟩
    by_contra hnot
    have hlocal := staircase_locally_constant hc hb hs hnot
    have h0 : (0 : ℝ) < sInf A := lt_of_le_of_ne hmin.1.1 fun he =>
      hnot (he ▸ (endpoints_mem hc).1)
    obtain ⟨l, r, ⟨hl, hr⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 hlocal
    obtain ⟨z, hz₁, hz₂⟩ := exists_between (max_lt hl h0)
    have hzA : z ∈ A := ⟨⟨(le_max_right l 0).trans hz₁.le, hz₂.le.trans hmin.1.2⟩,
      (hsub ⟨(le_max_left l 0).trans_lt hz₁, hz₂.trans hr⟩).trans hmin.2⟩
    exact hz₂.not_ge (csInf_le hA.bddBelow hzA)
  have hHolder : HolderOnWith 2 (1/2) S (cantor (1/4)) := by
    intro x hx y hy
    have hxy : |S x - S y| ≤ 2 * √|x-y| :=
      le_of_tendsto ((ht x).sub (ht y)).abs
        (.of_forall fun n => approx_holder n ((mem_iInter.1 hx) n) ((mem_iInter.1 hy) n))
    rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]
    norm_num only [ENNReal.coe_ofNat, NNReal.coe_div, NNReal.coe_one, NNReal.coe_two]
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num), ← Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal hxy
  intro hzero
  have h := hHolder.hausdorffMeasure_image_le (by norm_num) (by norm_num : (0:ℝ) ≤ 1)
  norm_num [hzero] at h
  have hm := (measure_mono (μ := (volume : Measure ℝ)) him).trans_eq h
  rw [Real.volume_Icc] at hm
  norm_num at hm


-- Use maximal dyadic intervals whose width is bounded by squared distance to K.
private abbrev Grid := ℕ × ℤ

private noncomputable def grid (n : ℕ) (j : ℤ) : ℝ := j / (2 : ℝ)^n
private noncomputable def lo (i : Grid) : ℝ := grid i.1 i.2
private noncomputable def hi (i : Grid) : ℝ := grid i.1 (i.2+1)
private noncomputable def inside (i : Grid) : Set ℝ := Ioo (lo i) (hi i)
private noncomputable def closedCell (i : Grid) : Set ℝ := Icc (lo i) (hi i)

private lemma width (i : Grid) : hi i - lo i = (1/2 : ℝ)^i.1 := by
  simp only [hi, lo, grid, Int.cast_add, Int.cast_one, ← sub_div, add_sub_cancel_left, div_pow, one_pow]

private lemma lo_lt_hi (i : Grid) : lo i < hi i := by
  have h : 0 < (1/2 : ℝ)^i.1 := by positivity
  linarith [width i]

private lemma grid_refine {n m : ℕ} (hn : n ≤ m) (j : ℤ) :
    grid n j = grid m (j * (2 : ℤ)^(m-n)) := by
  have hn' : m = n + (m-n) := by omega
  simp only [grid, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  conv_rhs => rw [show (2 : ℝ)^m = 2^n * 2^(m-n) by nth_rw 1 [hn']; rw [pow_add]]
  field_simp

private lemma not_grid_inside {n : ℕ} (j k : ℤ) : grid n j ∉ inside (n,k) := by
  rintro ⟨h₁, h₂⟩
  have h : 0 < (2 : ℝ)^n := by positivity
  have h₁' : k < j := by exact_mod_cast (div_lt_div_iff_of_pos_right h).1 h₁
  have h₂' : j < k+1 := by exact_mod_cast (div_lt_div_iff_of_pos_right h).1 h₂
  omega

private lemma grid_nested {i j : Grid} (hn : i.1 ≤ j.1) {x : ℝ}
    (hx : x ∈ inside i) (hy : x ∈ inside j) : closedCell j ⊆ closedCell i := by
  have h₁ : lo i ∉ inside j := by
    rw [lo, grid_refine hn]
    exact not_grid_inside _ _
  have h₂ : hi i ∉ inside j := by
    rw [hi, grid_refine hn]
    exact not_grid_inside _ _
  apply Icc_subset_Icc
  · exact le_of_not_gt fun h => h₁ ⟨h, hx.1.trans hy.2⟩
  · exact le_of_not_gt fun h => h₂ ⟨hy.1.trans hx.2, h⟩

private def admissible (K : Set ℝ) (i : Grid) : Prop :=
  ∀ y ∈ closedCell i, ∀ u ∈ K, hi i - lo i ≤ |y-u|^2

private def selected (K : Set ℝ) (i : Grid) : Prop :=
  admissible K i ∧ ∀ j : Grid, j.1 < i.1 → closedCell i ⊆ closedCell j → ¬ admissible K j

private lemma selected_unique {K : Set ℝ} {i j : Grid} (hi' : selected K i) (hj' : selected K j)
    {x : ℝ} (hxi : x ∈ inside i) (hxj : x ∈ inside j) : i = j := by
  have heq : i.1 = j.1 := by
    rcases lt_trichotomy i.1 j.1 with h | h | h
    · exact (hj'.2 i h (grid_nested h.le hxi hxj) hi'.1).elim
    · exact h
    · exact (hi'.2 j h (grid_nested h.le hxj hxi) hj'.1).elim
  have hlo := (grid_nested heq.le hxi hxj) (left_mem_Icc.2 (lo_lt_hi j).le)
  have hlo' := (grid_nested heq.ge hxj hxi) (left_mem_Icc.2 (lo_lt_hi i).le)
  have h : lo i = lo j := le_antisymm hlo.1 hlo'.1
  simp only [lo, grid, heq] at h
  exact Prod.ext heq (by exact_mod_cast (div_left_inj' (by positivity : (2 : ℝ)^j.1 ≠ 0)).1 h)

private noncomputable def gridPoints : Set ℝ := range fun i : Grid => lo i

private lemma covered_by_selected {K : Set ℝ} (hK : IsClosed K) {x : ℝ}
    (hx : x ∉ K) (hgrid : x ∉ gridPoints) :
    ∃ i : Grid, selected K i ∧ x ∈ inside i := by
  classical
  obtain ⟨δ, hd, hball⟩ := Metric.isOpen_iff.1 hK.isOpen_compl x hx
  have hdist (u : ℝ) (hu : u ∈ K) : δ ≤ dist u x := le_of_not_gt fun h => hball h hu
  have hpow : Tendsto (fun n : ℕ => (1/2 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hsmall : ∀ᶠ n : ℕ in atTop, (1/2 : ℝ)^n < min (δ/2) ((δ/2)^2) :=
    hpow (gt_mem_nhds (by positivity))
  obtain ⟨n, hn⟩ := hsmall.exists
  let k : ℤ := ⌊x*(2:ℝ)^n⌋
  have hpos : 0 < (2:ℝ)^n := by positivity
  have hl : lo (n,k) ≤ x := (div_le_iff₀ hpos).2 (Int.floor_le _)
  have hr : x < hi (n,k) := by
    apply (lt_div_iff₀ hpos).2
    simp [k, Int.lt_floor_add_one]
  have hx' : x ∈ inside (n,k) :=
    ⟨lt_of_le_of_ne hl fun h => hgrid ⟨(n,k), h⟩, hr⟩
  have ha : admissible K (n,k) := by
    intro y hy u hu
    have hw := width (n,k)
    have hyx := Real.dist_le_of_mem_Icc hy (Ioo_subset_Icc_self hx')
    have ht := dist_triangle u y x
    rw [dist_comm u y, Real.dist_eq y u] at ht
    have h₁ : δ/2 ≤ |y-u| := by
      linarith [min_le_left (δ/2) ((δ/2)^2), hdist u hu]
    have h₂ : (δ/2)^2 ≤ |y-u|^2 := by gcongr
    exact hw.le.trans ((hn.trans_le (min_le_right _ _)).le.trans h₂)
  let P (m : ℕ) := ∃ j : ℤ, admissible K (m,j) ∧ x ∈ inside (m,j)
  have hex : ∃ m, P m := ⟨n, k, ha, hx'⟩
  obtain ⟨j, hj, hxj⟩ := Nat.find_spec hex
  refine ⟨(Nat.find hex,j), ⟨hj, ?_⟩, hxj⟩
  intro i hn' hsub hi'
  have hxI := hsub (Ioo_subset_Icc_self hxj)
  have hl' : lo i < x := lt_of_le_of_ne hxI.1 fun h => hgrid ⟨i, h⟩
  have hr' : x < hi i := lt_of_le_of_ne hxI.2 fun h => hgrid ⟨(i.1,i.2+1), h.symm⟩
  exact Nat.find_min hex hn' ⟨i.2, hi', hl', hr'⟩

private lemma selected_order {K : Set ℝ} {i j : Grid} (hi' : selected K i) (hj' : selected K j)
    (hne : i ≠ j) : hi i ≤ lo j ∨ hi j ≤ lo i := by
  by_contra! h
  obtain ⟨x, hl, hr⟩ := exists_between
    (show max (lo i) (lo j) < min (hi i) (hi j) by
      exact lt_min (max_lt (lo_lt_hi i) h.1) (max_lt h.2 (lo_lt_hi j)))
  exact hne (selected_unique hi' hj' ⟨(le_max_left ..).trans_lt hl, hr.trans_le (min_le_left ..)⟩
    ⟨(le_max_right ..).trans_lt hl, hr.trans_le (min_le_right ..)⟩)


-- Put a rescaled thin staircase on every selected interval and fix the remaining points.
private noncomputable def into (i : Grid) (x : ℝ) : ℝ := (x - lo i)/(hi i - lo i)
private noncomputable def outOf (i : Grid) (x : ℝ) : ℝ := lo i + (hi i - lo i)*x
private noncomputable def piece (S : ℝ → ℝ) (i : Grid) : ℝ → ℝ := outOf i ∘ S ∘ into i

private lemma into_mono (i : Grid) : Monotone (into i) := by
  intro x y h
  exact div_le_div_of_nonneg_right (sub_le_sub_right h _) (sub_nonneg.2 (lo_lt_hi i).le)

private lemma out_mono (i : Grid) : Monotone (outOf i) := by
  intro x y h
  exact add_le_add_right (mul_le_mul_of_nonneg_left h (sub_nonneg.2 (lo_lt_hi i).le)) _

private lemma out_into (i : Grid) (x : ℝ) : outOf i (into i x) = x := by
  dsimp [outOf, into]
  field_simp [(sub_pos.2 (lo_lt_hi i)).ne']
  ring

private lemma piece_bounds {S : ℝ → ℝ} (hb : ∀ x, S x ∈ Icc 0 1)
    (i : Grid) (x : ℝ) : piece S i x ∈ closedCell i := by
  have h := hb (into i x)
  exact ⟨by simpa [outOf, piece] using out_mono i h.1,
    by simpa [outOf, piece] using out_mono i h.2⟩

private noncomputable def patch (K : Set ℝ) (S : ℝ → ℝ) (x : ℝ) : ℝ := by
  classical
  exact if h : ∃ i : Grid, selected K i ∧ x ∈ inside i then piece S h.choose x else x

private lemma patch_inside {K : Set ℝ} {S : ℝ → ℝ} {i : Grid} (hi' : selected K i)
    {x : ℝ} (hx : x ∈ inside i) : patch K S x = piece S i x := by
  classical
  unfold patch
  have h : ∃ j : Grid, selected K j ∧ x ∈ inside j := ⟨i, hi', hx⟩
  rw [dif_pos h, selected_unique h.choose_spec.1 hi' h.choose_spec.2 hx]

private lemma patch_outside {K : Set ℝ} {S : ℝ → ℝ} {x : ℝ}
    (h : ¬ ∃ i : Grid, selected K i ∧ x ∈ inside i) : patch K S x = x := by
  classical
  simp [patch, h]

private lemma patch_closed {K : Set ℝ} {S : ℝ → ℝ} (h₀ : S 0 = 0) (h₁ : S 1 = 1)
    {i : Grid} (hi' : selected K i) {x : ℝ} (hx : x ∈ closedCell i) :
    patch K S x = piece S i x := by
  rcases eq_or_lt_of_le hx.1 with h | hl
  · rw [← h]
    rw [patch_outside, show piece S i (lo i) = lo i by simp [piece, into, outOf, h₀]]
    rintro ⟨j, hj, hjx⟩
    have hne : i ≠ j := fun he => lt_irrefl _ (he ▸ hjx.1)
    rcases selected_order hi' hj hne with hh | hh
    · exact (lo_lt_hi i).not_ge (hh.trans hjx.1.le)
    · exact hjx.2.not_ge hh
  · rcases eq_or_lt_of_le hx.2 with h | hr
    · rw [h]
      rw [patch_outside, show piece S i (hi i) = hi i by
        simp [piece, into, outOf, h₁, (sub_pos.2 (lo_lt_hi i)).ne']]
      rintro ⟨j, hj, hjx⟩
      have hne : i ≠ j := fun he => lt_irrefl _ (he ▸ hjx.2)
      rcases selected_order hi' hj hne with hh | hh
      · exact hjx.1.not_ge hh
      · exact (lo_lt_hi i).not_ge (hjx.2.le.trans hh)
    · exact patch_inside hi' ⟨hl, hr⟩

private lemma patch_monotone (K : Set ℝ) {S : ℝ → ℝ}
    (hb : ∀ x, S x ∈ Icc 0 1) (hs : Monotone S) : Monotone (patch K S) := by
  intro x y hxy
  by_cases hx : ∃ i : Grid, selected K i ∧ x ∈ inside i
  · obtain ⟨i, hi', hxi⟩ := hx
    rw [patch_inside hi' hxi]
    by_cases hy : ∃ j : Grid, selected K j ∧ y ∈ inside j
    · obtain ⟨j, hj', hyj⟩ := hy
      rw [patch_inside hj' hyj]
      by_cases he : i = j
      · subst j
        exact (out_mono i).comp (hs.comp (into_mono i)) hxy
      · have ho := (selected_order hi' hj' he).resolve_right (fun h =>
          (hyj.2.trans_le (h.trans (hxi.1.le.trans hxy))).false)
        exact (piece_bounds hb i x).2.trans (ho.trans (piece_bounds hb j y).1)
    · rw [patch_outside hy]
      have h : hi i ≤ y := le_of_not_gt fun h => hy ⟨i, hi', hxi.1.trans_le hxy, h⟩
      exact (piece_bounds hb i x).2.trans h
  · rw [patch_outside hx]
    by_cases hy : ∃ j : Grid, selected K j ∧ y ∈ inside j
    · obtain ⟨j, hj', hyj⟩ := hy
      rw [patch_inside hj' hyj]
      have h : x ≤ lo j := le_of_not_gt fun h => hx ⟨j, hj', h, hxy.trans_lt hyj.2⟩
      exact h.trans (piece_bounds hb j y).1
    · rwa [patch_outside hy]

private lemma patch_surjective (K : Set ℝ) {S : ℝ → ℝ}
    (hS : Continuous S) (h₀ : S 0 = 0) (h₁ : S 1 = 1) : Function.Surjective (patch K S) := by
  intro y
  by_cases hy : ∃ i : Grid, selected K i ∧ y ∈ inside i
  · obtain ⟨i, hi', hyi⟩ := hy
    have hc : Continuous (piece S i) := by
      unfold piece outOf into
      fun_prop
    have hsur := intermediate_value_Icc (lo_lt_hi i).le hc.continuousOn
    have hleft : piece S i (lo i) = lo i := by simp [piece, into, outOf, h₀]
    have hright : piece S i (hi i) = hi i := by
      simp [piece, into, outOf, h₁, (sub_pos.2 (lo_lt_hi i)).ne']
    rw [hleft, hright] at hsur
    obtain ⟨x, hx, hxy⟩ := hsur (Ioo_subset_Icc_self hyi)
    exact ⟨x, (patch_closed h₀ h₁ hi' hx).trans hxy⟩
  · exact ⟨y, patch_outside hy⟩

private lemma patch_error {K : Set ℝ} {S : ℝ → ℝ} (hb : ∀ x, S x ∈ Icc 0 1)
    (y : ℝ) {u : ℝ} (hu : u ∈ K) : |patch K S y - y| ≤ |y-u|^2 := by
  by_cases hy : ∃ i : Grid, selected K i ∧ y ∈ inside i
  · obtain ⟨i, hi', hyi⟩ := hy
    rw [patch_inside hi' hyi]
    exact (show |piece S i y - y| ≤ hi i - lo i by
      rw [← Real.dist_eq]
      exact Real.dist_le_of_mem_Icc (piece_bounds hb i y) (Ioo_subset_Icc_self hyi)).trans
        (hi'.1 y (Ioo_subset_Icc_self hyi) u hu)
  · rw [patch_outside hy, sub_self, abs_zero]
    positivity

private lemma patch_deriv_one {K : Set ℝ} {S : ℝ → ℝ} (hb : ∀ x, S x ∈ Icc 0 1)
    {u : ℝ} (hu : u ∈ K) : HasDerivAt (patch K S) 1 u := by
  have h := patch_error hb u hu
  have hfix : patch K S u = u := sub_eq_zero.1 (by simpa using h)
  apply HasDerivAt.of_isLittleO
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds u hε] with y hy
  have hsmall : |y-u| ≤ ε := (show dist y u < ε from hy).le.trans_eq rfl
  rw [hfix, smul_eq_mul, mul_one, sub_sub_sub_cancel_right, Real.norm_eq_abs, Real.norm_eq_abs]
  refine (patch_error hb y hu).trans ?_
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right hsmall (abs_nonneg (y-u))

private theorem real_counterexample :
    ∃ (f : ℝ → ℝ) (K E : Set ℝ), Continuous f ∧ IsClosed K ∧ μH[1/2] K ≠ 0 ∧
      μH[1] K = 0 ∧ μH[1/2] E = 0 ∧
      (∀ x ∈ K, HasDerivAt f 1 x) ∧ (∀ x, x ∉ K → x ∉ E → HasDerivAt f 0 x) := by
  let K := cantor (1/4)
  let T := cantor (1/16)
  have hT : μH[1/2] T = 0 := by
    apply cantor_null (by norm_num) (by norm_num) (by norm_num)
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num)]
    norm_num [show √(16 : ℝ) = 4 by rw [show (16 : ℝ) = 4^2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]]
  let E := gridPoints ∪ ⋃ i : Grid, outOf i '' T
  have hE : μH[1/2] E = 0 := by
    let := Measure.nullSingletonClass_hausdorff ℝ (d := 1/2) (by norm_num)
    apply measure_union_null ((countable_range _).measure_zero _)
    apply measure_iUnion_null
    intro i
    have hLip : LipschitzWith ‖hi i - lo i‖₊ (outOf i) :=
      (isometry_add_left (lo i)).lipschitz.comp (lipschitzWith_smul (hi i - lo i)) |>.weaken (by simp)
    have hh := hLip.hausdorffMeasure_image_le (by norm_num : (0:ℝ) ≤ 1/2) T
    rw [hT, mul_zero] at hh
    exact le_antisymm hh bot_le
  have ht : (0 : ℝ) < 1/16 := by norm_num
  obtain ⟨S, hcont, hmono, hb, hs, _⟩ := staircase_exists ht (by norm_num)
  have h₀ := (hb 0).2.1 le_rfl
  have h₁ := (hb 1).2.2 le_rfl
  have hbound (x : ℝ) := (hb x).1
  refine ⟨patch K S, K, E, (patch_monotone K hbound hmono).continuous_of_surjective
    (patch_surjective K hcont h₀ h₁), cantor_closed _, cantor_quarter_positive, ?_, hE,
    fun x hx => patch_deriv_one hbound hx, ?_⟩
  · apply cantor_null (by norm_num) (by norm_num) (by norm_num)
    norm_num
  · intro x hxK hxE
    obtain ⟨i, hi', hx⟩ := covered_by_selected (cantor_closed _) hxK (fun h => hxE (Or.inl h))
    have hnot : into i x ∉ T := fun h =>
      hxE (Or.inr (mem_iUnion.2 ⟨i, into i x, h, out_into i x⟩))
    have hconstant := staircase_locally_constant ht hb hs hnot
    have hci : Continuous (into i) := by unfold into; fun_prop
    have he := hci.continuousAt.preimage_mem_nhds hconstant
    have hin : inside i ∈ 𝓝 x := isOpen_Ioo.mem_nhds hx
    refine (hasDerivAt_const x (patch K S x)).congr_of_eventuallyEq ?_
    filter_upwards [hin, he] with y hy hy'
    change S (into i y) = S (into i x) at hy'
    rw [patch_inside hi' hy, patch_inside hi' hx]
    change outOf i (S (into i y)) = outOf i (S (into i x))
    rw [hy']

private noncomputable def coordinate : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toLinearEquiv := (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).toLinearEquiv
  norm_map' := by
    intro x
    change ‖x.ofLp default‖ = ‖x‖
    rw [PiLp.norm_eq_of_L2, Fintype.sum_unique, Real.sqrt_sq (norm_nonneg _)]

private lemma coordinate_measure (d : ℝ) (A : Set ℝ) :
    μH[d] (coordinate ⁻¹' A) = μH[d] A := by
  have himage : coordinate.symm '' A = coordinate ⁻¹' A := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change coordinate (coordinate.symm y) ∈ A
      simpa using hy
    · intro hx
      exact ⟨coordinate x, hx, coordinate.symm_apply_apply x⟩
  rw [← himage]
  exact coordinate.symm.toIsometryEquiv.hausdorffMeasure_image d A

end CantorCounterexample

open CantorCounterexample

set_option maxHeartbeats 1000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_472391.main) := by
  intro h
  obtain ⟨f, K, E, hcont, _, hKpos, hKnull, hEnull, hone, hzero⟩ := real_counterexample
  let F : EuclideanSpace ℝ (Fin 1) → ℝ := f ∘ coordinate
  let L := coordinate.toLinearIsometry.toContinuousLinearMap
  have hd (x : EuclideanSpace ℝ (Fin 1)) (a : ℝ) (ha : HasDerivAt f a (coordinate x)) :
      HasFDerivAt F (a • L) x :=
    ha.comp_hasFDerivAt x L.hasFDerivAt
  have ae_avoid (d : ℝ) (A : Set ℝ) (hA : μH[d] A = 0) :
      ∀ᵐ x ∂(μH[d] : Measure (EuclideanSpace ℝ (Fin 1))), coordinate x ∉ A := by
    rw [ae_iff, show {x | ¬ coordinate x ∉ A} = coordinate ⁻¹' A by ext x; simp]
    exact (coordinate_measure d A).trans hA
  have aeE := ae_avoid (1/2) E hEnull
  have hDiff : ∀ᵐ x ∂(μH[1/2] : Measure (EuclideanSpace ℝ (Fin 1))), DifferentiableAt ℝ F x := by
    filter_upwards [aeE] with x hx
    by_cases hmem : coordinate x ∈ K
    · exact (hd x 1 (hone _ hmem)).differentiableAt
    · exact (hd x 0 (hzero _ hmem hx)).differentiableAt
  have hcon := h 1 (1/2) (by norm_num) (by norm_num) univ F isOpen_univ
    (hcont.comp coordinate.continuous).continuousOn (by simpa using hDiff)
  simp only [Measure.restrict_univ, Nat.cast_one] at hcon
  have hEnull' : μH[1] E = 0 :=
    le_antisymm ((Measure.hausdorffMeasure_mono (by norm_num : (1/2 : ℝ) ≤ 1) E).trans_eq hEnull)
      bot_le
  have aeZero : ∀ᵐ x ∂(μH[1] : Measure (EuclideanSpace ℝ (Fin 1))),
      coordinate x ∉ K ∧ coordinate x ∉ E := by
    filter_upwards [ae_avoid 1 K hKnull, ae_avoid 1 E hEnull'] with x hx hy
    exact ⟨hx, hy⟩
  have hzeroAE : fderiv ℝ F =ᵐ[μH[1]] 0 := by
    filter_upwards [aeZero] with x hx
    change fderiv ℝ F x = 0
    rw [(hd x 0 (hzero _ hx.1 hx.2)).fderiv, zero_smul]
  have hnormZero := (eLpNormEssSup_eq_zero_iff (f := fderiv ℝ F) (μ := μH[1])).2 hzeroAE
  rw [hnormZero] at hcon
  have hae := enorm_ae_le_eLpNormEssSup (fderiv ℝ F) μH[1/2]
  rw [hcon, ae_iff] at hae
  apply hKpos
  rw [← coordinate_measure (1/2) K]
  apply measure_mono_null _ hae
  intro x hx
  have hx' : coordinate x ∈ K := hx
  change ¬ ‖fderiv ℝ F x‖ₑ ≤ 0
  rw [(hd x 1 (hone _ hx')).fderiv, one_smul]
  simp [L]
