import OMAStatements.S_mo_39098

open OMA.S_mo_39098

open MeasureTheory unitInterval

namespace OMA.P_mo_39098

noncomputable def g (N k : ℕ) (t : ℝ) : ℝ := max (1 - |2 * (N : ℝ) * t - (2 * (k : ℝ) + 1)|) 0

lemma g_nonneg (N k : ℕ) (t : ℝ) : 0 ≤ g N k t := le_max_right _ _

lemma g_le_one (N k : ℕ) (t : ℝ) : g N k t ≤ 1 :=
  max_le (by linarith [abs_nonneg (2 * (N : ℝ) * t - (2 * (k : ℝ) + 1))]) zero_le_one

lemma g_lip (N k : ℕ) (x y : ℝ) : |g N k y - g N k x| ≤ 2 * N * |y - x| := by
  unfold g
  calc |max (1 - |2 * (N : ℝ) * y - (2 * (k : ℝ) + 1)|) 0
        - max (1 - |2 * (N : ℝ) * x - (2 * (k : ℝ) + 1)|) 0|
      ≤ |(1 - |2 * (N : ℝ) * y - (2 * (k : ℝ) + 1)|) - (1 - |2 * (N : ℝ) * x - (2 * (k : ℝ) + 1)|)| :=
        abs_max_sub_max_le_abs _ _ _
    _ = |(|2 * (N : ℝ) * x - (2 * (k : ℝ) + 1)| - |2 * (N : ℝ) * y - (2 * (k : ℝ) + 1)|)| := by
        congr 1; ring
    _ ≤ |(2 * (N : ℝ) * x - (2 * (k : ℝ) + 1)) - (2 * (N : ℝ) * y - (2 * (k : ℝ) + 1))| :=
        abs_abs_sub_abs_le_abs_sub _ _
    _ = 2 * N * |y - x| := by
        rw [show (2 * (N : ℝ) * x - (2 * (k : ℝ) + 1)) - (2 * (N : ℝ) * y - (2 * (k : ℝ) + 1))
          = (2 * N) * (x - y) by ring, abs_mul, abs_of_nonneg (by positivity), abs_sub_comm]

lemma g_pos {N k : ℕ} {t : ℝ} (h : 0 < g N k t) : (k : ℝ) < N * t ∧ (N : ℝ) * t < k + 1 := by
  rw [g, lt_max_iff] at h
  rcases h with h | h
  · have := abs_lt.1 (by linarith : |2 * (N : ℝ) * t - (2 * (k : ℝ) + 1)| < 1)
    constructor <;> linarith [this.1, this.2]
  · exact absurd h (lt_irrefl 0)

lemma card_pos (N : ℕ) (t : ℝ) :
    (Finset.univ.filter (fun k : Fin N => 0 < g N k t)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter] at ha hb
  obtain ⟨h1, h2⟩ := g_pos ha.2
  obtain ⟨h3, h4⟩ := g_pos hb.2
  have e1 : (a : ℕ) < b + 1 := by exact_mod_cast (by linarith : ((a : ℕ) : ℝ) < (b : ℕ) + 1)
  have e2 : (b : ℕ) < a + 1 := by exact_mod_cast (by linarith : ((b : ℕ) : ℝ) < (a : ℕ) + 1)
  ext; omega

lemma sum_bound (N : ℕ) (x y : ℝ) :
    ∑ k : Fin N, |g N k y - g N k x| ≤ 2 * min 1 (2 * N * |y - x|) := by
  set A := Finset.univ.filter (fun k : Fin N => 0 < g N k y) with hA
  set B := Finset.univ.filter (fun k : Fin N => 0 < g N k x) with hB
  have hsub : ∑ k : Fin N, |g N k y - g N k x| = ∑ k ∈ A ∪ B, |g N k y - g N k x| := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hk
    simp only [hA, hB, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      not_or, not_lt] at hk
    have h1 : g N k y = 0 := le_antisymm hk.1 (g_nonneg _ _ _)
    have h2 : g N k x = 0 := le_antisymm hk.2 (g_nonneg _ _ _)
    simp [h1, h2]
  rw [hsub]
  have hterm : ∀ k ∈ A ∪ B, |g N k y - g N k x| ≤ min 1 (2 * N * |y - x|) := by
    intro k _
    refine le_min ?_ (g_lip N k x y)
    have := g_nonneg N k y; have := g_nonneg N k x
    have := g_le_one N k y; have := g_le_one N k x
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  have hm : 0 ≤ min 1 (2 * (N : ℝ) * |y - x|) := le_min zero_le_one (by positivity)
  have hc1 := Finset.card_union_le A B
  have hc2 : A.card ≤ 1 := card_pos N y
  have hc3 : B.card ≤ 1 := card_pos N x
  have hc : ((A ∪ B).card : ℝ) ≤ 2 := by
    have : (A ∪ B).card ≤ 2 := by omega
    exact_mod_cast this
  calc ∑ k ∈ A ∪ B, |g N k y - g N k x| ≤ (A ∪ B).card • min 1 (2 * (N : ℝ) * |y - x|) :=
        Finset.sum_le_card_nsmul _ _ _ hterm
    _ ≤ 2 * min 1 (2 * N * |y - x|) := by
        rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hc hm

noncomputable def gc (N k : ℕ) : C(I, ℝ) := ⟨fun t => g N k t, by unfold g; fun_prop⟩

noncomputable def mu (n : ℕ) : @Measure C(I, ℝ) (borel C(I, ℝ)) :=
  let _ : MeasurableSpace C(I, ℝ) := borel C(I, ℝ)
  ∑ k : Fin (n + 1), ((n + 1 : ℕ) : ENNReal)⁻¹ • Measure.dirac (gc (n + 1) k)

lemma mu_apply (n : ℕ) (s : Set C(I, ℝ)) (hs : @MeasurableSet _ (borel C(I, ℝ)) s) :
    mu n s = ∑ k : Fin (n + 1), ((n + 1 : ℕ) : ENNReal)⁻¹ * s.indicator 1 (gc (n + 1) k) := by
  let _ : MeasurableSpace C(I, ℝ) := borel C(I, ℝ)
  simp [mu, Measure.dirac_apply' _ hs]

lemma mu_all (n : ℕ) (s : Set C(I, ℝ)) (hs : @MeasurableSet _ (borel C(I, ℝ)) s)
    (h : ∀ k : Fin (n + 1), gc (n + 1) k ∈ s) : mu n s = 1 := by
  rw [mu_apply n s hs]
  simp only [Set.indicator_of_mem (h _), Pi.one_apply, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by simp) (by simp)

lemma mu_none (n : ℕ) (s : Set C(I, ℝ)) (hs : @MeasurableSet _ (borel C(I, ℝ)) s)
    (h : ∀ k : Fin (n + 1), gc (n + 1) k ∉ s) : mu n s = 0 := by
  rw [mu_apply n s hs]
  simp [Set.indicator_of_notMem (h _)]

lemma mu_prob (n : ℕ) : IsProbabilityMeasure (mu n) := by
  let _ : MeasurableSpace C(I, ℝ) := borel C(I, ℝ)
  exact ⟨mu_all n Set.univ MeasurableSet.univ (fun _ => Set.mem_univ _)⟩

lemma mu_lint (n : ℕ) (F : C(I, ℝ) → ENNReal) (hF : @Measurable _ _ (borel C(I, ℝ)) _ F) :
    @lintegral _ (borel C(I, ℝ)) (mu n) F
      = ∑ k : Fin (n + 1), ((n + 1 : ℕ) : ENNReal)⁻¹ * F (gc (n + 1) k) := by
  let _ : MeasurableSpace C(I, ℝ) := borel C(I, ℝ)
  simp [mu, lintegral_finsetSum_measure, lintegral_smul_measure, lintegral_dirac' _ hF]

lemma moment (n : ℕ) (t1 t2 : I) :
    MomentBound mu 1 1 4 n t1 t2 ∧
      @lintegral _ (borel C(I, ℝ)) (mu n) (fun f => ENNReal.ofReal (|f t2 - f t1| ^ (1 : ℝ)))
        ≤ ENNReal.ofReal (2 / (n + 1)) := by
  let _ : MeasurableSpace C(I, ℝ) := borel C(I, ℝ)
  have : BorelSpace C(I, ℝ) := ⟨rfl⟩
  have hF : Measurable (fun f : C(I, ℝ) => ENNReal.ofReal (|f t2 - f t1| ^ (1 : ℝ))) := by
    simp only [Real.rpow_one]
    exact ENNReal.measurable_ofReal.comp (by fun_prop : Continuous
      (fun f : C(I, ℝ) => |f t2 - f t1|)).measurable
  have hN : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have key : @lintegral _ (borel C(I, ℝ)) (mu n) (fun f => ENNReal.ofReal (|f t2 - f t1| ^ (1 : ℝ)))
      = ENNReal.ofReal ((∑ k : Fin (n + 1), |g (n + 1) k t2 - g (n + 1) k t1|) / (n + 1 : ℕ)) := by
    rw [mu_lint n _ hF, Finset.sum_div, ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [Real.rpow_one]
    rw [ENNReal.ofReal_div_of_pos hN, ENNReal.ofReal_natCast, div_eq_mul_inv, mul_comm]
    rfl
  have hs := sum_bound (n + 1) (t1 : ℝ) (t2 : ℝ)
  have hm1 := min_le_left (1 : ℝ) (2 * ((n + 1 : ℕ) : ℝ) * |(t2 : ℝ) - t1|)
  have hm2 := min_le_right (1 : ℝ) (2 * ((n + 1 : ℕ) : ℝ) * |(t2 : ℝ) - t1|)
  refine ⟨?_, ?_⟩
  · unfold MomentBound
    rw [key, Real.rpow_one]
    apply ENNReal.ofReal_le_ofReal
    rw [div_le_iff₀ hN]
    nlinarith
  · rw [key]
    apply ENNReal.ofReal_le_ofReal
    push_cast at hN hs hm1 ⊢
    rw [div_le_div_iff_of_pos_right hN]
    linarith
    
lemma tight0 : TightAtZero mu := by
  let _ : MeasurableSpace C(I, ℝ) := borel C(I, ℝ)
  have : BorelSpace C(I, ℝ) := ⟨rfl⟩
  unfold TightAtZero
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  refine ⟨{0}, isCompact_singleton, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hmeas : Measurable (fun f : C(I, ℝ) => f 0) := (continuous_eval_const _).measurable
  rw [Measure.map_apply hmeas (measurableSet_singleton 0).compl]
  rw [mu_none n _ (hmeas (measurableSet_singleton 0).compl)]
  · simp
  intro k hk
  apply hk
  simp only [Set.mem_singleton_iff, gc, ContinuousMap.coe_mk, g, Set.Icc.coe_zero, mul_zero,
    zero_sub, abs_neg]
  rw [abs_of_nonneg (by positivity)]
  apply max_eq_right
  have : (0 : ℝ) ≤ (k : ℕ) := by positivity
  linarith

lemma compact_equi (K : Set C(I, ℝ)) (hK : IsCompact K) :
    ∃ δ > 0, ∀ f ∈ K, ∀ s s' : I, dist s s' < δ → |f s - f s'| < 1 := by
  obtain ⟨t, ht, hcov⟩ := Metric.totallyBounded_iff.1 hK.totallyBounded (1 / 4) (by norm_num)
  haveI := ht.to_subtype
  have hU : UniformEquicontinuous (fun y : t => ((y : C(I, ℝ)) : I → ℝ)) :=
    uniformEquicontinuous_finite.2
      (fun y => CompactSpace.uniformContinuous_of_continuous y.1.continuous)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformEquicontinuous_iff.1 hU (1 / 4) (by norm_num)
  refine ⟨δ, hδ, fun f hf s s' hss => ?_⟩
  obtain ⟨y, hy, hfy⟩ := Set.mem_iUnion₂.1 (hcov hf)
  have h1 := hδ' s s' hss ⟨y, hy⟩
  have h2 : dist (f s) (y s) ≤ dist f y := ContinuousMap.dist_apply_le_dist s
  have h3 : dist (f s') (y s') ≤ dist f y := ContinuousMap.dist_apply_le_dist s'
  rw [Metric.mem_ball] at hfy
  simp only [Real.dist_eq] at h1 h2 h3
  have := abs_sub_le (f s) (y s) (f s')
  have := abs_sub_le (y s) (y s') (f s')
  rw [abs_sub_comm (y s') (f s')] at *
  linarith

lemma not_tight : ¬ Tight mu := by
  let _ : MeasurableSpace C(I, ℝ) := borel C(I, ℝ)
  have : BorelSpace C(I, ℝ) := ⟨rfl⟩
  intro h
  unfold Tight at h
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at h
  obtain ⟨K, hK, hKμ⟩ := h (1 / 2) (by norm_num)
  obtain ⟨δ, hδ, hδK⟩ := compact_equi K hK
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  have hmem : ∃ k : Fin (n + 1), gc (n + 1) k ∈ K := by
    by_contra hc
    rw [not_exists] at hc
    have := hKμ (mu n) ⟨n, rfl⟩
    rw [mu_all n Kᶜ hK.isClosed.measurableSet.compl hc] at this
    norm_num at this
  obtain ⟨k, hk⟩ := hmem
  have hN : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hkN : (k : ℕ) < n + 1 := k.2
  have hkN' : ((k : ℕ) : ℝ) + 1 ≤ (n + 1 : ℕ) := by exact_mod_cast hkN
  have hk0 : (0 : ℝ) ≤ (k : ℕ) := by positivity
  let s : I := ⟨(2 * (k : ℕ) + 1) / (2 * (n + 1 : ℕ)), by
    constructor
    · positivity
    · rw [div_le_one (by positivity)]; linarith⟩
  let s' : I := ⟨((k : ℕ) : ℝ) / (n + 1 : ℕ), by
    constructor
    · positivity
    · rw [div_le_one hN]; linarith⟩
  have hd : dist s s' < δ := by
    rw [Subtype.dist_eq, Real.dist_eq]
    have : (s : ℝ) - s' = 1 / (2 * (n + 1 : ℕ)) := by
      simp only [s, s']
      field_simp
      ring
    rw [this, abs_of_pos (by positivity)]
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hδ] at hn
    push_cast at hn ⊢
    nlinarith
  have := hδK _ hk s s' hd
  have e1 : gc (n + 1) k s = 1 := by
    simp only [gc, ContinuousMap.coe_mk, g, s]
    rw [show 2 * ((n + 1 : ℕ) : ℝ) * ((2 * ((k : ℕ) : ℝ) + 1) / (2 * ((n + 1 : ℕ) : ℝ)))
      - (2 * ((k : ℕ) : ℝ) + 1) = 0 by field_simp; ring]
    simp
  have e2 : gc (n + 1) k s' = 0 := by
    simp only [gc, ContinuousMap.coe_mk, g, s']
    rw [show 2 * ((n + 1 : ℕ) : ℝ) * (((k : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))
      - (2 * ((k : ℕ) : ℝ) + 1) = -1 by field_simp; ring]
    simp
  rw [e1, e2] at this
  norm_num at this

end OMA.P_mo_39098

open OMA.P_mo_39098 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_39098.main) := by
  rintro (hA | hB)
  · apply not_tight
    refine hA mu mu_prob 1 2 1 (by norm_num) (by norm_num) (by norm_num) tight0 ?_
    intro t1 t2
    by_cases h : (t1 : ℝ) = t2
    · refine ⟨0, fun n _ => ?_⟩
      unfold MomentBound
      have h1 := (moment n t1 t2).1
      unfold MomentBound at h1
      rw [h, sub_self, abs_zero, Real.zero_rpow one_ne_zero, mul_zero] at h1
      rw [h, sub_self, abs_zero, Real.zero_rpow two_ne_zero, mul_zero]
      exact h1
    · have hpos : 0 < |(t2 : ℝ) - t1| := abs_pos.2 (sub_ne_zero.2 (Ne.symm h))
      obtain ⟨n0, hn0⟩ := exists_nat_gt (2 / |(t2 : ℝ) - t1| ^ (2 : ℝ))
      refine ⟨n0, fun n hn => ?_⟩
      unfold MomentBound
      refine le_trans (moment n t1 t2).2 (ENNReal.ofReal_le_ofReal ?_)
      have hp2 : 0 < |(t2 : ℝ) - t1| ^ (2 : ℝ) := by positivity
      have hn' : (n0 : ℝ) ≤ n := by exact_mod_cast hn
      rw [div_lt_iff₀ hp2] at hn0
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hn' hp2.le]
  · exact not_tight (hB mu mu_prob 1 4 (by norm_num) (by norm_num) tight0
      ⟨0, fun n _ t1 t2 => (moment n t1 t2).1⟩)
