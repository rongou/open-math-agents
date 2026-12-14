import OMAStatements.S_mo_40972
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.L2Space

namespace OMA.Helper

open MeasureTheory

private lemma continuous_measure_Iic_toReal (ν : Measure ℝ) [IsFiniteMeasure ν]
    [NullSingletonClass ν] : Continuous (fun x : ℝ => (ν (Set.Iic x)).toReal) := by
  rw [continuous_iff_continuousAt]
  intro b
  have ht : Filter.Tendsto (fun x : ℝ => (ν (Set.Icc (b - |x - b|) (b + |x - b|))).toReal)
      (nhds b) (nhds 0) := by
    have h1 := (ENNReal.continuousAt_toReal (by simp : (0 : ENNReal) ≠ ⊤)).tendsto.comp
      (tendsto_measure_Icc ν b)
    simp only [ENNReal.toReal_zero] at h1
    have h2 : Filter.Tendsto (fun x : ℝ => |x - b|) (nhds b) (nhds 0) := by
      have hc : Continuous (fun x : ℝ => |x - b|) := continuous_abs.comp (continuous_id.sub continuous_const)
      simpa [sub_self, abs_zero] using (hc.continuousAt (x := b)).tendsto
    exact h1.comp h2
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  rw [Metric.tendsto_nhds] at ht
  filter_upwards [ht ε hε] with x hx
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hx
  rw [Real.dist_eq]
  have h_le : |(ν (Set.Iic x)).toReal - (ν (Set.Iic b)).toReal| ≤
      (ν (Set.Icc (b - |x - b|) (b + |x - b|))).toReal := by
    rcases le_total b x with hbx | hxb
    · have hsub2 : Set.Ioc b x ⊆ Set.Icc (b - |x - b|) (b + |x - b|) := by
        intro y hy
        refine ⟨by linarith [abs_nonneg (x - b), hy.1], ?_⟩
        rw [abs_of_nonneg (sub_nonneg.mpr hbx)]
        linarith [hy.2]
      have hdisj : Disjoint (Set.Iic b) (Set.Ioc b x) :=
        Set.disjoint_left.mpr fun y h1 h2 => not_le_of_gt h2.1 h1
      have hdiff : ν (Set.Iic x) = ν (Set.Iic b) + ν (Set.Ioc b x) := by
        rw [← measure_union hdisj measurableSet_Ioc]
        congr 1
        exact (Set.Iic_union_Ioc_eq_Iic hbx).symm
      rw [hdiff, ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ν _),
        add_sub_cancel_left, abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono hsub2)
    · have hsub2 : Set.Ioc x b ⊆ Set.Icc (b - |x - b|) (b + |x - b|) := by
        intro y hy
        refine ⟨?_, by linarith [abs_nonneg (x - b), hy.2]⟩
        rw [abs_of_nonpos (sub_nonpos.mpr hxb)]
        linarith [hy.1]
      have hdisj : Disjoint (Set.Iic x) (Set.Ioc x b) :=
        Set.disjoint_left.mpr fun y h1 h2 => not_le_of_gt h2.1 h1
      have hdiff : ν (Set.Iic b) = ν (Set.Iic x) + ν (Set.Ioc x b) := by
        rw [← measure_union hdisj measurableSet_Ioc]
        congr 1
        exact (Set.Iic_union_Ioc_eq_Iic hxb).symm
      rw [hdiff, ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ν _),
        sub_add_cancel_left, abs_neg, abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono hsub2)
  exact lt_of_le_of_lt h_le hx

private lemma partition_Ioc_eq {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 0 < n) :
    (⋃ j ∈ Finset.range n, Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ))) =
      Set.Ioc 0 T := by
  ext s
  simp only [Set.mem_iUnion, Finset.mem_range, exists_prop, Set.mem_Ioc]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  constructor
  · rintro ⟨j, hj, h1, h2⟩
    have hj0 : (0 : ℝ) ≤ (j : ℝ) * T / (n : ℝ) := by positivity
    have hj1 : ((j + 1 : ℕ) : ℝ) * T / (n : ℝ) ≤ T := by
      have hjle : ((j + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hj
      rw [div_le_iff₀ hn_pos]
      nlinarith
    exact ⟨lt_of_le_of_lt hj0 h1, le_trans h2 hj1⟩
  · rintro ⟨hs0, hsT⟩
    have hpos : 0 < ⌈s * (n : ℝ) / T⌉₊ := by
      rw [Nat.ceil_pos]
      positivity
    have hceil : ⌈s * (n : ℝ) / T⌉₊ ≤ n := by
      rw [Nat.ceil_le, div_le_iff₀ hT]
      nlinarith
    refine ⟨⌈s * (n : ℝ) / T⌉₊ - 1, by omega, ?_, ?_⟩
    · have h1 : ((⌈s * (n : ℝ) / T⌉₊ - 1 : ℕ) : ℝ) < s * (n : ℝ) / T := by
        by_contra h
        push Not at h
        have hle := Nat.ceil_le.mpr h
        omega
      rw [div_lt_iff₀ hn_pos]
      rw [lt_div_iff₀ hT] at h1
      linarith
    · have h2 : s * (n : ℝ) / T ≤ (⌈s * (n : ℝ) / T⌉₊ : ℝ) := Nat.le_ceil _
      have hcast : ((⌈s * (n : ℝ) / T⌉₊ - 1 + 1 : ℕ) : ℝ) = (⌈s * (n : ℝ) / T⌉₊ : ℝ) := by
        congr 1; omega
      rw [hcast, le_div_iff₀ hn_pos]
      rw [div_le_iff₀ hT] at h2
      linarith

private lemma pairwiseDisjoint_Ioc_partition (T : ℝ) (n : ℕ) :
    Set.PairwiseDisjoint (Finset.range n : Set ℕ)
      (fun j => Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ))) := by
  intro i _ j _ hij
  rw [Function.onFun, Set.disjoint_left]
  intro s hsi hsj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hle : ((i + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hlt
    rcases eq_or_lt_of_le (Nat.zero_le n) with hn0 | hn_pos
    · simp [← hn0] at hsi hsj
    · rcases le_total 0 T with hT | hT
      · have : ((i + 1 : ℕ) : ℝ) * T / (n : ℝ) ≤ (j : ℝ) * T / (n : ℝ) := by gcongr
        linarith [hsi.2, hsj.1]
      · have : ((i + 1 : ℕ) : ℝ) * T / (n : ℝ) ≤ (i : ℝ) * T / (n : ℝ) := by
          push_cast
          exact div_le_div_of_nonneg_right (by nlinarith) (Nat.cast_nonneg n)
        linarith [hsi.1, hsi.2]
  · have hle : ((j + 1 : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast hgt
    rcases eq_or_lt_of_le (Nat.zero_le n) with hn0 | hn_pos
    · simp [← hn0] at hsi hsj
    · rcases le_total 0 T with hT | hT
      · have : ((j + 1 : ℕ) : ℝ) * T / (n : ℝ) ≤ (i : ℝ) * T / (n : ℝ) := by gcongr
        linarith [hsj.2, hsi.1]
      · have : ((j + 1 : ℕ) : ℝ) * T / (n : ℝ) ≤ (j : ℝ) * T / (n : ℝ) := by
          push_cast
          exact div_le_div_of_nonneg_right (by nlinarith) (Nat.cast_nonneg n)
        linarith [hsj.1, hsj.2]

private lemma sum_measure_Ioc_partition (ν : Measure ℝ) [IsFiniteMeasure ν] {T : ℝ} (hT : 0 < T)
    {n : ℕ} (hn : 0 < n) :
    ∑ j ∈ Finset.range n,
      (ν (Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ)))).toReal =
      (ν (Set.Ioc 0 T)).toReal := by
  have hm : ∀ j ∈ Finset.range n,
      MeasurableSet (Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ))) :=
    fun _ _ => measurableSet_Ioc
  have hdisj : (Finset.range n : Set ℕ).PairwiseDisjoint
      (fun j => Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ))) :=
    pairwiseDisjoint_Ioc_partition T n
  have hmeas := measure_biUnion_finset (μ := ν) hdisj hm
  rw [partition_Ioc_eq hT hn] at hmeas
  rw [hmeas, ENNReal.toReal_sum (fun _ _ => measure_ne_top ν _)]

private lemma tendsto_sum_sq_measure_Ioc (ν : Measure ℝ) [IsFiniteMeasure ν]
    [NullSingletonClass ν] {T : ℝ} (hT : 0 < T) :
    Filter.Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n,
      ((ν (Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ)))).toReal) ^ 2)
      Filter.atTop (nhds 0) := by
  let f : ℝ → ℝ := fun x => (ν (Set.Iic x)).toReal
  have hf_cont : Continuous f := continuous_measure_Iic_toReal ν
  have hf_uc : UniformContinuousOn f (Set.Icc 0 T) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf_cont.continuousOn
  rw [Metric.tendsto_atTop]
  intro ε hε
  let V := (ν (Set.Ioc 0 T)).toReal
  have hV_nonneg : 0 ≤ V := ENNReal.toReal_nonneg
  have hε' : 0 < ε / (V + 1) := by positivity
  rw [Metric.uniformContinuousOn_iff] at hf_uc
  obtain ⟨δ, hδ, hδ_uc⟩ := hf_uc (ε / (V + 1)) hε'
  obtain ⟨N, hN⟩ := exists_nat_gt (T / δ)
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right N 1) hn)
  have hN_le : N ≤ n := le_trans (le_max_left N 1) hn
  have hstep_lt : T / (n : ℝ) < δ := by
    have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    have hN_lt : T / δ < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hN_le)
    rw [div_lt_iff₀ hn_real]
    rw [div_lt_iff₀ hδ] at hN_lt
    linarith
  have h_sum_eq : ∑ j ∈ Finset.range n,
      (ν (Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ)))).toReal = V :=
    sum_measure_Ioc_partition ν hT hn_pos
  have h_each_lt : ∀ j ∈ Finset.range n,
      (ν (Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ)))).toReal <
        ε / (V + 1) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    let a := (j : ℝ) * T / (n : ℝ)
    let b := ((j + 1 : ℕ) : ℝ) * T / (n : ℝ)
    have ha0 : 0 ≤ a := by positivity
    have hab : a ≤ b := by
      dsimp [a, b]
      have : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by norm_cast; omega
      gcongr
    have hbT : b ≤ T := by
      dsimp [b]
      have : ((j + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hj
      rw [div_le_iff₀ hn_real]
      nlinarith
    have ha_mem : a ∈ Set.Icc 0 T := ⟨ha0, le_trans hab hbT⟩
    have hb_mem : b ∈ Set.Icc 0 T := ⟨le_trans ha0 hab, hbT⟩
    have hdist : dist b a < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hab)]
      have hba : b - a = T / (n : ℝ) := by
        dsimp [a, b]
        push_cast
        ring
      rw [hba]
      exact hstep_lt
    have hdiff_f : (ν (Set.Ioc a b)).toReal = f b - f a := by
      have hdisj : Disjoint (Set.Iic a) (Set.Ioc a b) :=
        Set.disjoint_left.mpr fun y h1 h2 => not_le_of_gt h2.1 h1
      have hunion : ν (Set.Iic b) = ν (Set.Iic a) + ν (Set.Ioc a b) := by
        rw [← measure_union hdisj measurableSet_Ioc]
        congr 1
        exact (Set.Iic_union_Ioc_eq_Iic hab).symm
      dsimp [f]
      rw [hunion, ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ν _),
        add_sub_cancel_left]
    rw [hdiff_f]
    have huc := hδ_uc b hb_mem a ha_mem hdist
    rw [Real.dist_eq] at huc
    exact lt_of_le_of_lt (le_abs_self _) huc
  have h_sum_nonneg : 0 ≤ ∑ j ∈ Finset.range n,
      ((ν (Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ)))).toReal) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h_sum_nonneg]
  calc
    ∑ j ∈ Finset.range n,
        ((ν (Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ)))).toReal) ^ 2
      ≤ ∑ j ∈ Finset.range n,
          (ε / (V + 1)) *
            (ν (Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ)))).toReal := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_right (le_of_lt (h_each_lt j hj)) ENNReal.toReal_nonneg
    _ = (ε / (V + 1)) * V := by rw [← Finset.mul_sum, h_sum_eq]
    _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith

private lemma partition_Ioc_sum_integral {ν : Measure ℝ} [IsFiniteMeasure ν] {K : ℝ → ℝ}
    (hK_meas : Measurable K) {C : ℝ} (hK_bound : ∀ s, |K s| ≤ C) {T : ℝ} (hT : 0 < T)
    {n : ℕ} (hn : 0 < n) :
    ∫ s in Set.Ioc 0 T, K s ∂ν =
      ∑ j ∈ Finset.range n,
        ∫ s in Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ)), K s ∂ν := by
  have hK_int : Integrable K ν :=
    Integrable.of_bound hK_meas.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun s => by simpa [Real.norm_eq_abs] using hK_bound s)
  have h := integral_biUnion_finset (Finset.range n)
    (fun _ _ => measurableSet_Ioc) (pairwiseDisjoint_Ioc_partition T n)
    (fun j _ => hK_int.integrableOn)
  rw [partition_Ioc_eq hT hn] at h
  exact h

private lemma abs_integral_Ioc_le {ν : Measure ℝ} [IsFiniteMeasure ν] {K : ℝ → ℝ}
    (hK_meas : Measurable K) {C : ℝ} (hK_bound : ∀ s, |K s| ≤ C) {a b : ℝ} :
    |∫ s in Set.Ioc a b, K s ∂ν| ≤ C * (ν (Set.Ioc a b)).toReal := by
  have hK_int : IntegrableOn K (Set.Ioc a b) ν :=
    (Integrable.of_bound hK_meas.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun s => by simpa [Real.norm_eq_abs] using hK_bound s)).integrableOn
  calc
    |∫ s in Set.Ioc a b, K s ∂ν|
      = ‖∫ s in Set.Ioc a b, K s ∂ν‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ s in Set.Ioc a b, ‖K s‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ _ in Set.Ioc a b, C ∂ν := by
        refine setIntegral_mono_on hK_int.norm integrableOn_const measurableSet_Ioc ?_
        intro s _
        simpa [Real.norm_eq_abs] using hK_bound s
    _ = C * (ν (Set.Ioc a b)).toReal := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]

private lemma sum_sq_integral_Ioc_diff_le {ν₁ ν₂ : Measure ℝ} [IsFiniteMeasure ν₁]
    [IsFiniteMeasure ν₂] {K : ℝ → ℝ} (hK_meas : Measurable K) {C : ℝ} (hK_bound : ∀ s, |K s| ≤ C)
    (T : ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n,
      ((∫ s in Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ)), K s ∂ν₁) -
       (∫ s in Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ)), K s ∂ν₂)) ^ 2 ≤
      C ^ 2 * ∑ j ∈ Finset.range n,
        ((ν₁ + ν₂) (Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ)))).toReal ^ 2 := by
  calc
    ∑ j ∈ Finset.range n,
        ((∫ s in Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ)), K s ∂ν₁) -
         (∫ s in Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ)), K s ∂ν₂)) ^ 2
      ≤ ∑ j ∈ Finset.range n,
          (C * ((ν₁ + ν₂) (Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ)))).toReal) ^ 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hp := abs_integral_Ioc_le (ν := ν₁) hK_meas hK_bound
          (a := (j : ℝ) * T / (n : ℝ)) (b := ((j + 1 : ℕ) : ℝ) * T / (n : ℝ))
        have hq := abs_integral_Ioc_le (ν := ν₂) hK_meas hK_bound
          (a := (j : ℝ) * T / (n : ℝ)) (b := ((j + 1 : ℕ) : ℝ) * T / (n : ℝ))
        have hadd : ((ν₁ + ν₂) (Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ)))).toReal =
            (ν₁ (Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ)))).toReal +
            (ν₂ (Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ)))).toReal := by
          simp only [Measure.add_apply]
          exact ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)
        have h_abs :
            |(∫ s in Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ)), K s ∂ν₁) -
             (∫ s in Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ)), K s ∂ν₂)| ≤
              C * ((ν₁ + ν₂) (Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ)))).toReal := by
          have h_tri := abs_sub
            (∫ s in Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ)), K s ∂ν₁)
            (∫ s in Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ)), K s ∂ν₂)
          rw [hadd]
          linarith
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h_abs 2
    _ = C ^ 2 * ∑ j ∈ Finset.range n,
          ((ν₁ + ν₂) (Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ)))).toReal ^ 2 := by
        simp_rw [mul_pow, ← Finset.mul_sum]

private lemma integral_mul_sub_condExp_eq_zero {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (hm : m ≤ mΩ) {μ : Measure Ω} [IsFiniteMeasure μ]
    {f g : Ω → ℝ} (hg_meas : StronglyMeasurable[m] g) (hg_lp : MemLp g 2 μ)
    (hf_lp : MemLp f 2 μ) :
    ∫ ω, g ω * (f ω - condExp m μ f ω) ∂μ = 0 := by
  have hf_int : Integrable f μ := hf_lp.integrable one_le_two
  have hce_lp : MemLp (condExp m μ f) 2 μ := hf_lp.condExp one_le_two
  have hgf_int : Integrable (fun ω => g ω * f ω) μ := by
    simpa [Pi.mul_def] using hg_lp.integrable_mul hf_lp
  have hgce_int : Integrable (fun ω => g ω * condExp m μ f ω) μ := by
    simpa [Pi.mul_def] using hg_lp.integrable_mul hce_lp
  have h_pull : condExp m μ (fun ω => g ω * f ω) =ᵐ[μ] fun ω => g ω * condExp m μ f ω :=
    condExp_mul_of_stronglyMeasurable_left hg_meas hgf_int hf_int
  have h_int_ce : ∫ ω, condExp m μ (fun ω => g ω * f ω) ω ∂μ = ∫ ω, g ω * f ω ∂μ :=
    integral_condExp hm
  have h_eq : ∫ ω, g ω * condExp m μ f ω ∂μ = ∫ ω, g ω * f ω ∂μ := by
    rw [← integral_congr_ae h_pull]
    exact h_int_ce
  simp only [mul_sub]
  rw [integral_sub hgf_int hgce_int, h_eq, sub_self]

private lemma integral_sq_sub_condExp_le {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (hm : m ≤ mΩ) {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hf_lp : MemLp f 2 μ) :
    ∫ ω, (f ω - condExp m μ f ω) ^ 2 ∂μ ≤ ∫ ω, f ω ^ 2 ∂μ := by
  let e : Ω → ℝ := condExp m μ f
  let z : Ω → ℝ := fun ω => f ω - e ω
  have he_lp : MemLp e 2 μ := hf_lp.condExp one_le_two
  have hz_lp : MemLp z 2 μ := hf_lp.sub he_lp
  have hz_sq_int : Integrable (fun ω => z ω ^ 2) μ := by
    simpa [Pi.mul_def, sq] using hz_lp.integrable_mul hz_lp
  have he_sq_int : Integrable (fun ω => e ω ^ 2) μ := by
    simpa [Pi.mul_def, sq] using he_lp.integrable_mul he_lp
  have hez_int : Integrable (fun ω => 2 * (e ω * z ω)) μ := by
    simpa [Pi.mul_def] using (he_lp.integrable_mul hz_lp).const_mul 2
  have h_expand : ∀ ω, f ω ^ 2 = z ω ^ 2 + 2 * (e ω * z ω) + e ω ^ 2 := by
    intro ω; dsimp [z]; ring
  have h12 : Integrable (fun ω => z ω ^ 2 + 2 * (e ω * z ω)) μ := by
    simpa [Pi.add_def] using hz_sq_int.add hez_int
  have h_int_eq : ∫ ω, f ω ^ 2 ∂μ =
      ∫ ω, z ω ^ 2 ∂μ + 2 * ∫ ω, e ω * z ω ∂μ + ∫ ω, e ω ^ 2 ∂μ := by
    simp_rw [h_expand]
    rw [integral_add h12 he_sq_int, integral_add hz_sq_int hez_int, integral_const_mul]
  have he_meas : StronglyMeasurable[m] e := stronglyMeasurable_condExp
  have h_orth : ∫ ω, e ω * z ω ∂μ = 0 :=
    integral_mul_sub_condExp_eq_zero m hm he_meas he_lp hf_lp
  have h_nonneg : 0 ≤ ∫ ω, e ω ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  dsimp [z, e] at h_int_eq h_nonneg ⊢
  linarith

private lemma sum_sq_integral_sub_condExp_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {n : ℕ} {m : ℕ → MeasurableSpace Ω}
    (hm_le : ∀ j < n, m j ≤ mΩ) {Δ : ℕ → Ω → ℝ} (hΔ_lp : ∀ j < n, MemLp (Δ j) 2 μ)
    (hΔ_meas : ∀ i j, i < j → j < n →
      StronglyMeasurable[m j] (fun ω => Δ i ω - condExp (m i) μ (Δ i) ω)) :
    ∫ ω, (∑ j ∈ Finset.range n, (Δ j ω - condExp (m j) μ (Δ j) ω)) ^ 2 ∂μ ≤
      ∫ ω, (∑ j ∈ Finset.range n, (Δ j ω) ^ 2) ∂μ := by
  let Z : ℕ → Ω → ℝ := fun j ω => Δ j ω - condExp (m j) μ (Δ j) ω
  have hZ_lp : ∀ j ∈ Finset.range n, MemLp (Z j) 2 μ := by
    intro j hj
    rw [Finset.mem_range] at hj
    exact (hΔ_lp j hj).sub ((hΔ_lp j hj).condExp one_le_two)
  have hZ_mul_int : ∀ i ∈ Finset.range n, ∀ j ∈ Finset.range n,
      Integrable (fun ω => Z i ω * Z j ω) μ := by
    intro i hi j hj
    simpa [Pi.mul_def] using (hZ_lp i hi).integrable_mul (hZ_lp j hj)
  have h_orth : ∀ i ∈ Finset.range n, ∀ j ∈ Finset.range n, i ≠ j →
      ∫ ω, Z i ω * Z j ω ∂μ = 0 := by
    intro i hi j hj hij
    rw [Finset.mem_range] at hi hj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact integral_mul_sub_condExp_eq_zero (m j) (hm_le j hj) (hΔ_meas i j hlt hj)
        ((hΔ_lp i hi).sub ((hΔ_lp i hi).condExp one_le_two)) (hΔ_lp j hj)
    · have := integral_mul_sub_condExp_eq_zero (m i) (hm_le i hi) (hΔ_meas j i hgt hi)
        ((hΔ_lp j hj).sub ((hΔ_lp j hj).condExp one_le_two)) (hΔ_lp i hi)
      simpa [mul_comm] using this
  have h_expand : ∀ ω, (∑ j ∈ Finset.range n, Z j ω) ^ 2 =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, Z i ω * Z j ω := by
    intro ω
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  have h_lhs : ∫ ω, (∑ j ∈ Finset.range n, Z j ω) ^ 2 ∂μ =
      ∑ j ∈ Finset.range n, ∫ ω, Z j ω ^ 2 ∂μ := by
    simp_rw [h_expand]
    rw [integral_finsetSum _ (fun i hi =>
      integrable_finsetSum _ (fun j hj => hZ_mul_int i hi j hj))]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [integral_finsetSum _ (fun j hj => hZ_mul_int i hi j hj)]
    rw [Finset.sum_eq_single i (fun j hj hji => h_orth i hi j hj hji.symm) (fun hni => (hni hi).elim)]
    simp [sq]
  have h_rhs : ∫ ω, (∑ j ∈ Finset.range n, Δ j ω ^ 2) ∂μ =
      ∑ j ∈ Finset.range n, ∫ ω, Δ j ω ^ 2 ∂μ := by
    refine integral_finsetSum _ (fun j hj => ?_)
    rw [Finset.mem_range] at hj
    simpa [Pi.mul_def, sq] using (hΔ_lp j hj).integrable_mul (hΔ_lp j hj)
  rw [h_lhs, h_rhs]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [Finset.mem_range] at hj
  exact integral_sq_sub_condExp_le (m j) (hm_le j hj) (hΔ_lp j hj)

end OMA.Helper

theorem OMA.solution : type_of% @OMA.S_mo_40972.main := by
  intro Ω mΩ μ hμ_prob ℱ hℱ_mono hℱ_le T hT ν_pos ν_neg hνp_fin hνn_fin hνp_na hνn_na
    K hK_meas C hK_bound h_adapt h_var_sq
  let C' : ℝ := max C 0
  have hC'_nonneg : 0 ≤ C' := le_max_right C 0
  have hK_bound' : ∀ s ω, |K s ω| ≤ C' := fun s ω => le_trans (hK_bound s ω) (le_max_left C 0)
  let t : ℕ → ℕ → ℝ := fun n j => (j : ℝ) * T / (n : ℝ)
  let Δ : ℕ → ℕ → Ω → ℝ := fun n j ω =>
    (∫ s in Set.Ioc (t n j) (t n (j + 1)), K s ω ∂(ν_pos ω)) -
    (∫ s in Set.Ioc (t n j) (t n (j + 1)), K s ω ∂(ν_neg ω))
  let V : Ω → ℝ := fun ω =>
    ((ν_pos ω) (Set.Ioc 0 T)).toReal + ((ν_neg ω) (Set.Ioc 0 T)).toReal
  have h_var_sq_bound : MeasureTheory.Integrable (fun ω => C' ^ 2 * V ω ^ 2) μ :=
    h_var_sq.const_mul (C' ^ 2)
  have h_le_ub : ∀ n : ℕ, 1 ≤ n →
      ∫ ω, ((∫ s in Set.Ioc 0 T, K s ω ∂(ν_pos ω)) -
        (∫ s in Set.Ioc 0 T, K s ω ∂(ν_neg ω)) -
        ∑ j ∈ Finset.range n,
          MeasureTheory.condExp (ℱ (t n j)) μ (Δ n j) ω) ^ 2 ∂μ ≤
      ∫ ω, (∑ j ∈ Finset.range n, Δ n j ω ^ 2) ∂μ := by
    intro n hn
    have h_part : ∀ ω,
        (∫ s in Set.Ioc 0 T, K s ω ∂(ν_pos ω)) - (∫ s in Set.Ioc 0 T, K s ω ∂(ν_neg ω)) =
          ∑ j ∈ Finset.range n, Δ n j ω := by
      intro ω
      have := hνp_fin ω
      have := hνn_fin ω
      rw [OMA.Helper.partition_Ioc_sum_integral (hK_meas ω) (fun s => hK_bound' s ω) hT hn,
        OMA.Helper.partition_Ioc_sum_integral (hK_meas ω) (fun s => hK_bound' s ω) hT hn,
        ← Finset.sum_sub_distrib]
    simp_rw [h_part, ← Finset.sum_sub_distrib]
    have hm_le : ∀ j < n, ℱ (t n j) ≤ mΩ := fun j _ => hℱ_le (t n j)
    have hΔ_lp : ∀ j < n, MeasureTheory.MemLp (Δ n j) 2 μ := by
      intro j hj
      have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have ha0 : 0 ≤ t n j := by dsimp [t]; positivity
      have hab : t n j ≤ t n (j + 1) := by
        dsimp [t]
        have : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by norm_cast; omega
        gcongr
      have hbT : t n (j + 1) ≤ T := by
        dsimp [t]
        have : ((j + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hj
        rw [div_le_iff₀ hn_real]
        nlinarith
      have h_meas_j : @Measurable Ω ℝ (ℱ (t n (j + 1))) _ (Δ n j) := h_adapt _ _ ha0 hab hbT
      have h_meas_mΩ : Measurable (Δ n j) := h_meas_j.mono (hℱ_le _) le_rfl
      have h_sq_int : MeasureTheory.Integrable (fun ω => Δ n j ω ^ 2) μ := by
        refine h_var_sq_bound.mono' (h_meas_mΩ.pow_const 2).aestronglyMeasurable ?_
        filter_upwards with ω
        have := hνp_fin ω
        have := hνn_fin ω
        have h_abs : |Δ n j ω| ≤ C' * V ω := by
          have hp := OMA.Helper.abs_integral_Ioc_le (ν := ν_pos ω) (hK_meas ω)
            (fun s => hK_bound' s ω) (a := t n j) (b := t n (j + 1))
          have hq := OMA.Helper.abs_integral_Ioc_le (ν := ν_neg ω) (hK_meas ω)
            (fun s => hK_bound' s ω) (a := t n j) (b := t n (j + 1))
          have hsub : Set.Ioc (t n j) (t n (j + 1)) ⊆ Set.Ioc 0 T :=
            Set.Ioc_subset_Ioc ha0 hbT
          have hp_le : (ν_pos ω (Set.Ioc (t n j) (t n (j + 1)))).toReal ≤
              (ν_pos ω (Set.Ioc 0 T)).toReal :=
            ENNReal.toReal_mono (MeasureTheory.measure_ne_top _ _) (MeasureTheory.measure_mono hsub)
          have hq_le : (ν_neg ω (Set.Ioc (t n j) (t n (j + 1)))).toReal ≤
              (ν_neg ω (Set.Ioc 0 T)).toReal :=
            ENNReal.toReal_mono (MeasureTheory.measure_ne_top _ _) (MeasureTheory.measure_mono hsub)
          have h_tri := abs_sub (∫ s in Set.Ioc (t n j) (t n (j + 1)), K s ω ∂(ν_pos ω))
            (∫ s in Set.Ioc (t n j) (t n (j + 1)), K s ω ∂(ν_neg ω))
          calc
            |Δ n j ω|
              ≤ |∫ s in Set.Ioc (t n j) (t n (j + 1)), K s ω ∂(ν_pos ω)| +
                |∫ s in Set.Ioc (t n j) (t n (j + 1)), K s ω ∂(ν_neg ω)| := h_tri
            _ ≤ C' * (ν_pos ω (Set.Ioc (t n j) (t n (j + 1)))).toReal +
                C' * (ν_neg ω (Set.Ioc (t n j) (t n (j + 1)))).toReal := add_le_add hp hq
            _ ≤ C' * (ν_pos ω (Set.Ioc 0 T)).toReal +
                C' * (ν_neg ω (Set.Ioc 0 T)).toReal :=
                add_le_add (mul_le_mul_of_nonneg_left hp_le hC'_nonneg)
                  (mul_le_mul_of_nonneg_left hq_le hC'_nonneg)
            _ = C' * V ω := by dsimp [V]; ring
        rw [Real.norm_eq_abs, abs_sq, ← sq_abs (Δ n j ω)]
        exact (pow_le_pow_left₀ (abs_nonneg _) h_abs 2).trans_eq (mul_pow C' (V ω) 2)
      exact (MeasureTheory.memLp_two_iff_integrable_sq h_meas_mΩ.aestronglyMeasurable).mpr h_sq_int
    have hΔ_meas : ∀ i j, i < j → j < n →
        @MeasureTheory.StronglyMeasurable Ω ℝ _ (ℱ (t n j))
          (fun ω => Δ n i ω - MeasureTheory.condExp (ℱ (t n i)) μ (Δ n i) ω) := by
      intro i j hij hj
      have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have ha0 : 0 ≤ t n i := by dsimp [t]; positivity
      have hab : t n i ≤ t n (i + 1) := by
        dsimp [t]
        have : (i : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by norm_cast; omega
        gcongr
      have hbT : t n (i + 1) ≤ T := by
        dsimp [t]
        have : ((i + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast lt_trans hij hj
        rw [div_le_iff₀ hn_real]
        nlinarith
      have h_ti1_tj : t n (i + 1) ≤ t n j := by
        dsimp [t]
        have : ((i + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
        gcongr
      have h_ti_tj : t n i ≤ t n j := le_trans hab h_ti1_tj
      have h1 : @MeasureTheory.StronglyMeasurable Ω ℝ _ (ℱ (t n j)) (Δ n i) :=
        ((h_adapt _ _ ha0 hab hbT).stronglyMeasurable).mono (hℱ_mono h_ti1_tj)
      have h2 : @MeasureTheory.StronglyMeasurable Ω ℝ _ (ℱ (t n j))
          (MeasureTheory.condExp (ℱ (t n i)) μ (Δ n i)) :=
        MeasureTheory.stronglyMeasurable_condExp.mono (hℱ_mono h_ti_tj)
      exact h1.sub h2
    exact OMA.Helper.sum_sq_integral_sub_condExp_le hm_le hΔ_lp hΔ_meas
  have h_tendsto_ub : Filter.Tendsto
      (fun n : ℕ => ∫ ω, (∑ j ∈ Finset.range n, Δ n j ω ^ 2) ∂μ)
      Filter.atTop (nhds 0) := by
    have h_dom := MeasureTheory.tendsto_integral_of_dominated_convergence
      (F := fun n ω => ∑ j ∈ Finset.range n, Δ n j ω ^ 2)
      (f := fun _ => (0 : ℝ))
      (fun ω => C' ^ 2 * V ω ^ 2)
      ?_ h_var_sq_bound ?_ ?_
    · simpa using h_dom
    · intro n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [MeasureTheory.aestronglyMeasurable_const]
      · refine Finset.aestronglyMeasurable_fun_sum _ fun j hj => ?_
        rw [Finset.mem_range] at hj
        have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have ha0 : 0 ≤ t n j := by dsimp [t]; positivity
        have hab : t n j ≤ t n (j + 1) := by
          dsimp [t]
          have : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by norm_cast; omega
          gcongr
        have hbT : t n (j + 1) ≤ T := by
          dsimp [t]
          have : ((j + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hj
          rw [div_le_iff₀ hn_real]
          nlinarith
        exact ((h_adapt _ _ ha0 hab hbT).mono (hℱ_le _) le_rfl |>.pow_const 2).aestronglyMeasurable
    · intro n
      filter_upwards with ω
      have := hνp_fin ω
      have := hνn_fin ω
      have h_nonneg : 0 ≤ ∑ j ∈ Finset.range n, Δ n j ω ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg h_nonneg]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp; positivity
      · let ν : MeasureTheory.Measure ℝ := ν_pos ω + ν_neg ω
        have : MeasureTheory.IsFiniteMeasure ν := inferInstance
        calc
          ∑ j ∈ Finset.range n, Δ n j ω ^ 2
            ≤ C' ^ 2 * ∑ j ∈ Finset.range n,
                (ν (Set.Ioc (t n j) (t n (j + 1)))).toReal ^ 2 :=
              OMA.Helper.sum_sq_integral_Ioc_diff_le (hK_meas ω) (fun s => hK_bound' s ω) T n
          _ ≤ C' ^ 2 * (∑ j ∈ Finset.range n,
                (ν (Set.Ioc (t n j) (t n (j + 1)))).toReal) ^ 2 := by
              gcongr
              exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)
          _ = C' ^ 2 * V ω ^ 2 := by
              rw [OMA.Helper.sum_measure_Ioc_partition ν hT hn]
              have hV_eq : (ν (Set.Ioc 0 T)).toReal = V ω := by
                simp only [ν, MeasureTheory.Measure.add_apply]
                exact ENNReal.toReal_add (MeasureTheory.measure_ne_top _ _)
                  (MeasureTheory.measure_ne_top _ _)
              rw [hV_eq]
    · filter_upwards with ω
      have := hνp_fin ω
      have := hνn_fin ω
      let ν : MeasureTheory.Measure ℝ := ν_pos ω + ν_neg ω
      have : MeasureTheory.IsFiniteMeasure ν := inferInstance
      have : MeasureTheory.NullSingletonClass ν := ⟨fun x => by
        simp [ν, MeasureTheory.measure_singleton]⟩
      have h_lim : Filter.Tendsto (fun n : ℕ =>
          C' ^ 2 * ∑ j ∈ Finset.range n, (ν (Set.Ioc (t n j) (t n (j + 1)))).toReal ^ 2)
          Filter.atTop (nhds 0) := by
        simpa [t] using (OMA.Helper.tendsto_sum_sq_measure_Ioc ν hT).const_mul (C' ^ 2)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_lim ?_ ?_
      · intro n
        exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      · intro n
        exact OMA.Helper.sum_sq_integral_Ioc_diff_le (hK_meas ω) (fun s => hK_bound' s ω) T n
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_tendsto_ub ?_ ?_
  · filter_upwards with n
    exact MeasureTheory.integral_nonneg fun _ => sq_nonneg _
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact h_le_ub n hn
