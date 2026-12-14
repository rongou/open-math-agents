import FormalConjectures.Wikipedia.MontgomeryPairCorrelationConjecture

-- Credit: @UCHAkerman

namespace OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_variants_general_interval_R1

open Filter MontgomeryPairCorrelationConjecture
open scoped Classical

private theorem kernel_continuous : Continuous guePairKernel := by
  unfold guePairKernel
  fun_prop

private theorem kernel_integral_add (a b c : ℝ) :
    (∫ u in a..b, guePairKernel u) + (∫ u in b..c, guePairKernel u) =
      ∫ u in a..c, guePairKernel u :=
  intervalIntegral.integral_add_adjacent_intervals
    (kernel_continuous.intervalIntegrable a b) (kernel_continuous.intervalIntegrable b c)

private theorem kernel_integral_le_length {a b : ℝ} (hab : a ≤ b) :
    (∫ u in a..b, guePairKernel u) ≤ b - a := by
  calc
    (∫ u in a..b, guePairKernel u) ≤ ∫ _ in a..b, (1 : ℝ) :=
      intervalIntegral.integral_mono_on hab (kernel_continuous.intervalIntegrable a b)
        (continuous_const.intervalIntegrable a b)
        (fun x _ ↦ (guePairKernel_even_and_mem_Icc x).2.2)
    _ = b - a := by simp

private theorem kernel_integral_reflect (a b : ℝ) :
    (∫ u in -b..(-a), guePairKernel u) = ∫ u in a..b, guePairKernel u := by
  rw [← intervalIntegral.integral_comp_neg]
  simp only [(guePairKernel_even_and_mem_Icc _).1]

private theorem normalizer_pos {T : ℝ} (hT : 1 < T) : 0 < (T / (2 * Real.pi)) * Real.log T :=
  mul_pos (div_pos (by linarith) (mul_pos (by norm_num) Real.pi_pos)) (Real.log_pos hT)

/-- Adjacent closed windows count their common endpoint twice.
Separated windows count disjoint sets of ordered pairs. -/
def H1 : Prop :=
  (∀ (T a b c : ℝ), 1 < T → a ≤ b → b ≤ c →
    zetaPairCorrelationCount T a b + zetaPairCorrelationCount T b c = zetaPairCorrelationCount T a c + zetaPairCorrelationCount T b b) ∧
  (∀ (T a b c d : ℝ), 1 < T → a ≤ b → b < c → c ≤ d →
    zetaPairCorrelationCount T a b + zetaPairCorrelationCount T c d ≤ zetaPairCorrelationCount T a d)

/-- Swapping the two ordinates preserves multiplicity and negates their spacing. -/
def H2 : Prop :=
  ∀ (T a b : ℝ), 1 < T → a ≤ b → zetaPairCorrelationCount T a b = zetaPairCorrelationCount T (-b) (-a)

/-- The cumulative pair count on a positive window anchored at zero. -/
def H3 : Prop :=
  RiemannHypothesis → ∀ b : ℝ, 0 < b →
    Tendsto (fun T : ℝ ↦ (zetaPairCorrelationCount T 0 b : ℝ) / ((T / (2 * Real.pi)) * Real.log T)) atTop
      (nhds ((∫ u in 0..b, guePairKernel u) + 1))

/-- The normalized sum of squared zero multiplicities tends to one. -/
def H4 : Prop :=
  RiemannHypothesis → Tendsto (fun T : ℝ ↦ (zetaPairCorrelationCount T 0 0 : ℝ) / ((T / (2 * Real.pi)) * Real.log T)) atTop (nhds 1)

theorem main : H1 → H2 → H3 → H4 → type_of% @MontgomeryPairCorrelationConjecture.montgomery_pair_correlation_conjecture.variants.general_interval := by
  rintro ⟨hAdjacent, hSeparated⟩ hReflect hCumulative hDiagonal hRH α β hαβ
  let denom (T : ℝ) := (T / (2 * Real.pi)) * Real.log T
  let count (T a b : ℝ) := (zetaPairCorrelationCount T a b : ℝ) / denom T
  change Tendsto (fun T ↦ count T α β) atTop _
  have hLarge : ∀ᶠ T : ℝ in atTop, 1 < T := eventually_gt_atTop 1
  have hAnchor (b : ℝ) (hb : 0 ≤ b) :
      Tendsto (fun T : ℝ ↦ count T 0 b) atTop
        (nhds ((∫ u in 0..b, guePairKernel u) + 1)) := by
    rcases hb.eq_or_lt with rfl | hb
    · simpa using hDiagonal hRH
    · exact hCumulative hRH b hb
  have hJoin {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
      ∀ᶠ T : ℝ in atTop, count T a b + count T b c = count T a c + count T b b := by
    filter_upwards [hLarge] with T hT
    simpa only [Nat.cast_add, add_div] using
      congrArg (fun n : ℕ ↦ (n : ℝ) / denom T) (hAdjacent T a b c hT hab hbc)
  have hPositive {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
      Tendsto (fun T : ℝ ↦ count T a b) atTop (nhds (∫ u in a..b, guePairKernel u)) := by
    have hDifference {c : ℝ} (hc : 0 ≤ c) :
        Tendsto (fun T : ℝ ↦ count T 0 b - count T 0 c) atTop
          (nhds (∫ u in c..b, guePairKernel u)) := by
      convert (hAnchor b (ha.le.trans hab)).sub (hAnchor c hc) using 1
      rw [← kernel_integral_add 0 c b]
      ring
    refine tendsto_order.2 ⟨?_, ?_⟩
    · intro l hl
      filter_upwards [(hDifference ha.le).eventually_const_lt hl, hJoin ha.le hab, hLarge]
        with T hLower hPartition hT
      have hNonneg : 0 ≤ count T a a := div_nonneg (Nat.cast_nonneg _) (normalizer_pos hT).le
      linarith
    · intro r hr
      let δ := min (a / 2) ((r - (∫ u in a..b, guePairKernel u)) / 2)
      have hδ : 0 < δ := lt_min (by linarith) (by linarith)
      let c := a - δ
      have hc : 0 ≤ c := by
        dsimp [c, δ]
        linarith [min_le_left (a / 2) ((r - (∫ u in a..b, guePairKernel u)) / 2)]
      have hca : c < a := by dsimp [c]; linarith
      have hInt : (∫ u in c..b, guePairKernel u) < r := by
        rw [← kernel_integral_add c a b]
        have hBound := kernel_integral_le_length hca.le
        have hδle : δ ≤ (r - (∫ u in a..b, guePairKernel u)) / 2 := min_le_right _ _
        dsimp [c] at hBound
        linarith
      filter_upwards [(hDifference hc).eventually_lt_const hInt, hLarge] with T hUpper hT
      have hCount : (zetaPairCorrelationCount T 0 c : ℝ) + (zetaPairCorrelationCount T a b : ℝ) ≤ (zetaPairCorrelationCount T 0 b : ℝ) := by
        exact_mod_cast hSeparated T 0 c a b hT hc hca hab
      have hNormalized := div_le_div_of_nonneg_right hCount (normalizer_pos hT).le
      rw [add_div] at hNormalized
      linarith
  have hLeft {a : ℝ} (ha : a ≤ 0) :
      Tendsto (fun T ↦ count T a 0) atTop
        (nhds ((∫ u in a..0, guePairKernel u) + 1)) := by
    have h := hAnchor (-a) (neg_nonneg.mpr ha)
    have hIntegral : (∫ u in 0..(-a), guePairKernel u) = ∫ u in a..0, guePairKernel u := by
      simpa only [neg_zero] using kernel_integral_reflect a 0
    rw [hIntegral] at h
    apply h.congr'
    filter_upwards [hLarge] with T hT
    simpa only [neg_zero] using
      congrArg (fun n : ℕ ↦ (n : ℝ) / denom T) (hReflect T a 0 hT ha).symm
  rcases lt_trichotomy 0 α with hα | rfl | hα
  · simpa only [if_neg (fun h : (0 : ℝ) ∈ Set.Icc α β ↦ (not_le_of_gt hα) h.1), add_zero]
      using hPositive hα hαβ
  · simpa only [if_pos (show (0 : ℝ) ∈ Set.Icc 0 β from ⟨le_rfl, hαβ⟩)]
      using hAnchor β hαβ
  · rcases lt_trichotomy β 0 with hβ | rfl | hβ
    · have h := hPositive (a := -β) (b := -α) (by linarith) (neg_le_neg hαβ)
      rw [kernel_integral_reflect α β] at h
      have hEq : (fun T : ℝ ↦ count T (-β) (-α)) =ᶠ[atTop] fun T : ℝ ↦ count T (α) (β) := by
        filter_upwards [hLarge] with T hT
        exact congrArg (fun n : ℕ ↦ (n : ℝ) / denom T) (hReflect T α β hT hαβ).symm
      simpa only [if_neg (fun h : (0 : ℝ) ∈ Set.Icc α β ↦ (not_le_of_gt hβ) h.2), add_zero]
        using h.congr' hEq
    · simpa only [if_pos (show (0 : ℝ) ∈ Set.Icc α 0 from ⟨hα.le, le_rfl⟩)]
        using hLeft hα.le
    · have h := ((hLeft hα.le).add (hAnchor β hβ.le)).sub (hDiagonal hRH)
      have hEq :
          (fun T : ℝ ↦ count T (α) 0 + count T 0 (β) - count T 0 0) =ᶠ[atTop]
            fun T : ℝ ↦ count T (α) (β) := by
        filter_upwards [hJoin hα.le hβ.le] with T hPartition
        linarith
      have hLimit :
          ((∫ u in α..0, guePairKernel u) + 1) + ((∫ u in 0..β, guePairKernel u) + 1) - 1 =
            (∫ u in α..β, guePairKernel u) + 1 := by
        rw [← kernel_integral_add α 0 β]
        ring
      rw [hLimit] at h
      simpa only [if_pos (show (0 : ℝ) ∈ Set.Icc α β from ⟨hα.le, hβ.le⟩)]
        using h.congr' hEq

end OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_variants_general_interval_R1
