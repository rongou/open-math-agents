import OMAStatements.S_mo_383481

/-! A weak-limit reduction for the distribution of prime multiplicative orders. -/

-- Credit: @perturbedmuffin
namespace OMA.R_mo_383481_R1

open Filter Finset MeasureTheory Set
open scoped Topology ENNReal

/-- The empirical order exponents have a common limit against bounded continuous
tests. Assign exponent one to the prime 2, which has no multiplicative order. -/
def H1 : Prop := ∃ μ : ProbabilityMeasure ℝ, ∀ f : BoundedContinuousFunction ℝ ℝ,
  Tendsto (fun x : ℕ =>
    (∑ p ∈ (max x 2).primesLE,
      f (if p = 2 then 1 else Real.log (orderOf (2 : ZMod p) : ℝ) / Real.log p)) /
      ((max x 2).primeCounting : ℝ)) atTop (𝓝 (∫ a, f a ∂(μ : Measure ℝ)))

/-- The clipped mean order exponent stays bounded away from one. -/
def H2 : Prop := ∃ η : ℝ, 0 < η ∧ ∀ᶠ x : ℕ in atTop,
  (∑ p ∈ (max x 2).primesLE,
    max 0 (min 1 (if p = 2 then 1 else Real.log (orderOf (2 : ZMod p) : ℝ) / Real.log p))) /
    ((max x 2).primeCounting : ℝ) ≤ 1 - η

theorem empirical_exists (x : ℕ) : ∃ ν : ProbabilityMeasure ℝ,
    (ν : Measure ℝ) =
      ((max x 2).primeCounting : ℝ≥0∞)⁻¹ •
        ∑ p ∈ (max x 2).primesLE, Measure.dirac ((if p = 2 then (1 : ℝ) else Real.log (orderOf (2 : ZMod p) : ℝ) / Real.log p)) := by
  have hmem : 2 ∈ (max x 2).primesLE :=
    Nat.mem_primesLE.mpr ⟨le_max_right _ _, Nat.prime_two⟩
  have hpos : 0 < (max x 2).primeCounting := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact card_pos.mpr ⟨2, hmem⟩
  refine ⟨⟨_, ⟨?_⟩⟩, rfl⟩
  simp only [Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), sum_const, nsmul_eq_mul,
    mul_one, Nat.primesLE_card_eq_primeCounting]
  exact ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top _)

theorem integral_empirical {ν : ProbabilityMeasure ℝ} {x : ℕ}
    (hν : (ν : Measure ℝ) =
      ((max x 2).primeCounting : ℝ≥0∞)⁻¹ •
        ∑ p ∈ (max x 2).primesLE, Measure.dirac ((if p = 2 then (1 : ℝ) else Real.log (orderOf (2 : ZMod p) : ℝ) / Real.log p))) (f : BoundedContinuousFunction ℝ ℝ) :
    (∫ a, f a ∂(ν : Measure ℝ)) =
      (∑ p ∈ (max x 2).primesLE, f ((if p = 2 then (1 : ℝ) else Real.log (orderOf (2 : ZMod p) : ℝ) / Real.log p))) / ((max x 2).primeCounting : ℝ) := by
  rw [hν, integral_smul_measure, integral_finsetSum_measure]
  · simp [integral_dirac, ENNReal.toReal_inv, div_eq_mul_inv, mul_comm]
  · intro p hp
    exact integrable_dirac (by simp)

theorem order_le_iff_exponent_le {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (ε : ℝ) :
    (if p = 2 then (1 : ℝ) else Real.log (orderOf (2 : ZMod p) : ℝ) / Real.log p) ≤ ε ↔
      (orderOf (2 : ZMod p) : ℝ) ≤ (p : ℝ)^ε := by
  let : Fact p.Prime := ⟨hp⟩
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hpd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0 < 2) hpd
    omega
  have ho : 0 < orderOf (2 : ZMod p) := by
    exact Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one htwo))
      (by omega : 0 < p-1)
  have hp' : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  simp only [if_neg (show p ≠ 2 by omega)]
  rw [div_le_iff₀ (Real.log_pos hp'), ← Real.log_rpow (by positivity),
    Real.log_le_log_iff (by positivity) (by positivity)]

theorem count_measure {ν : ProbabilityMeasure ℝ} {x : ℕ} (hx : 2 ≤ x)
    (hν : (ν : Measure ℝ) =
      ((max x 2).primeCounting : ℝ≥0∞)⁻¹ •
        ∑ p ∈ (max x 2).primesLE, Measure.dirac ((if p = 2 then (1 : ℝ) else Real.log (orderOf (2 : ZMod p) : ℝ) / Real.log p)))
    {ε : ℝ} (hε : ε < 1) :
    ((ν : Measure ℝ) (Iic ε)).toReal =
      (OMA.S_mo_383481.smallOrderCount 1 ε x : ℝ) / (x.primeCounting : ℝ) := by
  classical
  have hset : (x.primesLE.filter fun p =>
      (if p = 2 then (1 : ℝ) else Real.log (orderOf (2 : ZMod p) : ℝ) / Real.log p) ≤ ε) =
      ((range (x+1)).filter fun p =>
        2 < p ∧ p.Prime ∧ (orderOf (2 : ZMod p) : ℝ) ≤ 1 * (p : ℝ)^ε) := by
    ext p
    simp only [mem_filter, Nat.mem_primesLE, Finset.mem_range, one_mul]
    constructor
    · rintro ⟨⟨hpx, hp⟩, he⟩
      have hp2 : 2 < p := by
        have := hp.two_le
        by_contra! heq
        have : p = 2 := by omega
        subst p
        simp at he
        linarith
      exact ⟨by omega, hp2, hp, (order_le_iff_exponent_le hp hp2 ε).mp he⟩
    · rintro ⟨hpx, hp2, hp, he⟩
      exact ⟨⟨by omega, hp⟩, (order_le_iff_exponent_le hp hp2 ε).mpr he⟩
  rw [hν, max_eq_left hx, Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply]
  simp only [Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_apply, Pi.one_apply, Set.mem_Iic]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, hset, ENNReal.toReal_mul]
  simp [ENNReal.toReal_inv, div_eq_mul_inv, mul_comm, OMA.S_mo_383481.smallOrderCount]

theorem positive_continuity_point (μ : ProbabilityMeasure ℝ)
    (h : (μ : Measure ℝ) (Set.Iio 1) ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ (μ : Measure ℝ) (Iic ε) ≠ 0 ∧
      (μ : Measure ℝ) (frontier (Iic ε)) = 0 := by
  obtain ⟨a, _, halt, halim⟩ := exists_seq_strictMono_tendsto (1 : ℝ)
  have hunion : (⋃ n, Iic (a n)) = Set.Iio 1 := iUnion_Iic_eq_Iio_of_lt_of_tendsto halt halim
  have hpos : ∃ n : ℕ, (μ : Measure ℝ) (Iic (a n)) ≠ 0 := by
    by_contra! hn
    exact h (hunion ▸ measure_iUnion_null hn)
  obtain ⟨n, hn⟩ := hpos
  have hcount : {b : ℝ | (0 : ℝ≥0∞) < (μ : Measure ℝ) {b}}.Countable := by
    apply Measure.countable_meas_pos_of_disjoint_iUnion (fun _ => measurableSet_singleton _)
    intro b c hbc
    change Disjoint ({b} : Set ℝ) ({c} : Set ℝ)
    simpa only [Set.disjoint_singleton_left, Set.mem_singleton_iff] using hbc
  have hvolume := measure_sdiff_null (s := Set.Ioo (max (a n) 0) 1) (hcount.measure_zero volume)
  rw [Real.volume_Ioo] at hvolume
  have hdiff : 0 < 1 - max (a n) 0 := sub_pos.mpr (max_lt (halt n) (by norm_num))
  obtain ⟨ε, hε, hεatom⟩ :=
    nonempty_of_measure_ne_zero (μ := volume)
      (hvolume.trans_ne (ENNReal.ofReal_pos.mpr hdiff).ne')
  refine ⟨ε, (le_max_right _ _).trans_lt hε.1, hε.2, ?_, ?_⟩
  · exact ne_of_gt ((pos_iff_ne_zero.mpr hn).trans_le
      (measure_mono (Iic_subset_Iic.mpr ((le_max_left _ _).trans hε.1.le))))
  · rw [frontier_Iic]
    exact nonpos_iff_eq_zero.mp (le_of_not_gt hεatom)

theorem main : H1 → H2 → type_of% @OMA.S_mo_383481.main := by
  classical
  intro limitLaw loss
  obtain ⟨μ, hμ⟩ := limitLaw
  obtain ⟨η, hη, hmean⟩ := loss
  choose ν hν using empirical_exists
  have hweak : Tendsto ν atTop (𝓝 μ) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro g
    simp_rw [integral_empirical (hν _) g]
    exact hμ g
  let f : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun y : ℝ => max 0 (min 1 y))
    (continuous_const.max (continuous_const.min continuous_id)) 1 (fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      exact max_le (by norm_num) (min_le_left _ _))
  have hmeanLim : (∫ a, f a ∂(μ : Measure ℝ)) ≤ 1 - η :=
    le_of_tendsto (hμ f) hmean
  have hpos : (μ : Measure ℝ) (Set.Iio 1) ≠ 0 := by
    intro hzero
    have hge : ∀ᵐ a ∂(μ : Measure ℝ), 1 ≤ a :=
      ae_iff.mpr (by simpa only [not_le, Set.Iio] using hzero)
    have heq : (∫ a, f a ∂(μ : Measure ℝ)) = ∫ _a, (1 : ℝ) ∂(μ : Measure ℝ) := by
      apply integral_congr_ae
      filter_upwards [hge] with a ha
      change max 0 (min 1 a) = 1
      simp [min_eq_left ha]
    rw [heq, integral_const] at hmeanLim
    simp at hmeanLim
    linarith
  obtain ⟨ε, hε, hε1, hmass, hfront⟩ := positive_continuity_point μ hpos
  have ht := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hweak hfront
  have ht' := (ENNReal.tendsto_toReal (measure_ne_top (μ : Measure ℝ) (Iic ε))).comp ht
  refine ⟨ε, 1, ((μ : Measure ℝ) (Iic ε)).toReal, hε, hε1, by norm_num,
    ENNReal.toReal_pos hmass (measure_ne_top _ _), ?_⟩
  apply ht'.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with x hx
  exact count_measure hx (hν x) hε1

end OMA.R_mo_383481_R1
