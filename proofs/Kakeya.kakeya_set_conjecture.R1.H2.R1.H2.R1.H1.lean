import OMAReductions.R_Kakeya_kakeya_set_conjecture_R1_H2_R1_H2_R1

/-!
# Proof of `Kakeya.kakeya_set_conjecture.R1.H2.R1.H2.R1.H1`

1. For `0 < s ≤ 1`, project a unit line segment `affineSegment ℝ a (a + v) ⊆ F` orthogonally
   onto `v` (`‖v‖ = 1`); each ball `ball (x j) (r j)` projects into an open interval of length
   `2 * r j`, so Lebesgue measure subadditivity yields `1 ≤ 2 * ∑' j, r j ≤ 2 * ∑' j, (r j)^s`.
2. For any positive radii `r j ∈ (0, 1]`, rounding up to `2 ^ (-⌊log₂(r j)⁻¹⌋)` preserves the
   cover and inflates each `s`-weight by at most `2 ^ s`.
-/

namespace OMA.KakeyaDyadicH1

open MeasureTheory AffineMap Metric
open scoped ENNReal RealInnerProductSpace

private lemma dyadic_round {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ∃ k : ℕ, r ≤ (1 / 2 : ℝ) ^ k ∧ (1 / 2 : ℝ) ^ k ≤ 2 * r := by
  have hinv_ge : (1 : ℝ) ≤ 1 / r := (le_div_iff₀ hr0).mpr (by linarith)
  have hinv_pos : (0 : ℝ) < 1 / r := by positivity
  have hlog_nn : 0 ≤ Real.logb 2 (1 / r) :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hinv_ge
  let k : ℕ := Nat.floor (Real.logb 2 (1 / r))
  have hk_le : (k : ℝ) ≤ Real.logb 2 (1 / r) := Nat.floor_le hlog_nn
  have hk_lt : Real.logb 2 (1 / r) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hpow_le : (2 : ℝ) ^ k ≤ 1 / r := by
    calc (2 : ℝ) ^ k = (2 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast 2 k).symm
      _ ≤ (2 : ℝ) ^ (Real.logb 2 (1 / r)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_le
      _ = 1 / r := Real.rpow_logb (by norm_num) (by norm_num) hinv_pos
  have hpow_gt : 1 / r < (2 : ℝ) ^ k * 2 := by
    calc 1 / r = (2 : ℝ) ^ (Real.logb 2 (1 / r)) :=
          (Real.rpow_logb (by norm_num) (by norm_num) hinv_pos).symm
      _ < (2 : ℝ) ^ ((k : ℝ) + 1) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hk_lt
      _ = (2 : ℝ) ^ (k : ℝ) * (2 : ℝ) ^ (1 : ℝ) := Real.rpow_add (by norm_num) _ _
      _ = (2 : ℝ) ^ k * 2 := by rw [Real.rpow_natCast, Real.rpow_one]
  refine ⟨k, ?_, ?_⟩
  · rw [one_div_pow, le_div_iff₀ h2k_pos]
    have hmul : (2 : ℝ) ^ k * r ≤ 1 := (le_div_iff₀ hr0).mp hpow_le
    linarith
  · rw [one_div_pow, div_le_iff₀ h2k_pos]
    have hmul : 1 < (2 : ℝ) ^ k * 2 * r := (div_lt_iff₀ hr0).mp hpow_gt
    linarith

end OMA.KakeyaDyadicH1

open MeasureTheory AffineMap Metric OMA.KakeyaDyadicH1 in
open scoped ENNReal in
theorem OMA.solution : OMA.R_Kakeya_kakeya_set_conjecture_R1_H2_R1_H2_R1.H1 := by
  constructor
  · intro n hn F hF s _ hs1 x r hcov hr
    let v : EuclideanSpace ℝ (Fin n) := PiLp.single 2 ⟨0, by omega⟩ (1 : ℝ)
    have hv : ‖v‖ = 1 := by simp [v, PiLp.norm_single]
    obtain ⟨a, ha⟩ := hF v hv
    let c : ℕ → ℝ := fun j => inner ℝ (x j - a) v
    have hv_inner : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
    have hsub : Set.Icc (0 : ℝ) 1 ⊆ ⋃ j, Set.Ioo (c j - r j) (c j + r j) := by
      intro t ht
      have hpt : a + t • v ∈ F := by
        apply ha
        refine ⟨t, ht, ?_⟩
        simp [AffineMap.lineMap_apply, add_comm]
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov hpt)
      refine Set.mem_iUnion.mpr ⟨j, ?_⟩
      have hdist : ‖(a + t • v) - x j‖ < r j := by
        simpa [Metric.mem_ball, dist_eq_norm] using hj
      have hdiff : t - c j = inner ℝ ((a + t • v) - x j) v := by
        have hvec : (a + t • v) - x j = t • v - (x j - a) := by abel
        rw [hvec, inner_sub_left, real_inner_smul_left, hv_inner, mul_one]
      have habs : |t - c j| < r j := by
        rw [hdiff]
        calc |inner ℝ ((a + t • v) - x j) v|
            ≤ ‖(a + t • v) - x j‖ * ‖v‖ := abs_real_inner_le_norm _ _
          _ = ‖(a + t • v) - x j‖ := by rw [hv, mul_one]
          _ < r j := hdist
      rw [abs_lt] at habs
      exact ⟨by linarith, by linarith⟩
    have hvol : (1 : ℝ≥0∞) ≤ 2 * ∑' j, ENNReal.ofReal (r j) := by
      calc (1 : ℝ≥0∞)
          = volume (Set.Icc (0 : ℝ) 1) := by rw [Real.volume_Icc]; norm_num
        _ ≤ volume (⋃ j, Set.Ioo (c j - r j) (c j + r j)) := measure_mono hsub
        _ ≤ ∑' j, volume (Set.Ioo (c j - r j) (c j + r j)) := measure_iUnion_le _
        _ = ∑' j, (2 : ℝ≥0∞) * ENNReal.ofReal (r j) := by
            congr 1; ext j
            rw [Real.volume_Ioo]
            have heq : c j + r j - (c j - r j) = 2 * r j := by ring
            rw [heq, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
            norm_num
        _ = 2 * ∑' j, ENNReal.ofReal (r j) := ENNReal.tsum_mul_left
    have hmono : ∑' j, ENNReal.ofReal (r j) ≤ ∑' j, ENNReal.ofReal (r j) ^ s := by
      refine ENNReal.tsum_le_tsum fun j => ?_
      have hle1 : ENNReal.ofReal (r j) ≤ 1 := by
        simpa using ENNReal.ofReal_le_ofReal (hr j).2
      calc ENNReal.ofReal (r j)
          = ENNReal.ofReal (r j) ^ (1 : ℝ) := (ENNReal.rpow_one _).symm
        _ ≤ ENNReal.ofReal (r j) ^ s := ENNReal.rpow_le_rpow_of_exponent_ge hle1 hs1
    have hmul : (2 : ℝ≥0∞) * ENNReal.ofReal (1 / 2) ≤ (2 : ℝ≥0∞) * ∑' j, ENNReal.ofReal (r j) ^ s := by
      have htwo_half : (2 : ℝ≥0∞) * ENNReal.ofReal (1 / 2) = 1 := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
        norm_num
      rw [htwo_half]
      exact hvol.trans (by gcongr)
    exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp hmul
  · intro n _ F s hs x r hcov hr
    choose k hk_ge hk_le using fun j => dyadic_round (hr j).1 (hr j).2
    refine ⟨k, ?_, ?_⟩
    · refine hcov.trans (Set.iUnion_mono fun j => Metric.ball_subset_ball (hk_ge j))
    · rw [← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun j => ?_
      calc ENNReal.ofReal ((1 / 2 : ℝ) ^ k j) ^ s
          ≤ ENNReal.ofReal (2 * r j) ^ s :=
            ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hk_le j)) hs.le
        _ = (ENNReal.ofReal 2 * ENNReal.ofReal (r j)) ^ s := by
            rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        _ = ENNReal.ofReal 2 ^ s * ENNReal.ofReal (r j) ^ s :=
            ENNReal.mul_rpow_of_nonneg _ _ hs.le
        _ = ENNReal.ofReal ((2 : ℝ) ^ s) * ENNReal.ofReal (r j) ^ s := by
            rw [ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
