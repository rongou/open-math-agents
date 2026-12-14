import OMAReductions.R_Kakeya_kakeya_set_conjecture_R4_H2_R1
import Mathlib

-- Step Kakeya.kakeya_set_conjecture.R4.H2.R1.H1: hypothesis H1 of reduction Kakeya.kakeya_set_conjecture.R4.H2.R1
-- Credit: @absane

/-!
Uniform tube-volume lower bound. Apply the merged occupancy lemma
`OMA.R_Kakeya_kakeya_set_conjecture_R4.line_ball_occupancy` with `E = [-1/2, 1/2]` and `A` the
tube `T` itself: `vol(ball 0 δ) ≤ 2δ · vol(T)`. Since `vol(ball 0 δ) = δ ^ n · vol(ball 0 1)`, the
constant `c = vol(ball 0 1) / 2` works.
-/

open MeasureTheory
open scoped ENNReal

theorem OMA.solution : OMA.R_Kakeya_kakeya_set_conjecture_R4_H2_R1.H1 := by
  intro n hn
  set B : ℝ≥0∞ := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) with hB
  have hBpos : 0 < B := Metric.measure_ball_pos volume _ one_pos
  have hBtop : B ≠ ∞ := measure_ball_lt_top.ne
  set V : ℝ := B.toReal with hV
  have hVpos : 0 < V := ENNReal.toReal_pos hBpos.ne' hBtop
  refine ⟨V / 2, by positivity, fun δ hδ _ ω x hω => ?_⟩
  set T := ⋃ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ with hT
  have hTm : MeasurableSet T := OMA.R_Kakeya_kakeya_set_conjecture_R4.measurableSet_tube δ ω x
  have hocc := OMA.R_Kakeya_kakeya_set_conjecture_R4.line_ball_occupancy hδ hω
    (E := Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) measurableSet_Icc le_rfl hTm
    (fun t ht => Set.subset_biUnion_of_mem (u := fun t => Metric.ball (x + t • ω) δ) ht)
  have hI : volume (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) = 1 := by
    rw [Real.volume_Icc]; norm_num
  have h2 : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ) ≤
      ENNReal.ofReal (2 * δ) * volume T :=
    calc volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ)
        = volume (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) *
            volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ) := by rw [hI, one_mul]
      _ ≤ ENNReal.ofReal (2 * δ) * volume (T ∩ T) := hocc
      _ = ENNReal.ofReal (2 * δ) * volume T := by rw [Set.inter_self]
  have hball : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ) = ENNReal.ofReal (δ ^ n) * B := by
    rw [Measure.addHaar_ball_of_pos volume _ hδ, finrank_euclideanSpace_fin]
  have hpow : δ ^ n = δ * δ ^ (n - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hkey : ENNReal.ofReal (2 * δ) * ENNReal.ofReal (V / 2 * δ ^ (n - 1)) =
      ENNReal.ofReal (δ ^ n) * B := by
    rw [← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 * δ by positivity)]
    conv_rhs => rw [← ENNReal.ofReal_toReal hBtop]
    rw [← ENNReal.ofReal_mul (show (0 : ℝ) ≤ δ ^ n by positivity), hpow, ← hV]
    congr 1
    ring
  have h3 : ENNReal.ofReal (2 * δ) * ENNReal.ofReal (V / 2 * δ ^ (n - 1)) ≤
      ENNReal.ofReal (2 * δ) * volume T := by
    rw [hkey, ← hball]; exact h2
  have hne : ENNReal.ofReal (2 * δ) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  exact (ENNReal.mul_le_mul_iff_right hne ENNReal.ofReal_ne_top).mp h3
