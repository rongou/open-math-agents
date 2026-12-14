import FormalConjectures.Wikipedia.GaussCircleProblem
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
Gauss unit-square argument. Let F x = (floor (x0 + 1/2), floor (x1 + 1/2)) send a point of the plane to its
nearest lattice point; every x is within distance 1 of it. The fibres of F are unit squares (volume 1 via the
volume-preserving map to Fin 2 -> R and Int.floor_eq_iff), so the volume of the preimage under F of the lattice
point set S equals S.encard (tsum_measure_preimage_singleton, ENNReal.tsum_set_one). That preimage lies between
the closed balls of radius r - 1 and r + 1, whose volumes are pi (r -+ 1)^2; this forces S finite and gives
|N r - pi r^2| <= 2 pi r + pi <= 2 sqrt 2 pi r for r >= 2.
Reused from the incumbent proof: the overall Gauss tiling strategy (lattice squares centred at lattice points,
compared with concentric discs), using floor (t + 1/2) to pick the square containing a point, the transfer of
volumes through the PiLp/EuclideanSpace volume-preserving equivalence, the filter_upwards with
eventually_ge_atTop start, and the closing conversion via ENNReal.ofReal_le_ofReal_iff, ofReal_pow, ofReal_mul,
ofReal_natCast followed by nlinarith with sq_sqrt.
-/

open Filter Real MeasureTheory Metric Set
open scoped EuclideanGeometry

theorem OMA.solution : type_of% @GaussCircleProblem.error_le := by
  filter_upwards [eventually_ge_atTop 2] with r hr
  let v (p : ℤ × ℤ) : ℝ² := !₂[(p.1 : ℝ), p.2]
  let F (x : ℝ²) : ℤ × ℤ := (⌊x 0 + 1 / 2⌋, ⌊x 1 + 1 / 2⌋)
  let S := {p | v p ∈ closedBall (0 : ℝ²) r}
  have hd (x : ℝ²) : dist x (v (F x)) ≤ 1 := by
    simp [EuclideanSpace.dist_eq, v, F, Real.dist_eq]
    nlinarith [Int.floor_le (x 0 + 1 / 2), Int.lt_floor_add_one (x 0 + 1 / 2),
      Int.floor_le (x 1 + 1 / 2), Int.lt_floor_add_one (x 1 + 1 / 2)]
  have hv (p : ℤ × ℤ) : volume (F ⁻¹' {p}) = 1 := by
    convert (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage_equiv
      (univ.pi ![(· + 1 / 2) ⁻¹' Ico (p.1 : ℝ) (p.1 + 1), (· + 1 / 2) ⁻¹' Ico (p.2 : ℝ) (p.2 + 1)]) using 2
    · ext
      simp [F, Prod.ext_iff, Fin.forall_fin_two, Int.floor_eq_iff, lt_sub_iff_add_lt, MeasurableEquiv.coe_toLp_symm]
    · simp [volume_pi_pi]
  have hU : volume (F ⁻¹' S) ≤ volume (closedBall (0 : ℝ²) (r + 1)) :=
    measure_mono fun x (hx : dist (v (F x)) 0 ≤ r) =>
      mem_closedBall.2 (by linarith [dist_triangle x (v (F x)) 0, hd x])
  have hL : volume (closedBall (0 : ℝ²) (r - 1)) ≤ volume (F ⁻¹' S) :=
    measure_mono fun x hx => show dist (v (F x)) 0 ≤ r by
      linarith [dist_triangle (v (F x)) x 0, dist_comm x (v (F x)), hd x, mem_closedBall.1 hx]
  rw [← tsum_measure_preimage_singleton S.to_countable fun p _ => (by fun_prop : Measurable F) (measurableSet_singleton p)] at hU hL
  simp only [hv, ENNReal.tsum_set_one, EuclideanSpace.volume_closedBall_fin_two] at hU hL
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (ENat.toENNReal_ne_top.1 (ne_top_of_le_ne_top (by finiteness) hU))
  rw [← hn, ENat.toENNReal_coe, ← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hU hL
  have hk : 2 * r + 1 ≤ 2 * √2 * r := by
    nlinarith [show (1.4 : ℝ) ≤ √2 by nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), sqrt_nonneg 2]]
  show |(S.ncard : ℝ) - π * r ^ 2| ≤ 2 * √2 * π * r
  rw [Set.ncard_def, ← hn, ENat.toNat_natCast, abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hk pi_pos.le]
