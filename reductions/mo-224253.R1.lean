import OMAStatements.S_mo_224253
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
# A saddle-point reduction for partitions into odd vectors

Use the real-axis Euler logarithm and the normalized diagonal coefficient.
The leading singularity of the Euler logarithm is proved below in every
positive dimension. The two finer estimates in dimension two account
separately for the powers 1/36 and 4/3 in the final exponent 49/36.

The choice of saddle and the predicted exponents follow the outline by
@tewald2024 in the problem brief.
-/

namespace OMA.R_mo_224253_R1

open Filter OMA.S_mo_224253
open scoped Topology

private theorem weight_summable {r : ℕ} (hr : 0 < r) :
    let weight (r k : ℕ) : ℝ := 1 / ((k : ℝ) + 1) ^ (r + 1)
    Summable (weight r) := by
  intro weight
  change Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ (r + 1))
  simpa only [Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.mpr (show 1 < r + 1 by omega))

theorem coefficient_pos {r : ℕ} (hr : 0 < r) : 0 < coefficient r := by
  let weight (r k : ℕ) : ℝ := 1 / ((k : ℝ) + 1) ^ (r + 1)
  have h := (weight_summable hr).le_tsum 0 (fun i _ => by dsimp [weight]; positivity)
  change weight r 0 ≤ ∑' k, weight r k at h
  have h0 : weight r 0 = 1 := by simp [weight]
  unfold coefficient
  apply div_pos _ (by positivity)
  change 0 < ∑' k, weight r k
  linarith

private theorem damping_tendsto :
    Tendsto (fun x : ℝ => x / Real.sinh x) (𝓝[>] 0) (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => Real.sinh x / x) (𝓝[>] 0) (𝓝 1) := by
    simpa [div_eq_mul_inv, mul_comm] using (Real.hasDerivAt_sinh 0).tendsto_slope_zero_right
  simpa using h.inv₀ (by norm_num)

theorem eulerLog_leading {r : ℕ} (hr : 0 < r) :
    let eulerLog (r : ℕ) (t : ℝ) : ℝ :=
      ∑' k : ℕ, 1 / (((k : ℝ) + 1) * (2 * Real.sinh (((k : ℝ) + 1) * t)) ^ r)
    Tendsto (fun t : ℝ => t ^ r * eulerLog r t) (𝓝[>] 0) (𝓝 (coefficient r)) := by
  intro eulerLog
  let weight (r k : ℕ) : ℝ := 1 / ((k : ℝ) + 1) ^ (r + 1)
  let f (t : ℝ) (k : ℕ) := weight r k *
    ((((k : ℝ) + 1) * t) / Real.sinh (((k : ℝ) + 1) * t)) ^ r
  have hterm (k : ℕ) : Tendsto (fun t => f t k) (𝓝[>] 0) (𝓝 (weight r k)) := by
    have hk : (0 : ℝ) < k + 1 := by positivity
    have hm : Tendsto (fun t : ℝ => ((k : ℝ) + 1) * t) (𝓝[>] 0) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_, ?_⟩
      · simpa using (tendsto_const_nhds (x := (k : ℝ) + 1)).mul
          (tendsto_id.mono_left (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds))
      · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        exact mul_pos hk ht
    simpa [f, Function.comp_def] using
      (tendsto_const_nhds (x := weight r k)).mul ((damping_tendsto.comp hm).pow r)
  have hb : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ k, ‖f t k‖ ≤ weight r k := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) k
    have hx : 0 < ((k : ℝ) + 1) * t := by positivity
    have hs := Real.sinh_pos_iff.mpr hx
    have hd := (div_le_one hs).mpr (Real.self_le_sinh_iff.mpr hx.le)
    have hw : 0 ≤ weight r k := by dsimp [weight]; positivity
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw (pow_nonneg (div_nonneg hx.le hs.le) _))]
    exact mul_le_of_le_one_right hw (pow_le_one₀ (div_nonneg hx.le hs.le) hd)
  have h := tendsto_tsum_of_dominated_convergence (weight_summable hr) hterm hb
  have scaled := h.div_const ((2 : ℝ) ^ r)
  apply scaled.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  change (∑' k, f t k) / 2 ^ r = t ^ r * eulerLog r t
  dsimp only [eulerLog]
  rw [← tsum_mul_left, ← tsum_div_const]
  apply tsum_congr
  intro k
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hs : Real.sinh (((k : ℝ) + 1) * t) ≠ 0 := (Real.sinh_pos_iff.mpr (by positivity)).ne'
  dsimp [f, weight]
  rw [div_pow, mul_pow, mul_pow, pow_succ]
  field_simp

private theorem amplitude_pos {r : ℕ} (hr : 0 < r) :
    let amplitude (r : ℕ) : ℝ := coefficient r ^ (1 / ((r : ℝ) + 1))
    0 < amplitude r := by
  intro amplitude
  exact Real.rpow_pos_of_pos (coefficient_pos hr) _

private theorem amplitude_succ {r : ℕ} (hr : 0 < r) :
    let amplitude (r : ℕ) : ℝ := coefficient r ^ (1 / ((r : ℝ) + 1))
    amplitude r ^ (r + 1) = coefficient r := by
  intro amplitude
  unfold amplitude
  rw [← Real.rpow_mul_natCast (coefficient_pos hr).le, Nat.cast_add, Nat.cast_one]
  have he : (1 / ((r : ℝ) + 1)) * ((r : ℝ) + 1) = 1 := by
    field_simp
  rw [he, Real.rpow_one]

private theorem temperature_tendsto {r : ℕ} (hr : 0 < r) :
    let amplitude (r : ℕ) : ℝ := coefficient r ^ (1 / ((r : ℝ) + 1))
    let temperature (r n : ℕ) : ℝ :=
      amplitude r / (n : ℝ) ^ (1 / ((r : ℝ) + 1))
    Tendsto (temperature r) atTop (𝓝[>] 0) := by
  intro amplitude temperature
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h := (tendsto_rpow_atTop (show 0 < 1 / ((r : ℝ) + 1) by positivity)).comp
          (tendsto_natCast_atTop_atTop (R := ℝ))
    change Tendsto (fun n : ℕ => amplitude r / (n : ℝ) ^ (1 / ((r : ℝ) + 1))) atTop (𝓝 0)
    simpa [div_eq_mul_inv, Function.comp_def] using
      (tendsto_const_nhds (x := amplitude r)).mul h.inv_tendsto_atTop
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_pos (amplitude_pos hr) (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)

theorem saddle_leading {r : ℕ} (hr : 0 < r) :
    let amplitude (r : ℕ) : ℝ := coefficient r ^ (1 / ((r : ℝ) + 1))
    let scale (r n : ℕ) : ℝ := (n : ℝ) ^ ((r : ℝ) / (r + 1))
    let temperature (r n : ℕ) : ℝ :=
      amplitude r / (n : ℝ) ^ (1 / ((r : ℝ) + 1))
    let eulerLog (r : ℕ) (t : ℝ) : ℝ :=
      ∑' k : ℕ, 1 / (((k : ℝ) + 1) * (2 * Real.sinh (((k : ℝ) + 1) * t)) ^ r)
    Tendsto (fun n => eulerLog r (temperature r n) / scale r n) atTop (𝓝 (amplitude r)) := by
  intro amplitude scale temperature eulerLog
  have h := ((eulerLog_leading hr).comp (temperature_tendsto hr)).div_const (amplitude r ^ r)
  have ha : 0 < amplitude r := amplitude_pos hr
  have hc : coefficient r / amplitude r ^ r = amplitude r := by
    have hp : amplitude r ^ (r + 1) = coefficient r := amplitude_succ hr
    rw [← hp, pow_succ]
    field_simp
  rw [hc] at h
  apply h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have he : (1 / ((r : ℝ) + 1)) * (r : ℝ) = (r : ℝ) / (r + 1) := by ring
  change (temperature r n ^ r * eulerLog r (temperature r n)) / amplitude r ^ r =
    eulerLog r (temperature r n) / scale r n
  dsimp only [temperature, scale]
  rw [div_pow, ← Real.rpow_mul_natCast hn'.le, he]
  field_simp

/-- The logarithmic cost of extracting the exact diagonal coefficient at the
saddle is negligible on the leading scale. -/
def H1 : Prop :=
  let amplitude (r : ℕ) : ℝ := coefficient r ^ (1 / ((r : ℝ) + 1))
  let scale (r n : ℕ) : ℝ := (n : ℝ) ^ ((r : ℝ) / (r + 1))
  let temperature (r n : ℕ) : ℝ :=
      amplitude r / (n : ℝ) ^ (1 / ((r : ℝ) + 1))
  let eulerLog (r : ℕ) (t : ℝ) : ℝ :=
      ∑' k : ℕ, 1 / (((k : ℝ) + 1) * (2 * Real.sinh (((k : ℝ) + 1) * t)) ^ r)
  ∀ r : ℕ, 0 < r →
  Tendsto (fun n => (Real.log (diagonalCount r n : ℝ) -
      (r : ℝ) * amplitude r * scale r n - eulerLog r (temperature r n)) / scale r n)
    atTop (𝓝 0)

/-- The finite part of the two-dimensional Euler logarithm exists after
removing its leading and logarithmic terms. -/
def H2 : Prop :=
  let amplitude (r : ℕ) : ℝ := coefficient r ^ (1 / ((r : ℝ) + 1))
  let scale (r n : ℕ) : ℝ := (n : ℝ) ^ ((r : ℝ) / (r + 1))
  let temperature (r n : ℕ) : ℝ :=
      amplitude r / (n : ℝ) ^ (1 / ((r : ℝ) + 1))
  let eulerLog (r : ℕ) (t : ℝ) : ℝ :=
      ∑' k : ℕ, 1 / (((k : ℝ) + 1) * (2 * Real.sinh (((k : ℝ) + 1) * t)) ^ r)
  ∃ b : ℝ, Tendsto (fun n => eulerLog 2 (temperature 2 n) -
    amplitude 2 * scale 2 n + Real.log (n : ℝ) / 36) atTop (𝓝 b)

/-- A two-dimensional local limit at the saddle with its lattice factor
absorbed into the positive constant. -/
def H3 : Prop :=
  let amplitude (r : ℕ) : ℝ := coefficient r ^ (1 / ((r : ℝ) + 1))
  let scale (r n : ℕ) : ℝ := (n : ℝ) ^ ((r : ℝ) / (r + 1))
  let temperature (r n : ℕ) : ℝ :=
      amplitude r / (n : ℝ) ^ (1 / ((r : ℝ) + 1))
  let eulerLog (r : ℕ) (t : ℝ) : ℝ :=
      ∑' k : ℕ, 1 / (((k : ℝ) + 1) * (2 * Real.sinh (((k : ℝ) + 1) * t)) ^ r)
  ∃ m : ℝ, 0 < m ∧ Tendsto (fun n =>
    (diagonalCount 2 n : ℝ) * (n : ℝ) ^ (4 / 3 : ℝ) *
    Real.exp (-eulerLog 2 (temperature 2 n) - 2 * amplitude 2 * scale 2 n))
    atTop (𝓝 m)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_224253.main := by
  intro hl hf hm
  let amplitude (r : ℕ) : ℝ := coefficient r ^ (1 / ((r : ℝ) + 1))
  let scale (r n : ℕ) : ℝ := (n : ℝ) ^ ((r : ℝ) / (r + 1))
  let temperature (r n : ℕ) : ℝ :=
      amplitude r / (n : ℝ) ^ (1 / ((r : ℝ) + 1))
  let eulerLog (r : ℕ) (t : ℝ) : ℝ :=
      ∑' k : ℕ, 1 / (((k : ℝ) + 1) * (2 * Real.sinh (((k : ℝ) + 1) * t)) ^ r)
  constructor
  · intro r hr
    have h := ((hl r hr).add (saddle_leading hr)).add_const ((r : ℝ) * amplitude r)
    have c : (0 : ℝ) + amplitude r + (r : ℝ) * amplitude r = (r + 1 : ℝ) * amplitude r := by ring
    rw [c] at h
    apply h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hw : 0 < scale r n := Real.rpow_pos_of_pos hn' _
    change (_ - _ - _) / scale r n + _ / scale r n + _ = _ / scale r n
    field_simp
    ring
  · obtain ⟨b, hb⟩ := hf
    obtain ⟨m, hpos, hm⟩ := hm
    refine ⟨m * Real.exp b, mul_pos hpos (Real.exp_pos _), ?_⟩
    apply (hm.mul (Real.continuous_exp.continuousAt.tendsto.comp hb)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have ha : amplitude 2 = coefficient 2 ^ (1 / 3 : ℝ) := by norm_num [amplitude]
    have hw : scale 2 n = (n : ℝ) ^ (2 / 3 : ℝ) := by norm_num [scale]
    rw [← ha, ← hw]
    change (diagonalCount 2 n : ℝ) * (n : ℝ) ^ (4 / 3 : ℝ) *
      Real.exp (-eulerLog 2 (temperature 2 n) - 2 * amplitude 2 * scale 2 n) *
      Real.exp (eulerLog 2 (temperature 2 n) - amplitude 2 * scale 2 n + Real.log (n : ℝ) / 36) =
      (diagonalCount 2 n : ℝ) / ((n : ℝ) ^ (-(49 : ℝ) / 36) *
        Real.exp (3 * amplitude 2 * scale 2 n))
    rw [Real.rpow_def_of_pos hn' (4 / 3), Real.rpow_def_of_pos hn' (-49 / 36), ← Real.exp_add,
      div_eq_mul_inv (diagonalCount 2 n : ℝ), ← Real.exp_neg]
    simp only [mul_assoc, ← Real.exp_add]
    congr 2
    ring

end OMA.R_mo_224253_R1
