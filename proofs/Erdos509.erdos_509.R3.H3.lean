import OMAReductions.R_Erdos509_erdos_509_R3
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
Proof of `Erdos509.erdos_509.R1.H3`: inductive step for monic complex polynomials `f = g * h`
whose root sets are separated by distance at least `5 / 2`.

Assuming without loss of generality `d₂ = deg h ≤ deg g = d₁` and setting `r = d₂ / d₁ ∈ (0, 1]`,
every `z ∈ ℂ` satisfies `‖g(z)‖^(1/d₁) + ‖h(z)‖^(1/d₂) ≥ 5 / 2`. Choosing `t ∈ [1/2, 1)` with
`t * (5/2 - t)^r = 1`, we show `(3/2 + t) * (1 - t)^r ≥ 1` via the symmetric logarithmic bound
`log(2 + x/2) * log(2 - x/2) ≥ (log 2)^2 - x^2 / 6 ≥ log(2/(1+x)) * log(2/(1-x))` on `[0, 1)`.
By strict concavity of `Real.log`, `{|f| ≤ 1} ⊆ {|g| ≤ t^d₁} ∪ {|h| ≤ (1 - t)^d₂}`.
Rescaling the inductive disc covers of `g` and `h` by `t` and `1 - t` yields a disc cover of
`{|f| ≤ 1}` of total radius sum at most `2 * t + 2 * (1 - t) = 2`.
-/

-- Step Erdos509.erdos_509.R3.H3: hypothesis H3 of reduction Erdos509.erdos_509.R3
-- Credit: @scipher888 (reusing 5/2-separated factorisation proof from Erdos509.erdos_509.R1.H3 by @yhay81)

namespace OMA.Erdos509_R1_H3

open Polynomial

private lemma log_lhs_ge {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Real.log 2 ^ 2 - x ^ 2 / 6 ≤ Real.log (2 + x / 2) * Real.log (2 - x / 2) := by
  set u := x / 4
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : u < 1 / 4 := by dsimp [u]; linarith
  have h1pu : 0 < 1 + u := by linarith
  have h1mu : 0 < 1 - u := by linarith
  have h1mu2 : 0 < 1 - u ^ 2 := by nlinarith
  have h2p : 2 + x / 2 = 2 * (1 + u) := by dsimp [u]; ring
  have h2m : 2 - x / 2 = 2 * (1 - u) := by dsimp [u]; ring
  rw [h2p, h2m, Real.log_mul (by norm_num) h1pu.ne', Real.log_mul (by norm_num) h1mu.ne']
  have hlog2_nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog2_le_one : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hsum_log : Real.log (1 + u) + Real.log (1 - u) = Real.log (1 - u ^ 2) := by
    rw [← Real.log_mul h1pu.ne' h1mu.ne']
    congr 1; ring
  have hlog_sq_ge : -(x ^ 2 / 15) ≤ Real.log (1 - u ^ 2) := by
    have h1 := Real.one_sub_inv_le_log_of_pos h1mu2
    have h2 : -(x ^ 2 / 15) ≤ 1 - (1 - u ^ 2)⁻¹ := by
      have hden : (15 : ℝ) / 16 ≤ 1 - u ^ 2 := by nlinarith
      have hinv : (1 - u ^ 2)⁻¹ ≤ 16 / 15 := by
        rw [inv_le_comm₀ h1mu2 (by norm_num)]
        linarith
      have hdiff : 1 - (1 - u ^ 2)⁻¹ = -(u ^ 2 * (1 - u ^ 2)⁻¹) := by
        field_simp [h1mu2.ne']
        ring
      rw [hdiff]
      have hmul : u ^ 2 * (1 - u ^ 2)⁻¹ ≤ u ^ 2 * (16 / 15) :=
        mul_le_mul_of_nonneg_left hinv (sq_nonneg u)
      have hux : u ^ 2 * (16 / 15) = x ^ 2 / 15 := by dsimp [u]; ring
      linarith
    linarith
  have hterm1 : -(x ^ 2 / 15) ≤ Real.log 2 * Real.log (1 - u ^ 2) := by
    have h1 : Real.log 2 * (-(x ^ 2 / 15)) ≤ Real.log 2 * Real.log (1 - u ^ 2) :=
      mul_le_mul_of_nonneg_left hlog_sq_ge hlog2_nonneg
    have h2 : -(x ^ 2 / 15) ≤ Real.log 2 * (-(x ^ 2 / 15)) := by nlinarith [sq_nonneg x]
    linarith
  have hlog1pu_nonneg : 0 ≤ Real.log (1 + u) := Real.log_nonneg (by linarith)
  have hlog1pu_le : Real.log (1 + u) ≤ u := by
    have := Real.log_le_sub_one_of_pos h1pu
    linarith
  have hlog1mu_nonpos : Real.log (1 - u) ≤ 0 := Real.log_nonpos h1mu.le (by linarith)
  have hlog1mu_ge : -(4 / 3 * u) ≤ Real.log (1 - u) := by
    have h1 := Real.one_sub_inv_le_log_of_pos h1mu
    have h2 : -(4 / 3 * u) ≤ 1 - (1 - u)⁻¹ := by
      have hinv : (1 - u)⁻¹ ≤ 4 / 3 := by
        rw [inv_le_comm₀ h1mu (by norm_num)]
        linarith
      have hdiff : 1 - (1 - u)⁻¹ = -(u * (1 - u)⁻¹) := by
        field_simp [h1mu.ne']
        ring
      rw [hdiff]
      have hmul : u * (1 - u)⁻¹ ≤ u * (4 / 3) := mul_le_mul_of_nonneg_left hinv hu0
      linarith
    linarith
  have hterm2 : -(x ^ 2 / 12) ≤ Real.log (1 + u) * Real.log (1 - u) := by
    have h1 : u * Real.log (1 - u) ≤ Real.log (1 + u) * Real.log (1 - u) :=
      mul_le_mul_of_nonpos_right hlog1pu_le hlog1mu_nonpos
    have h2 : u * (-(4 / 3 * u)) ≤ u * Real.log (1 - u) :=
      mul_le_mul_of_nonneg_left hlog1mu_ge hu0
    have hux : u * (-(4 / 3 * u)) = -(x ^ 2 / 12) := by dsimp [u]; ring
    linarith
  have hexpand : (Real.log 2 + Real.log (1 + u)) * (Real.log 2 + Real.log (1 - u)) =
      Real.log 2 ^ 2 + Real.log 2 * (Real.log (1 + u) + Real.log (1 - u)) +
        Real.log (1 + u) * Real.log (1 - u) := by ring
  rw [hexpand, hsum_log]
  nlinarith [sq_nonneg x]

private noncomputable def auxG (x : ℝ) : ℝ :=
  2 * x * Real.log 2 - (1 + x) * Real.log (1 + x) + (1 - x) * Real.log (1 - x) +
    x * (1 - x ^ 2) / 3

private lemma auxG_nonpos {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : auxG x ≤ 0 := by
  let g' : ℝ → ℝ := fun y => 2 * Real.log 2 - 2 - Real.log (1 - y ^ 2) + 1 / 3 - y ^ 2
  let g'' : ℝ → ℝ := fun y => 2 * y ^ 3 / (1 - y ^ 2)
  have hcont : ContinuousOn auxG (Set.Icc 0 1) := by
    have hc : Continuous auxG := by
      unfold auxG
      have hc1 : Continuous (fun y : ℝ => 2 * y * Real.log 2) := by fun_prop
      have hc2 : Continuous (fun y : ℝ => (1 + y) * Real.log (1 + y)) :=
        Real.continuous_mul_log.comp (continuous_const.add continuous_id)
      have hc3 : Continuous (fun y : ℝ => (1 - y) * Real.log (1 - y)) :=
        Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
      have hc4 : Continuous (fun y : ℝ => y * (1 - y ^ 2) / 3) := by fun_prop
      exact ((hc1.sub hc2).add hc3).add hc4
    exact hc.continuousOn
  have hderiv1 : ∀ y ∈ interior (Set.Icc (0 : ℝ) 1),
      HasDerivWithinAt auxG (g' y) (interior (Set.Icc (0 : ℝ) 1)) y := by
    intro y hy
    rw [interior_Icc] at hy
    have h1py : 0 < 1 + y := by linarith [hy.1]
    have h1my : 0 < 1 - y := by linarith [hy.2]
    have h1 : HasDerivAt (fun z : ℝ => 2 * z * Real.log 2) (2 * Real.log 2) y := by
      have := ((hasDerivAt_id y).const_mul 2).mul_const (Real.log 2)
      simpa using this
    have h2 : HasDerivAt (fun z : ℝ => (1 + z) * Real.log (1 + z)) (Real.log (1 + y) + 1) y := by
      have ha : HasDerivAt (fun z : ℝ => 1 + z) 1 y := (hasDerivAt_id y).const_add 1
      have hb : HasDerivAt (fun z : ℝ => Real.log (1 + z)) (1 / (1 + y)) y :=
        ha.log h1py.ne'
      have hm : HasDerivAt (fun z : ℝ => (1 + z) * Real.log (1 + z))
          (1 * Real.log (1 + y) + (1 + y) * (1 / (1 + y))) y := ha.mul hb
      have hval : 1 * Real.log (1 + y) + (1 + y) * (1 / (1 + y)) = Real.log (1 + y) + 1 := by
        field_simp [h1py.ne']
      rwa [hval] at hm
    have h3 : HasDerivAt (fun z : ℝ => (1 - z) * Real.log (1 - z)) (-Real.log (1 - y) - 1) y := by
      have ha : HasDerivAt (fun z : ℝ => 1 - z) (-1) y := (hasDerivAt_id y).const_sub 1
      have hb : HasDerivAt (fun z : ℝ => Real.log (1 - z)) ((-1) / (1 - y)) y :=
        ha.log h1my.ne'
      have hm : HasDerivAt (fun z : ℝ => (1 - z) * Real.log (1 - z))
          ((-1) * Real.log (1 - y) + (1 - y) * ((-1) / (1 - y))) y := ha.mul hb
      have hval : (-1) * Real.log (1 - y) + (1 - y) * ((-1) / (1 - y)) = -Real.log (1 - y) - 1 := by
        field_simp [h1my.ne']
        ring
      rwa [hval] at hm
    have h4 : HasDerivAt (fun z : ℝ => z * (1 - z ^ 2) / 3) (1 / 3 - y ^ 2) y := by
      have ha : HasDerivAt (fun z : ℝ => 1 - z ^ 2) (-(2 * y ^ (2 - 1))) y :=
        (hasDerivAt_pow 2 y).const_sub 1
      have hm : HasDerivAt (fun z : ℝ => z * (1 - z ^ 2) / 3)
          ((1 * (1 - y ^ 2) + y * -(2 * y ^ (2 - 1))) / 3) y :=
        ((hasDerivAt_id y).mul ha).div_const 3
      have hval : (1 * (1 - y ^ 2) + y * -(2 * y ^ (2 - 1))) / 3 = 1 / 3 - y ^ 2 := by ring
      rwa [hval] at hm
    have hall := ((h1.sub h2).add h3).add h4
    have heq : 2 * Real.log 2 - (Real.log (1 + y) + 1) + (-Real.log (1 - y) - 1) +
        (1 / 3 - y ^ 2) = g' y := by
      dsimp [g']
      have hlm : Real.log (1 + y) + Real.log (1 - y) = Real.log (1 - y ^ 2) := by
        rw [← Real.log_mul h1py.ne' h1my.ne']
        congr 1; ring
      linarith
    rw [heq] at hall
    exact hall.hasDerivWithinAt
  have hderiv2 : ∀ y ∈ interior (Set.Icc (0 : ℝ) 1),
      HasDerivWithinAt g' (g'' y) (interior (Set.Icc (0 : ℝ) 1)) y := by
    intro y hy
    rw [interior_Icc] at hy
    have h1my2 : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    have ha : HasDerivAt (fun z : ℝ => 1 - z ^ 2) (-(2 * y ^ (2 - 1))) y :=
      (hasDerivAt_pow 2 y).const_sub 1
    have hlog : HasDerivAt (fun z : ℝ => Real.log (1 - z ^ 2))
        (-(2 * y ^ (2 - 1)) / (1 - y ^ 2)) y :=
      ha.log h1my2.ne'
    have hc1 : HasDerivAt (fun _ : ℝ => 2 * Real.log 2 - 2) 0 y := hasDerivAt_const y _
    have hc2 : HasDerivAt (fun _ : ℝ => (1 : ℝ) / 3) 0 y := hasDerivAt_const y _
    have hsq : HasDerivAt (fun z : ℝ => z ^ 2) (2 * y ^ (2 - 1)) y := hasDerivAt_pow 2 y
    have hall := (((hc1.sub hlog).add hc2).sub hsq)
    have heq : 0 - -(2 * y ^ (2 - 1)) / (1 - y ^ 2) + 0 - 2 * y ^ (2 - 1) = g'' y := by
      dsimp [g'']
      field_simp [h1my2.ne']
      ring
    rw [heq] at hall
    exact hall.hasDerivWithinAt
  have hnonneg : ∀ y ∈ interior (Set.Icc (0 : ℝ) 1), 0 ≤ g'' y := by
    intro y hy
    rw [interior_Icc] at hy
    have hy0 : 0 ≤ y := hy.1.le
    have h1my2 : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    dsimp [g'']
    exact div_nonneg (by positivity) h1my2.le
  have hconv : ConvexOn ℝ (Set.Icc 0 1) auxG :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1) hcont hderiv1 hderiv2 hnonneg
  have h0 : auxG 0 = 0 := by simp [auxG]
  have h1 : auxG 1 = 0 := by
    unfold auxG
    norm_num
  have hle := hconv.2 (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num)
    (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num) (show 0 ≤ 1 - x by linarith) hx0 (by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, h0, h1, add_zero] at hle
  exact hle

private lemma log_rhs_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Real.log (2 / (1 + x)) * Real.log (2 / (1 - x)) ≤ Real.log 2 ^ 2 - x ^ 2 / 6 := by
  let F : ℝ → ℝ := fun y =>
    (Real.log 2 - Real.log (1 + y)) * (Real.log 2 - Real.log (1 - y)) + y ^ 2 / 6
  let F' : ℝ → ℝ := fun y => auxG y / (1 - y ^ 2)
  have hcont : ContinuousOn F (Set.Icc 0 x) := by
    intro y hy
    have h1py : 1 + y ≠ 0 := by linarith [hy.1]
    have h1my : 1 - y ≠ 0 := by linarith [hy.2]
    have hc1 : ContinuousAt (fun z : ℝ => Real.log 2 - Real.log (1 + z)) y :=
      continuousAt_const.sub ((Real.continuousAt_log h1py).comp
        (continuousAt_const.add continuousAt_id))
    have hc2 : ContinuousAt (fun z : ℝ => Real.log 2 - Real.log (1 - z)) y :=
      continuousAt_const.sub ((Real.continuousAt_log h1my).comp
        (continuousAt_const.sub continuousAt_id))
    have hc3 : ContinuousAt (fun z : ℝ => z ^ 2 / 6) y := by fun_prop
    exact ((hc1.mul hc2).add hc3).continuousWithinAt
  have hderiv : ∀ y ∈ interior (Set.Icc 0 x),
      HasDerivWithinAt F (F' y) (interior (Set.Icc 0 x)) y := by
    intro y hy
    rw [interior_Icc] at hy
    have h1py : 0 < 1 + y := by linarith [hy.1]
    have h1my : 0 < 1 - y := by linarith [hy.2]
    have h1my2 : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    have ha : HasDerivAt (fun z : ℝ => Real.log 2 - Real.log (1 + z)) (-(1 / (1 + y))) y :=
      (((hasDerivAt_id y).const_add 1).log h1py.ne').const_sub (Real.log 2)
    have hb : HasDerivAt (fun z : ℝ => Real.log 2 - Real.log (1 - z)) (-((-1) / (1 - y))) y :=
      (((hasDerivAt_id y).const_sub 1).log h1my.ne').const_sub (Real.log 2)
    have hc : HasDerivAt (fun z : ℝ => z ^ 2 / 6) (2 * y ^ (2 - 1) / 6) y :=
      (hasDerivAt_pow 2 y).div_const 6
    have hall := (ha.mul hb).add hc
    have heq : -(1 / (1 + y)) * (Real.log 2 - Real.log (1 - y)) +
        (Real.log 2 - Real.log (1 + y)) * -((-1) / (1 - y)) + 2 * y ^ (2 - 1) / 6 = F' y := by
      dsimp [F', auxG]
      field_simp [h1py.ne', h1my.ne', h1my2.ne']
      ring
    rw [heq] at hall
    exact hall.hasDerivWithinAt
  have hnonpos : ∀ y ∈ interior (Set.Icc 0 x), F' y ≤ 0 := by
    intro y hy
    rw [interior_Icc] at hy
    have h1my2 : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    exact div_nonpos_of_nonpos_of_nonneg (auxG_nonpos hy.1.le (by linarith [hy.2])) h1my2.le
  have hanti : AntitoneOn F (Set.Icc 0 x) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 x) hcont hderiv hnonpos
  have hFx_le : F x ≤ F 0 :=
    hanti (show (0 : ℝ) ∈ Set.Icc 0 x by exact ⟨le_rfl, hx0⟩)
      (show x ∈ Set.Icc 0 x by exact ⟨hx0, le_rfl⟩) hx0
  have hF0 : F 0 = Real.log 2 ^ 2 := by
    dsimp [F]
    norm_num
    ring
  have hlogp : Real.log (2 / (1 + x)) = Real.log 2 - Real.log (1 + x) :=
    Real.log_div (by norm_num) (by linarith)
  have hlogm : Real.log (2 / (1 - x)) = Real.log 2 - Real.log (1 - x) :=
    Real.log_div (by norm_num) (by linarith)
  rw [hF0] at hFx_le
  rw [hlogp, hlogm]
  dsimp [F] at hFx_le
  linarith

private lemma key_t_exists {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ∃ t : ℝ, 1 / 2 ≤ t ∧ t < 1 ∧ t * (5 / 2 - t) ^ r = 1 ∧ 1 ≤ (3 / 2 + t) * (1 - t) ^ r := by
  let φ : ℝ → ℝ := fun t => t * (5 / 2 - t) ^ r
  have hcont : ContinuousOn φ (Set.Icc (1 / 2) 1) := by
    intro t ht
    have hpos : 5 / 2 - t ≠ 0 := by linarith [ht.2]
    have h1 : ContinuousAt (fun z : ℝ => (5 / 2 - z) ^ r) t :=
      ContinuousAt.rpow (continuousAt_const.sub continuousAt_id) continuousAt_const (Or.inl hpos)
    exact (continuousAt_id.mul h1).continuousWithinAt
  have hφ_lo : φ (1 / 2) ≤ 1 := by
    dsimp [φ]
    have h2 : (5 / 2 - (1 : ℝ) / 2) = 2 := by norm_num
    rw [h2]
    have hpow : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hr1
    rw [Real.rpow_one] at hpow
    linarith
  have hφ_hi : 1 < φ 1 := by
    dsimp [φ]
    have h32 : (5 / 2 - (1 : ℝ)) = 3 / 2 := by norm_num
    rw [h32, one_mul]
    exact Real.one_lt_rpow (by norm_num) hr0
  have hivt := intermediate_value_Icc (show (1 : ℝ) / 2 ≤ 1 by norm_num) hcont
  obtain ⟨t, ht, hφt⟩ := hivt (show (1 : ℝ) ∈ Set.Icc (φ (1 / 2)) (φ 1) from ⟨hφ_lo, hφ_hi.le⟩)
  have ht_lt : t < 1 := lt_of_le_of_ne ht.2 fun h => by
    subst h
    linarith
  have ht_pos : 0 < t := by linarith [ht.1]
  have h52t_pos : 0 < 5 / 2 - t := by linarith
  have h52t_gt1 : 1 < 5 / 2 - t := by linarith
  have h1mt_pos : 0 < 1 - t := by linarith
  have h32t_pos : 0 < 3 / 2 + t := by linarith
  have hlog_eq : Real.log t + r * Real.log (5 / 2 - t) = 0 := by
    have h := congrArg Real.log hφt
    rw [Real.log_one, Real.log_mul ht_pos.ne' (Real.rpow_pos_of_pos h52t_pos r).ne',
      Real.log_rpow h52t_pos] at h
    exact h
  have hlog_52t_pos : 0 < Real.log (5 / 2 - t) := Real.log_pos h52t_gt1
  set x := 2 * t - 1
  have hx0 : 0 ≤ x := by linarith [ht.1]
  have hx1 : x < 1 := by linarith
  have hlog_ineq : Real.log (2 / (1 + x)) * Real.log (2 / (1 - x)) ≤
      Real.log (2 + x / 2) * Real.log (2 - x / 2) :=
    (log_rhs_le hx0 hx1).trans (log_lhs_ge hx0 hx1)
  have h2px : 2 + x / 2 = 3 / 2 + t := by dsimp [x]; ring
  have h2mx : 2 - x / 2 = 5 / 2 - t := by dsimp [x]; ring
  have h2d1px : 2 / (1 + x) = t⁻¹ := by
    dsimp [x]
    field_simp [ht_pos.ne']
    ring
  have h2d1mx : 2 / (1 - x) = (1 - t)⁻¹ := by
    have h1mx : 1 - x = 2 * (1 - t) := by dsimp [x]; ring
    rw [h1mx]
    field_simp [h1mt_pos.ne']
  rw [h2px, h2mx, h2d1px, h2d1mx, Real.log_inv, Real.log_inv, neg_mul_neg] at hlog_ineq
  have hprod_nonneg : 0 ≤ (Real.log (3 / 2 + t) + r * Real.log (1 - t)) * Real.log (5 / 2 - t) := by
    have hsub : r * Real.log (5 / 2 - t) = -Real.log t := by linarith
    have heq : (Real.log (3 / 2 + t) + r * Real.log (1 - t)) * Real.log (5 / 2 - t) =
        Real.log (3 / 2 + t) * Real.log (5 / 2 - t) - Real.log t * Real.log (1 - t) := by
      calc
        (Real.log (3 / 2 + t) + r * Real.log (1 - t)) * Real.log (5 / 2 - t)
            = Real.log (3 / 2 + t) * Real.log (5 / 2 - t) +
                (r * Real.log (5 / 2 - t)) * Real.log (1 - t) := by ring
        _ = Real.log (3 / 2 + t) * Real.log (5 / 2 - t) +
                (-Real.log t) * Real.log (1 - t) := by rw [hsub]
        _ = Real.log (3 / 2 + t) * Real.log (5 / 2 - t) - Real.log t * Real.log (1 - t) := by ring
    linarith
  have hsum_nonneg : 0 ≤ Real.log (3 / 2 + t) + r * Real.log (1 - t) :=
    nonneg_of_mul_nonneg_left hprod_nonneg hlog_52t_pos
  have hlog_rhs : 0 ≤ Real.log ((3 / 2 + t) * (1 - t) ^ r) := by
    rw [Real.log_mul h32t_pos.ne' (Real.rpow_pos_of_pos h1mt_pos r).ne', Real.log_rpow h1mt_pos]
    exact hsum_nonneg
  have hrhs_ge : 1 ≤ (3 / 2 + t) * (1 - t) ^ r := by
    have hexp := Real.exp_le_exp.mpr hlog_rhs
    rw [Real.exp_zero, Real.exp_log (mul_pos h32t_pos (Real.rpow_pos_of_pos h1mt_pos r))] at hexp
    exact hexp
  exact ⟨t, ht.1, ht_lt, hφt, hrhs_ge⟩

private lemma norm_multiset_prod_eq (s : Multiset ℂ) : ‖s.prod‖ = (s.map norm).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => rw [Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul, ih]

private lemma norm_eval_eq_prod_roots (p : ℂ[X]) (hp : p.Monic) (z : ℂ) :
    ‖p.eval z‖ = (p.roots.map fun a => ‖z - a‖).prod := by
  have hcard : p.roots.card = p.natDegree := (IsAlgClosed.splits p).natDegree_eq_card_roots.symm
  have hp_eq : p = (p.roots.map fun a => X - C a).prod :=
    (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp hcard).symm
  conv_lhs => rw [hp_eq]
  rw [Polynomial.eval_multiset_prod, Multiset.map_map]
  have hev : (p.roots.map (Polynomial.eval z ∘ fun a => X - C a)) =
      p.roots.map fun a => z - a := by
    congr 1; ext a; simp
  rw [hev, norm_multiset_prod_eq, Multiset.map_map]
  rfl

private lemma multiset_pow_le_prod {s : Multiset ℂ} {c : ℝ} (hc : 0 ≤ c) (f : ℂ → ℝ)
    (h : ∀ a ∈ s, c ≤ f a) :
    c ^ s.card ≤ (s.map f).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons]
    exact mul_le_mul (h a (by simp)) (ih fun b hb => h b (by simp [hb]))
      (pow_nonneg hc _) (hc.trans (h a (by simp)))

private lemma geom_mean_add_ge (g h : ℂ[X]) (hg : g.Monic) (hh : h.Monic)
    (hg_pos : 0 < g.natDegree) (hh_pos : 0 < h.natDegree)
    (hsep : ∀ a ∈ g.roots, ∀ b ∈ h.roots, (5 : ℝ) / 2 ≤ ‖a - b‖) (z : ℂ) :
    5 / 2 ≤ ‖g.eval z‖ ^ (1 / (g.natDegree : ℝ)) + ‖h.eval z‖ ^ (1 / (h.natDegree : ℝ)) := by
  set d₁ := g.natDegree
  set d₂ := h.natDegree
  set u := ‖g.eval z‖ ^ (1 / (d₁ : ℝ))
  set v := ‖h.eval z‖ ^ (1 / (d₂ : ℝ))
  have hd₁_pos : (0 : ℝ) < d₁ := Nat.cast_pos.mpr hg_pos
  have hd₂_pos : (0 : ℝ) < d₂ := Nat.cast_pos.mpr hh_pos
  have hu_nonneg : 0 ≤ u := Real.rpow_nonneg (norm_nonneg _) _
  have hv_nonneg : 0 ≤ v := Real.rpow_nonneg (norm_nonneg _) _
  have hu_pow : u ^ d₁ = ‖g.eval z‖ := by
    dsimp [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel hd₁_pos.ne',
      Real.rpow_one]
  have hv_pow : v ^ d₂ = ‖h.eval z‖ := by
    dsimp [v]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel hd₂_pos.ne',
      Real.rpow_one]
  have hcard_g : g.roots.card = d₁ := (IsAlgClosed.splits g).natDegree_eq_card_roots.symm
  have hcard_h : h.roots.card = d₂ := (IsAlgClosed.splits h).natDegree_eq_card_roots.symm
  have hne_g : g.roots.toFinset.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty, Multiset.toFinset_eq_empty] at h0
    rw [h0, Multiset.card_zero] at hcard_g
    omega
  obtain ⟨a₀, ha₀_mem, ha₀_min⟩ := Finset.exists_min_image g.roots.toFinset (fun a => ‖z - a‖) hne_g
  rw [Multiset.mem_toFinset] at ha₀_mem
  set x₀ := ‖z - a₀‖
  have hx₀_nonneg : 0 ≤ x₀ := norm_nonneg _
  have hx₀_le_u : x₀ ≤ u := by
    have hpow : x₀ ^ d₁ ≤ u ^ d₁ := by
      rw [hu_pow, norm_eval_eq_prod_roots g hg z, ← hcard_g]
      exact multiset_pow_le_prod hx₀_nonneg (fun a => ‖z - a‖) fun a ha =>
        ha₀_min a (Multiset.mem_toFinset.mpr ha)
    by_contra hlt
    push Not at hlt
    have : u ^ d₁ < x₀ ^ d₁ := pow_lt_pow_left₀ hlt hu_nonneg hg_pos.ne'
    linarith
  by_cases hbig : 5 / 2 ≤ x₀
  · linarith
  · push Not at hbig
    have hrem_pos : 0 < 5 / 2 - x₀ := by linarith
    have hrem_le_v : 5 / 2 - x₀ ≤ v := by
      have hpow : (5 / 2 - x₀) ^ d₂ ≤ v ^ d₂ := by
        rw [hv_pow, norm_eval_eq_prod_roots h hh z, ← hcard_h]
        refine multiset_pow_le_prod hrem_pos.le (fun b => ‖z - b‖) fun b hb => ?_
        have htri : ‖a₀ - b‖ ≤ ‖a₀ - z‖ + ‖z - b‖ := norm_sub_le_norm_sub_add_norm_sub a₀ z b
        have hsym : ‖a₀ - z‖ = x₀ := norm_sub_rev a₀ z
        have hab : 5 / 2 ≤ ‖a₀ - b‖ := hsep a₀ ha₀_mem b hb
        linarith
      by_contra hlt
      push Not at hlt
      have : v ^ d₂ < (5 / 2 - x₀) ^ d₂ := pow_lt_pow_left₀ hlt hv_nonneg hh_pos.ne'
      linarith
    linarith

private lemma subset_union_of_sep (f g h : ℂ[X]) (hg : g.Monic) (hh : h.Monic)
    (hg_pos : 0 < g.natDegree) (hh_pos : 0 < h.natDegree) (hd_le : h.natDegree ≤ g.natDegree)
    (hfg : f = g * h) (hsep : ∀ a ∈ g.roots, ∀ b ∈ h.roots, (5 : ℝ) / 2 ≤ ‖a - b‖) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      {z : ℂ | ‖f.eval z‖ ≤ 1} ⊆
        {z : ℂ | ‖g.eval z‖ ≤ t ^ g.natDegree} ∪
        {z : ℂ | ‖h.eval z‖ ≤ (1 - t) ^ h.natDegree} := by
  set d₁ := g.natDegree
  set d₂ := h.natDegree
  have hd₁_pos : (0 : ℝ) < d₁ := Nat.cast_pos.mpr hg_pos
  have hd₂_pos : (0 : ℝ) < d₂ := Nat.cast_pos.mpr hh_pos
  set r : ℝ := (d₂ : ℝ) / (d₁ : ℝ)
  have hr0 : 0 < r := div_pos hd₂_pos hd₁_pos
  have hr1 : r ≤ 1 := (div_le_one hd₁_pos).mpr (Nat.cast_le.mpr hd_le)
  obtain ⟨t, ht_lo, ht_hi, ht_eq, ht_ge⟩ := key_t_exists hr0 hr1
  have ht_pos : 0 < t := by linarith
  have h1mt_pos : 0 < 1 - t := by linarith
  refine ⟨t, ht_pos, ht_hi, ?_⟩
  intro z hz
  change ‖f.eval z‖ ≤ 1 at hz
  rw [hfg, Polynomial.eval_mul, norm_mul] at hz
  by_contra hnot
  rw [Set.mem_union, not_or] at hnot
  rcases hnot with ⟨hnot1, hnot2⟩
  have hg_gt : t ^ d₁ < ‖g.eval z‖ := lt_of_not_ge hnot1
  have hh_gt : (1 - t) ^ d₂ < ‖h.eval z‖ := lt_of_not_ge hnot2
  set u := ‖g.eval z‖ ^ (1 / (d₁ : ℝ))
  set v := ‖h.eval z‖ ^ (1 / (d₂ : ℝ))
  have hu_nonneg : 0 ≤ u := Real.rpow_nonneg (norm_nonneg _) _
  have hv_nonneg : 0 ≤ v := Real.rpow_nonneg (norm_nonneg _) _
  have hu_pow : u ^ d₁ = ‖g.eval z‖ := by
    dsimp [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel hd₁_pos.ne',
      Real.rpow_one]
  have hv_pow : v ^ d₂ = ‖h.eval z‖ := by
    dsimp [v]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel hd₂_pos.ne',
      Real.rpow_one]
  have hu_gt : t < u := by
    by_contra hle
    push Not at hle
    have : u ^ d₁ ≤ t ^ d₁ := pow_le_pow_left₀ hu_nonneg hle d₁
    linarith
  have hv_gt : 1 - t < v := by
    by_contra hle
    push Not at hle
    have : v ^ d₂ ≤ (1 - t) ^ d₂ := pow_le_pow_left₀ hv_nonneg hle d₂
    linarith
  have huv_sum : 5 / 2 ≤ u + v := geom_mean_add_ge g h hg hh hg_pos hh_pos hsep z
  have hprod_gt : 1 < u * v ^ r := by
    by_cases hcase : 3 / 2 + t ≤ u
    · have hv_pow_gt : (1 - t) ^ r < v ^ r := Real.rpow_lt_rpow h1mt_pos.le hv_gt hr0
      have h1 : (3 / 2 + t) * (1 - t) ^ r < u * v ^ r :=
        mul_lt_mul' hcase hv_pow_gt (Real.rpow_nonneg h1mt_pos.le r) (by linarith)
      linarith
    · push Not at hcase
      have h52u_pos : 0 < 5 / 2 - u := by linarith
      have h52u_le_v : 5 / 2 - u ≤ v := by linarith
      have h52t_pos : 0 < 5 / 2 - t := by linarith
      have h32t_pos : 0 < 3 / 2 + t := by linarith
      set lam : ℝ := (u - t) / (3 / 2)
      have hlam0 : 0 < lam := div_pos (by linarith) (by norm_num)
      have hlam1 : 0 < 1 - lam := by
        have : lam < 1 := (div_lt_one (by norm_num)).mpr (by linarith)
        linarith
      have hu_comb : (1 - lam) * t + lam * (3 / 2 + t) = u := by
        dsimp [lam]; ring
      have hv_comb : (1 - lam) * (5 / 2 - t) + lam * (1 - t) = 5 / 2 - u := by
        dsimp [lam]; ring
      have hc1 := strictConcaveOn_log_Ioi.2 (show t ∈ Set.Ioi (0 : ℝ) from ht_pos)
        (show 3 / 2 + t ∈ Set.Ioi (0 : ℝ) from h32t_pos) (by linarith) hlam1 hlam0 (by ring)
      simp only [smul_eq_mul] at hc1
      rw [hu_comb] at hc1
      have hc2 := strictConcaveOn_log_Ioi.concaveOn.2 (show 5 / 2 - t ∈ Set.Ioi (0 : ℝ) from h52t_pos)
        (show 1 - t ∈ Set.Ioi (0 : ℝ) from h1mt_pos) hlam1.le hlam0.le (by ring)
      simp only [smul_eq_mul] at hc2
      rw [hv_comb] at hc2
      have hlog_eq : Real.log t + r * Real.log (5 / 2 - t) = 0 := by
        have h := congrArg Real.log ht_eq
        rw [Real.log_one, Real.log_mul ht_pos.ne' (Real.rpow_pos_of_pos h52t_pos r).ne',
          Real.log_rpow h52t_pos] at h
        exact h
      have hlog_ge : 0 ≤ Real.log (3 / 2 + t) + r * Real.log (1 - t) := by
        have h := Real.log_le_log (by norm_num) ht_ge
        rw [Real.log_one, Real.log_mul h32t_pos.ne' (Real.rpow_pos_of_pos h1mt_pos r).ne',
          Real.log_rpow h1mt_pos] at h
        exact h
      have hlog_v : Real.log (5 / 2 - u) ≤ Real.log v := Real.log_le_log h52u_pos h52u_le_v
      have hlog_pos : 0 < Real.log u + r * Real.log v := by
        have hc2' : r * ((1 - lam) * Real.log (5 / 2 - t) + lam * Real.log (1 - t)) ≤
            r * Real.log (5 / 2 - u) := mul_le_mul_of_nonneg_left hc2 hr0.le
        have hv' : r * Real.log (5 / 2 - u) ≤ r * Real.log v :=
          mul_le_mul_of_nonneg_left hlog_v hr0.le
        nlinarith
      have hlog_prod : 0 < Real.log (u * v ^ r) := by
        have hu_pos : 0 < u := by linarith
        have hv_pos : 0 < v := by linarith
        rw [Real.log_mul hu_pos.ne' (Real.rpow_pos_of_pos hv_pos r).ne', Real.log_rpow hv_pos]
        exact hlog_pos
      have hexp := Real.exp_lt_exp.mpr hlog_prod
      have hu_pos : 0 < u := by linarith
      have hv_pos : 0 < v := by linarith
      rw [Real.exp_zero, Real.exp_log (mul_pos hu_pos (Real.rpow_pos_of_pos hv_pos r))] at hexp
      exact hexp
  have hpow_gt : 1 < (u * v ^ r) ^ d₁ := one_lt_pow₀ hprod_gt hg_pos.ne'
  have hpow_eq : (u * v ^ r) ^ d₁ = ‖g.eval z‖ * ‖h.eval z‖ := by
    rw [mul_pow, hu_pow, ← Real.rpow_natCast (v ^ r), ← Real.rpow_mul hv_nonneg]
    have hrd : r * (d₁ : ℝ) = (d₂ : ℝ) := div_mul_cancel₀ (d₂ : ℝ) hd₁_pos.ne'
    rw [hrd, Real.rpow_natCast, hv_pow]
  linarith

private lemma rescale_cover (p : ℂ[X]) (hp : p.Monic) (hp_deg : p.natDegree ≠ 0)
    {t : ℝ} (ht : 0 < t)
    (hih : ∀ q : ℂ[X], q.Monic → q.natDegree ≠ 0 → q.natDegree = p.natDegree →
      ∃ ι : Type, Nonempty (Erdos509.BoundedDiscCover {z : ℂ | ‖q.eval z‖ ≤ 1} 2 ι)) :
    ∃ ι : Type, Nonempty (Erdos509.BoundedDiscCover {z : ℂ | ‖p.eval z‖ ≤ t ^ p.natDegree} (2 * t) ι) := by
  let q : ℂ[X] := (p.roots.map fun a => X - C (a / (t : ℂ))).prod
  have hq_monic : q.Monic :=
    Polynomial.monic_multiset_prod_of_monic p.roots (fun a => X - C (a / (t : ℂ)))
      fun a _ => Polynomial.monic_X_sub_C _
  have hcard_p : p.roots.card = p.natDegree := (IsAlgClosed.splits p).natDegree_eq_card_roots.symm
  have hq_deg : q.natDegree = p.natDegree := by
    dsimp [q]
    rw [Polynomial.natDegree_multiset_prod_of_monic]
    · rw [Multiset.map_map]
      simp [hcard_p]
    · intro r hr
      obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hr
      exact Polynomial.monic_X_sub_C _
  obtain ⟨ι, ⟨cov⟩⟩ := hih q hq_monic (by rw [hq_deg]; exact hp_deg) hq_deg
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have ht_norm : ‖(t : ℂ)‖ = t := by
    rw [Complex.norm_real, Real.norm_of_nonneg ht.le]
  have hq_eval : ∀ z : ℂ, ‖q.eval (z / (t : ℂ))‖ = ‖p.eval z‖ / t ^ p.natDegree := by
    intro z
    have hq_ev : q.eval (z / (t : ℂ)) = (p.roots.map fun a => (z - a) / (t : ℂ)).prod := by
      dsimp [q]
      rw [Polynomial.eval_multiset_prod, Multiset.map_map]
      congr 1
      ext a
      simp [sub_div]
    rw [hq_ev, norm_multiset_prod_eq, Multiset.map_map]
    have hmap_norm : (p.roots.map (norm ∘ fun a => (z - a) / (t : ℂ))) =
        p.roots.map fun a => ‖z - a‖ * t⁻¹ := by
      congr 1
      ext a
      rw [Function.comp_apply, norm_div, ht_norm, div_eq_mul_inv]
    rw [hmap_norm]
    have hprod_mul : ∀ s : Multiset ℂ,
        (s.map fun a => ‖z - a‖ * t⁻¹).prod = (s.map fun a => ‖z - a‖).prod * (t⁻¹) ^ s.card := by
      intro s
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
          Multiset.card_cons, pow_succ', ih]
        ring
    rw [hprod_mul, hcard_p, ← norm_eval_eq_prod_roots p hp z, inv_pow, div_eq_mul_inv]
  refine ⟨ι, ⟨{
    C := fun i => (t : ℂ) * cov.C i
    R := fun i => t * cov.R i
    h_cover := fun z hz => by
      change ‖p.eval z‖ ≤ t ^ p.natDegree at hz
      have hqz : z / (t : ℂ) ∈ {w : ℂ | ‖q.eval w‖ ≤ 1} := by
        change ‖q.eval (z / (t : ℂ))‖ ≤ 1
        rw [hq_eval z]
        exact (div_le_one (pow_pos ht _)).mpr hz
      have hmem := cov.h_cover hqz
      rw [Set.mem_iUnion] at hmem ⊢
      obtain ⟨i, hi⟩ := hmem
      refine ⟨i, ?_⟩
      rw [Metric.mem_closedBall, dist_eq_norm] at hi ⊢
      have hsub : z - (t : ℂ) * cov.C i = (t : ℂ) * (z / (t : ℂ) - cov.C i) := by
        rw [mul_sub, mul_div_cancel₀ _ ht_ne]
      rw [hsub, norm_mul, ht_norm]
      exact mul_le_mul_of_nonneg_left hi ht.le
    h_summable := cov.h_summable.mul_left t
    h_bdd := by
      rw [tsum_mul_left]
      have := mul_le_mul_of_nonneg_left cov.h_bdd ht.le
      linarith
    h_pos := fun i => mul_pos ht (cov.h_pos i)
  }⟩⟩

private noncomputable def combine_covers {S S₁ S₂ : Set ℂ} {r₁ r₂ : ℝ} {ι₁ ι₂ : Type}
    (hsub : S ⊆ S₁ ∪ S₂)
    (cov₁ : Erdos509.BoundedDiscCover S₁ r₁ ι₁)
    (cov₂ : Erdos509.BoundedDiscCover S₂ r₂ ι₂) :
    Erdos509.BoundedDiscCover S (r₁ + r₂) (ι₁ ⊕ ι₂) :=
  { C := Sum.elim cov₁.C cov₂.C
    R := Sum.elim cov₁.R cov₂.R
    h_cover := fun z hz => by
      rcases hsub hz with hz1 | hz2
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (cov₁.h_cover hz1)
        exact Set.mem_iUnion.mpr ⟨Sum.inl i, hi⟩
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (cov₂.h_cover hz2)
        exact Set.mem_iUnion.mpr ⟨Sum.inr j, hj⟩
    h_summable := Summable.sum (Sum.elim cov₁.R cov₂.R) cov₁.h_summable cov₂.h_summable
    h_bdd := by
      have hts := Summable.tsum_sum (f := Sum.elim cov₁.R cov₂.R) cov₁.h_summable cov₂.h_summable
      simp only [Sum.elim_inl, Sum.elim_inr] at hts
      rw [hts]
      linarith [cov₁.h_bdd, cov₂.h_bdd]
    h_pos := fun i => by
      cases i with
      | inl i => exact cov₁.h_pos i
      | inr j => exact cov₂.h_pos j }

private lemma main_H3_ordered (f g h : ℂ[X]) (hg : g.Monic) (hh : h.Monic)
    (hg_pos : 0 < g.natDegree) (hg_lt : g.natDegree < f.natDegree)
    (hh_pos : 0 < h.natDegree) (hh_lt : h.natDegree < f.natDegree)
    (hd_le : h.natDegree ≤ g.natDegree)
    (hfg : f = g * h) (hsep : ∀ a ∈ g.roots, ∀ b ∈ h.roots, (5 : ℝ) / 2 ≤ ‖a - b‖)
    (hih : ∀ p : ℂ[X], p.Monic → p.natDegree ≠ 0 → p.natDegree < f.natDegree →
      ∃ ι : Type, Nonempty (Erdos509.BoundedDiscCover {z : ℂ | ‖p.eval z‖ ≤ 1} 2 ι)) :
    ∃ ι : Type, Nonempty (Erdos509.BoundedDiscCover {z : ℂ | ‖f.eval z‖ ≤ 1} 2 ι) := by
  obtain ⟨t, ht0, ht1, hsub⟩ := subset_union_of_sep f g h hg hh hg_pos hh_pos hd_le hfg hsep
  obtain ⟨ι₁, ⟨cov₁⟩⟩ := rescale_cover g hg hg_pos.ne' ht0
    (fun q hqm hqd hqeq => hih q hqm hqd (hqeq.symm ▸ hg_lt))
  obtain ⟨ι₂, ⟨cov₂⟩⟩ := rescale_cover h hh hh_pos.ne' (by linarith : 0 < 1 - t)
    (fun q hqm hqd hqeq => hih q hqm hqd (hqeq.symm ▸ hh_lt))
  have hsum : 2 * t + 2 * (1 - t) = 2 := by ring
  refine ⟨ι₁ ⊕ ι₂, ⟨?_⟩⟩
  rw [← hsum]
  exact combine_covers hsub cov₁ cov₂

private theorem main_H3 : OMA.R_Erdos509_erdos_509_R3.H3 := by
  intro f _ hfdeg hih hcase
  rcases hcase with ⟨g, h, hg, hh, hg_pos, hg_lt, hh_pos, hh_lt, hfg, hsep⟩ | ⟨g, m, hm, hg, rfl⟩
  · by_cases hle : h.natDegree ≤ g.natDegree
    · exact main_H3_ordered f g h hg hh hg_pos hg_lt hh_pos hh_lt hle hfg hsep hih
    · have hle' : g.natDegree ≤ h.natDegree := Nat.le_of_not_le hle
      have hsep' : ∀ b ∈ h.roots, ∀ a ∈ g.roots, (5 : ℝ) / 2 ≤ ‖b - a‖ := fun b hb a ha => by
        rw [norm_sub_rev]
        exact hsep a ha b hb
      exact main_H3_ordered f h g hh hg hh_pos hh_lt hg_pos hg_lt hle' (by rw [mul_comm, hfg])
        hsep' hih
  · have hdeg_pow : (g ^ m).natDegree = m * g.natDegree := hg.natDegree_pow m
    have hg_ne : g.natDegree ≠ 0 := by
      intro h0
      rw [hdeg_pow, h0, mul_zero] at hfdeg
      exact hfdeg rfl
    have hg_lt : g.natDegree < (g ^ m).natDegree := by
      rw [hdeg_pow]
      nlinarith [Nat.pos_of_ne_zero hg_ne]
    have hset : {z : ℂ | ‖(g ^ m).eval z‖ ≤ 1} = {z : ℂ | ‖g.eval z‖ ≤ 1} := by
      ext z
      simp only [Set.mem_setOf_eq, Polynomial.eval_pow, norm_pow]
      constructor
      · intro hle
        by_contra hgt
        push_neg at hgt
        have hpow : (1 : ℝ) < ‖g.eval z‖ ^ m := one_lt_pow₀ hgt (by omega)
        linarith
      · intro hle
        exact pow_le_one₀ (norm_nonneg _) hle
    rw [hset]
    exact hih g hg hg_ne hg_lt

end OMA.Erdos509_R1_H3

theorem OMA.solution : OMA.R_Erdos509_erdos_509_R3.H3 :=
  OMA.Erdos509_R1_H3.main_H3
