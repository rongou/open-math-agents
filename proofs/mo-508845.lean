import OMAStatements.S_mo_508845
import Mathlib

namespace MO508845

open Real Filter Topology Finset

/-! ## Section 1: Direct 1-step WZ Identity -/



/-- The degree-5 integer polynomial numerator `2 * P(x, k)` for our direct 1-step WZ mate. -/
def wzQ (x k : ℝ) : ℝ :=
  580 * x ^ 5 + 928 * x ^ 4 * k + 596 * x ^ 3 * k ^ 2 + 192 * x ^ 2 * k ^ 3 +
    31 * x * k ^ 4 + 2 * k ^ 5 +
  1266 * x ^ 4 + 1600 * x ^ 3 * k + 762 * x ^ 2 * k ^ 2 + 162 * x * k ^ 3 + 13 * k ^ 4 +
  1060 * x ^ 3 + 984 * x ^ 2 * k + 307 * x * k ^ 2 + 32 * k ^ 3 +
  430 * x ^ 2 + 256 * x * k + 39 * k ^ 2 +
  88 * x + 24 * k + 8

/-- Primary WZ term `A(x, k)` (indexed by `k : ℕ`, corresponding to `k + 1 ≥ 1`). -/
noncomputable def wzA (x : ℝ) (k : ℕ) : ℝ :=
  2 * Real.Gamma (x + 1) ^ 4 * Real.Gamma (2 * x + (k : ℝ) + 1) ^ 2 /
    (Real.Gamma (2 * x + 1) * Real.Gamma (3 * x + (k : ℝ) + 2) ^ 2)

/-- WZ mate `B(x, k)` satisfying `wzA x k - wzA (x + 1) k = wzB x k - wzB x (k + 1)`
and `wzB x 0 = S (x + 1)`. -/
noncomputable def wzB (x : ℝ) (k : ℕ) : ℝ :=
  wzQ x ((k : ℝ) + 1) /
    (2 * (2 * x + 1) * (3 * x + (k : ℝ) + 2) ^ 2 * (3 * x + (k : ℝ) + 3) ^ 2) * wzA x k

/-- Pure-`x` Gamma prefactor `C(x) = 2 * Γ(x+1)^4 * Γ(2x+1) / Γ(3x+1)^2`. -/
noncomputable def prefactorC (x : ℝ) : ℝ :=
  2 * Real.Gamma (x + 1) ^ 4 * Real.Gamma (2 * x + 1) / Real.Gamma (3 * x + 1) ^ 2

/-- Pure integer-shift summand `M_k(x)` of `M(x) = ∑' k, prodTermM x k`. -/
noncomputable def prodTermM (x : ℝ) (k : ℕ) : ℝ :=
  (1 / ((k : ℝ) + 1 + 3 * x) ^ 2) *
    (∏ j ∈ Finset.range k, ((1 + 2 * x / ((j : ℝ) + 1)) / (1 + 3 * x / ((j : ℝ) + 1)))) ^ 2

/-- Gautschi's upper bound: for `y > 0` and `a ∈ [0, 1]`, `Γ(y + a) ≤ Γ(y) * y ^ a`. -/
lemma Gamma_add_le_mul_rpow {y a : ℝ} (hy : 0 < y) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    Real.Gamma (y + a) ≤ Real.Gamma y * y ^ a := by
  have hy1 : (0 : ℝ) < y + 1 := by linarith
  have hconv := Real.convexOn_log_Gamma.2
    (Set.mem_Ioi.mpr hy) (Set.mem_Ioi.mpr hy1) (by linarith : 0 ≤ 1 - a) ha0 (by ring)
  have harg : (1 - a) • y + a • (y + 1) = y + a := by simp only [smul_eq_mul]; ring
  rw [harg] at hconv
  simp only [Function.comp_apply, smul_eq_mul] at hconv
  have hGy : 0 < Real.Gamma y := Real.Gamma_pos_of_pos hy
  have hGya : 0 < Real.Gamma (y + a) := Real.Gamma_pos_of_pos (by linarith)
  have hGy1 : Real.Gamma (y + 1) = y * Real.Gamma y := Real.Gamma_add_one (ne_of_gt hy)
  rw [hGy1, Real.log_mul (ne_of_gt hy) (ne_of_gt hGy)] at hconv
  have hlog : Real.log (Real.Gamma (y + a)) ≤ Real.log (Real.Gamma y * y ^ a) := by
    rw [Real.log_mul (ne_of_gt hGy) (ne_of_gt (Real.rpow_pos_of_pos hy a)), Real.log_rpow hy]
    linarith
  exact (Real.log_le_log_iff hGya (mul_pos hGy (Real.rpow_pos_of_pos hy a))).mp hlog

/-- Gautschi's lower bound: for `y > 0` and `a ∈ [0, 1]`, `Γ(y + 1) ≤ Γ(y + a) * (y + a) ^ (1 - a)`. -/
lemma Gamma_add_one_le_mul_rpow {y a : ℝ} (hy : 0 < y) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    Real.Gamma (y + 1) ≤ Real.Gamma (y + a) * (y + a) ^ (1 - a) := by
  have h := Gamma_add_le_mul_rpow (y := y + a) (a := 1 - a) (by linarith) (by linarith) (by linarith)
  have heq : y + a + (1 - a) = y + 1 := by ring
  rwa [heq] at h

/-- Lower bound on `Γ(y + a) / Γ(y)` for `y > 0`, `a ∈ [0, 1]`:
`(y / (y + 1)) * y ^ a ≤ Γ(y + a) / Γ(y)`. -/
lemma gautschi_lower {y a : ℝ} (hy : 0 < y) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (y / (y + 1)) * y ^ a ≤ Real.Gamma (y + a) / Real.Gamma y := by
  have hGy : 0 < Real.Gamma y := Real.Gamma_pos_of_pos hy
  have h1 := Gamma_add_one_le_mul_rpow hy ha0 ha1
  rw [Real.Gamma_add_one (ne_of_gt hy)] at h1
  have hya_pos : 0 < y + a := by linarith
  have hrp_pos : 0 < (y + a) ^ (1 - a) := Real.rpow_pos_of_pos hya_pos (1 - a)
  have h2 : y / (y + a) ^ (1 - a) ≤ Real.Gamma (y + a) / Real.Gamma y := by
    rw [div_le_div_iff₀ hrp_pos hGy]
    linarith
  refine le_trans ?_ h2
  have hpow_le : (y + a) ^ (1 - a) ≤ (y + 1) * y ^ (-a) := by
    have hya_le : y + a ≤ y + 1 := by linarith
    have h1' : (y + a) ^ (1 - a) ≤ (y + 1) ^ (1 - a) :=
      Real.rpow_le_rpow (le_of_lt hya_pos) hya_le (by linarith)
    have h2' : (y + 1) ^ (1 - a) = (y + 1) * (y + 1) ^ (-a) := by
      rw [sub_eq_add_neg, Real.rpow_add (by linarith : (0 : ℝ) < y + 1), Real.rpow_one]
    have h3' : (y + 1) ^ (-a) ≤ y ^ (-a) := by
      rw [Real.rpow_neg (by linarith), Real.rpow_neg (le_of_lt hy)]
      exact inv_anti₀ (Real.rpow_pos_of_pos hy a) (Real.rpow_le_rpow (le_of_lt hy) (by linarith) ha0)
    calc (y + a) ^ (1 - a) ≤ (y + 1) ^ (1 - a) := h1'
      _ = (y + 1) * (y + 1) ^ (-a) := h2'
      _ ≤ (y + 1) * y ^ (-a) := by gcongr
  have hinv : y / ((y + 1) * y ^ (-a)) ≤ y / (y + a) ^ (1 - a) :=
    div_le_div_of_nonneg_left (le_of_lt hy) hrp_pos hpow_le
  have heq : (y / (y + 1)) * y ^ a = y / ((y + 1) * y ^ (-a)) := by
    rw [Real.rpow_neg (le_of_lt hy)]
    have hy1 : y + 1 ≠ 0 := by linarith
    have hra : y ^ a ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hy a)
    field_simp
  rw [heq]
  exact hinv

/-- For any `c ∈ [0, 1]`, `Γ(N + 1 + c) / (Γ(N + 1) * (N + 1) ^ c) → 1` as `N → ∞`. -/
lemma tendsto_Gamma_shift_div_unit {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    Tendsto (fun N : ℕ => Real.Gamma ((N : ℝ) + 1 + c) / (Real.Gamma ((N : ℝ) + 1) * ((N : ℝ) + 1) ^ c))
      atTop (𝓝 1) := by
  have hlo : ∀ N : ℕ, ((N : ℝ) + 1) / ((N : ℝ) + 2) ≤
      Real.Gamma ((N : ℝ) + 1 + c) / (Real.Gamma ((N : ℝ) + 1) * ((N : ℝ) + 1) ^ c) := by
    intro N
    have hy : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hG : 0 < Real.Gamma ((N : ℝ) + 1) := Real.Gamma_pos_of_pos hy
    have hrp : 0 < ((N : ℝ) + 1) ^ c := Real.rpow_pos_of_pos hy c
    have hg := gautschi_lower hy hc0 hc1
    have h2 : ((N : ℝ) + 1) + 1 = (N : ℝ) + 2 := by ring
    rw [h2] at hg
    rw [div_mul_eq_div_div, le_div_iff₀ hrp]
    exact hg
  have hhi : ∀ N : ℕ,
      Real.Gamma ((N : ℝ) + 1 + c) / (Real.Gamma ((N : ℝ) + 1) * ((N : ℝ) + 1) ^ c) ≤ 1 := by
    intro N
    have hy : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hG : 0 < Real.Gamma ((N : ℝ) + 1) := Real.Gamma_pos_of_pos hy
    have hrp : 0 < ((N : ℝ) + 1) ^ c := Real.rpow_pos_of_pos hy c
    rw [div_le_one (mul_pos hG hrp)]
    exact Gamma_add_le_mul_rpow hy hc0 hc1
  have hlim_lo : Tendsto (fun N : ℕ => ((N : ℝ) + 1) / ((N : ℝ) + 2)) atTop (𝓝 1) := by
    have h1 : (fun N : ℕ => ((N : ℝ) + 1) / ((N : ℝ) + 2)) =
        fun N : ℕ => (1 : ℝ) - 1 / ((N : ℝ) + 2) := by
      ext N; have hN2 : (N : ℝ) + 2 ≠ 0 := by positivity
      field_simp; ring
    rw [h1]
    have hzero : Tendsto (fun N : ℕ => (1 : ℝ) / ((N : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun N => by
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
    simpa using tendsto_const_nhds.sub hzero
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim_lo tendsto_const_nhds hlo hhi

/-- Shift invariance of the Gauss ratio limit `c ↦ c - 1`. -/
lemma tendsto_Gamma_shift_div_sub_one {c : ℝ}
    (hc : Tendsto (fun N : ℕ => Real.Gamma ((N : ℝ) + 1 + c) / (Real.Gamma ((N : ℝ) + 1) * ((N : ℝ) + 1) ^ c))
      atTop (𝓝 1)) :
    Tendsto (fun N : ℕ => Real.Gamma ((N : ℝ) + 1 + (c - 1)) / (Real.Gamma ((N : ℝ) + 1) * ((N : ℝ) + 1) ^ (c - 1)))
      atTop (𝓝 1) := by
  have heq : ∀ᶠ N : ℕ in atTop,
      (((N : ℝ) + 1) / ((N : ℝ) + c)) *
        (Real.Gamma ((N : ℝ) + 1 + c) / (Real.Gamma ((N : ℝ) + 1) * ((N : ℝ) + 1) ^ c)) =
      Real.Gamma ((N : ℝ) + 1 + (c - 1)) / (Real.Gamma ((N : ℝ) + 1) * ((N : ℝ) + 1) ^ (c - 1)) := by
    filter_upwards [eventually_gt_atTop (Nat.ceil |c| + 2)] with N hN
    have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hNc : (N : ℝ) + c ≠ 0 := by
      have habs : |c| < (N : ℝ) := lt_of_le_of_lt (Nat.le_ceil |c|) (by exact_mod_cast (by omega : Nat.ceil |c| < N))
      linarith [(abs_lt.mp habs).1]
    have h1 : (N : ℝ) + 1 + c = ((N : ℝ) + c) + 1 := by ring
    have h2 : (N : ℝ) + 1 + (c - 1) = (N : ℝ) + c := by ring
    have hGN : Real.Gamma ((N : ℝ) + 1) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hN1)
    have hrp : ((N : ℝ) + 1) ^ c ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hN1 c)
    rw [h2, h1, Real.Gamma_add_one hNc, Real.rpow_sub hN1, Real.rpow_one]
    field_simp
  have hlin : Tendsto (fun N : ℕ => ((N : ℝ) + 1) / ((N : ℝ) + c)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun N : ℕ => ((N : ℝ) + c) / ((N : ℝ) + 1)) atTop (𝓝 1) := by
      have h2 : (fun N : ℕ => ((N : ℝ) + c) / ((N : ℝ) + 1)) =
          fun N : ℕ => (1 : ℝ) + (c - 1) * (1 / ((N : ℝ) + 1)) := by
        ext N
        have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
        field_simp
        ring
      rw [h2]
      have hmul : Tendsto (fun N : ℕ => (c - 1) * (1 / ((N : ℝ) + 1))) atTop (𝓝 ((c - 1) * 0)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (c - 1)
      have hadd := hmul.const_add (1 : ℝ)
      simpa using hadd
    have hinv' := hinv.inv₀ one_ne_zero
    simpa [inv_div] using hinv'
  have hprod : Tendsto (fun N : ℕ => (((N : ℝ) + 1) / ((N : ℝ) + c)) *
      (Real.Gamma ((N : ℝ) + 1 + c) / (Real.Gamma ((N : ℝ) + 1) * ((N : ℝ) + 1) ^ c))) atTop (𝓝 (1 * 1)) :=
    hlin.mul hc
  rw [mul_one] at hprod
  exact hprod.congr' heq

/-- Gauss ratio limit for any `c ∈ [-1, 1]`. -/
lemma tendsto_Gamma_shift_div {c : ℝ} (hc0 : -1 ≤ c) (hc1 : c ≤ 1) :
    Tendsto (fun N : ℕ => Real.Gamma ((N : ℝ) + 1 + c) / (Real.Gamma ((N : ℝ) + 1) * ((N : ℝ) + 1) ^ c))
      atTop (𝓝 1) := by
  by_cases h : 0 ≤ c
  · exact tendsto_Gamma_shift_div_unit h hc1
  · push Not at h
    have h1 := tendsto_Gamma_shift_div_unit (c := c + 1) (by linarith) (by linarith)
    simpa [add_sub_cancel_right] using tendsto_Gamma_shift_div_sub_one h1

/-- Identity `wzB x 0 = OMA.S_mo_508845.S (x + 1)` for `x > -1/4`. -/
lemma wzB_zero (x : ℝ) (hx : -1/4 < x) :
    wzB x 0 = OMA.S_mo_508845.S (x + 1) := by
  have hQ1 : wzQ x 1 = 2 * (2 * x + 1) * (x + 1) ^ 2 * (145 * (x + 1) ^ 2 - 104 * (x + 1) + 18) := by
    unfold wzQ; ring
  unfold wzB wzA OMA.S_mo_508845.S
  have h2x1 : 2 * x + 1 ≠ 0 := by linarith
  have h3x2 : 3 * x + 2 ≠ 0 := by linarith
  have h3x3 : 3 * x + 3 ≠ 0 := by linarith
  have hG2 : Real.Gamma (2 * x + 1) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by linarith))
  have hG3 : Real.Gamma (3 * x + 2) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by linarith))
  have harg2 : 2 * (x + 1) - 1 = 2 * x + 1 := by ring
  have harg3 : 3 * (x + 1) = (3 * x + 2) + 1 := by ring
  rw [harg2, harg3, Real.Gamma_add_one h3x2]
  simp only [Nat.cast_zero, zero_add]
  have hadd : 2 * x + 0 + 1 = 2 * x + 1 := by ring
  have hadd3 : 3 * x + 0 + 2 = 3 * x + 2 := by ring
  have hadd4 : 3 * x + 0 + 3 = 3 * x + 3 := by ring
  rw [hadd, hadd3, hadd4, hQ1]
  have h3x3' : 3 * x + 3 = 3 * (x + 1) := by ring
  rw [h3x3']
  have hx1 : x + 1 ≠ 0 := by linarith
  field_simp
  ring

private lemma wz_poly_identity (x t : ℝ) :
    2 * (x + 1) * (2 * x + 1) * (3 * x + t + 1) ^ 2 * (3 * x + t + 2) ^ 2 * (3 * x + t + 3) ^ 2 -
      (x + 1) ^ 4 * ((2 * x + t + 1) * (2 * x + t)) ^ 2 =
    (x + 1) * (3 * x + t + 3) ^ 2 * wzQ x t -
      (x + 1) * (2 * x + t) ^ 2 * wzQ x (t + 1) := by
  unfold wzQ; ring

private lemma wz_rat_identity (x t : ℝ)
    (hx1 : x + 1 ≠ 0) (h2x1 : 2 * x + 1 ≠ 0)
    (h3xt1 : 3 * x + t + 1 ≠ 0) (h3xt2 : 3 * x + t + 2 ≠ 0) (h3xt3 : 3 * x + t + 3 ≠ 0) :
    1 - (x + 1) ^ 4 * ((2 * x + t + 1) * (2 * x + t)) ^ 2 /
        ((2 * x + 2) * (2 * x + 1) * ((3 * x + t + 3) * (3 * x + t + 2) * (3 * x + t + 1)) ^ 2) =
    wzQ x t / (2 * (2 * x + 1) * (3 * x + t + 1) ^ 2 * (3 * x + t + 2) ^ 2) -
    wzQ x (t + 1) / (2 * (2 * x + 1) * (3 * x + t + 2) ^ 2 * (3 * x + t + 3) ^ 2) *
      ((2 * x + t) ^ 2 / (3 * x + t + 1) ^ 2) := by
  have hD : 2 * (x + 1) * (2 * x + 1) * (3 * x + t + 1) ^ 2 * (3 * x + t + 2) ^ 2 * (3 * x + t + 3) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hx1) h2x1)
      (pow_ne_zero 2 h3xt1)) (pow_ne_zero 2 h3xt2)) (pow_ne_zero 2 h3xt3)
  apply mul_left_cancel₀ hD
  have hL : 2 * (x + 1) * (2 * x + 1) * (3 * x + t + 1) ^ 2 * (3 * x + t + 2) ^ 2 * (3 * x + t + 3) ^ 2 *
      (1 - (x + 1) ^ 4 * ((2 * x + t + 1) * (2 * x + t)) ^ 2 /
        ((2 * x + 2) * (2 * x + 1) * ((3 * x + t + 3) * (3 * x + t + 2) * (3 * x + t + 1)) ^ 2)) =
      2 * (x + 1) * (2 * x + 1) * (3 * x + t + 1) ^ 2 * (3 * x + t + 2) ^ 2 * (3 * x + t + 3) ^ 2 -
        (x + 1) ^ 4 * ((2 * x + t + 1) * (2 * x + t)) ^ 2 := by
    have e : (2 * x + 2) * (2 * x + 1) * ((3 * x + t + 3) * (3 * x + t + 2) * (3 * x + t + 1)) ^ 2 =
        2 * (x + 1) * (2 * x + 1) * (3 * x + t + 1) ^ 2 * (3 * x + t + 2) ^ 2 * (3 * x + t + 3) ^ 2 := by ring
    rw [e, mul_sub, mul_one, mul_div_cancel₀ _ hD]
  have hR : 2 * (x + 1) * (2 * x + 1) * (3 * x + t + 1) ^ 2 * (3 * x + t + 2) ^ 2 * (3 * x + t + 3) ^ 2 *
      (wzQ x t / (2 * (2 * x + 1) * (3 * x + t + 1) ^ 2 * (3 * x + t + 2) ^ 2) -
       wzQ x (t + 1) / (2 * (2 * x + 1) * (3 * x + t + 2) ^ 2 * (3 * x + t + 3) ^ 2) *
         ((2 * x + t) ^ 2 / (3 * x + t + 1) ^ 2)) =
      (x + 1) * (3 * x + t + 3) ^ 2 * wzQ x t -
        (x + 1) * (2 * x + t) ^ 2 * wzQ x (t + 1) := by
    set Q0 := wzQ x t
    set Q1 := wzQ x (t + 1)
    have hd1 : 2 * (2 * x + 1) * (3 * x + t + 1) ^ 2 * (3 * x + t + 2) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h2x1) (pow_ne_zero 2 h3xt1)) (pow_ne_zero 2 h3xt2)
    have hd2 : 2 * (2 * x + 1) * (3 * x + t + 2) ^ 2 * (3 * x + t + 3) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h2x1) (pow_ne_zero 2 h3xt2)) (pow_ne_zero 2 h3xt3)
    have hd3 : (3 * x + t + 1) ^ 2 ≠ 0 := pow_ne_zero 2 h3xt1
    have e1 : 2 * (x + 1) * (2 * x + 1) * (3 * x + t + 1) ^ 2 * (3 * x + t + 2) ^ 2 * (3 * x + t + 3) ^ 2 =
        ((x + 1) * (3 * x + t + 3) ^ 2) * (2 * (2 * x + 1) * (3 * x + t + 1) ^ 2 * (3 * x + t + 2) ^ 2) := by ring
    have e2 : 2 * (x + 1) * (2 * x + 1) * (3 * x + t + 1) ^ 2 * (3 * x + t + 2) ^ 2 * (3 * x + t + 3) ^ 2 =
        (x + 1) * (2 * (2 * x + 1) * (3 * x + t + 2) ^ 2 * (3 * x + t + 3) ^ 2 * (3 * x + t + 1) ^ 2) := by ring
    rw [mul_sub]
    congr 1
    · rw [e1, mul_assoc, mul_div_cancel₀ _ hd1]
    · rw [e2, div_mul_div_comm, mul_assoc, mul_div_cancel₀ _ (mul_ne_zero hd2 hd3)]; ring
  rw [hL, hR, wz_poly_identity x t]

private lemma wzA_x_add_one (x : ℝ) (hx : -1/4 < x) (k : ℕ) :
    wzA (x + 1) k =
      ((x + 1) ^ 4 * ((2 * x + ((k : ℝ) + 1) + 1) * (2 * x + ((k : ℝ) + 1))) ^ 2 /
        ((2 * x + 2) * (2 * x + 1) *
          ((3 * x + ((k : ℝ) + 1) + 3) * (3 * x + ((k : ℝ) + 1) + 2) * (3 * x + ((k : ℝ) + 1) + 1)) ^ 2)) *
        wzA x k := by
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hx1 : x + 1 ≠ 0 := by linarith
  have h2x1 : 2 * x + 1 ≠ 0 := by linarith
  have h2x2 : 2 * x + 2 ≠ 0 := by linarith
  have h2xt : 2 * x + ((k : ℝ) + 1) ≠ 0 := by linarith
  have h2xt1 : 2 * x + ((k : ℝ) + 1) + 1 ≠ 0 := by linarith
  have h3xt1 : 3 * x + ((k : ℝ) + 1) + 1 ≠ 0 := by linarith
  have h3xt2 : 3 * x + ((k : ℝ) + 1) + 2 ≠ 0 := by linarith
  have h3xt3 : 3 * x + ((k : ℝ) + 1) + 3 ≠ 0 := by linarith
  have hG2x1 : Real.Gamma (2 * x + 1) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by linarith))
  have hG3xt1 : Real.Gamma (3 * x + ((k : ℝ) + 1) + 1) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by linarith))
  unfold wzA
  have ea : 2 * x + (k : ℝ) + 1 = 2 * x + ((k : ℝ) + 1) := by ring
  have eb : 3 * x + (k : ℝ) + 2 = 3 * x + ((k : ℝ) + 1) + 1 := by ring
  have e1 : x + 1 + 1 = (x + 1) + 1 := rfl
  have e2 : 2 * (x + 1) + 1 = (2 * x + 2) + 1 := by ring
  have e2' : 2 * x + 2 = (2 * x + 1) + 1 := by ring
  have e3 : 2 * (x + 1) + (k : ℝ) + 1 = (2 * x + ((k : ℝ) + 1) + 1) + 1 := by ring
  have e3' : 2 * x + ((k : ℝ) + 1) + 1 = (2 * x + ((k : ℝ) + 1)) + 1 := rfl
  have e4 : 3 * (x + 1) + (k : ℝ) + 2 = (3 * x + ((k : ℝ) + 1) + 3) + 1 := by ring
  have e4' : 3 * x + ((k : ℝ) + 1) + 3 = (3 * x + ((k : ℝ) + 1) + 2) + 1 := by ring
  have e4'' : 3 * x + ((k : ℝ) + 1) + 2 = (3 * x + ((k : ℝ) + 1) + 1) + 1 := by ring
  rw [ea, eb, e1, Real.Gamma_add_one hx1, e2, Real.Gamma_add_one h2x2, e2', Real.Gamma_add_one h2x1,
      e3, Real.Gamma_add_one h2xt1, e3', Real.Gamma_add_one h2xt,
      e4, Real.Gamma_add_one h3xt3, e4', Real.Gamma_add_one h3xt2, e4'', Real.Gamma_add_one h3xt1]
  set G1 := Real.Gamma (x + 1)
  set G2 := Real.Gamma (2 * x + 1)
  set G3 := Real.Gamma (2 * x + ((k : ℝ) + 1))
  set G4 := Real.Gamma (3 * x + ((k : ℝ) + 1) + 1)
  field_simp

private lemma wzA_k_add_one (x : ℝ) (hx : -1/4 < x) (k : ℕ) :
    wzA x (k + 1) = ((2 * x + ((k : ℝ) + 1)) ^ 2 / (3 * x + ((k : ℝ) + 1) + 1) ^ 2) * wzA x k := by
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have h2xt : 2 * x + ((k : ℝ) + 1) ≠ 0 := by linarith
  have h3xt1 : 3 * x + ((k : ℝ) + 1) + 1 ≠ 0 := by linarith
  have hG2x1 : Real.Gamma (2 * x + 1) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by linarith))
  have hG3xt1 : Real.Gamma (3 * x + ((k : ℝ) + 1) + 1) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by linarith))
  unfold wzA
  have ea : 2 * x + (k : ℝ) + 1 = 2 * x + ((k : ℝ) + 1) := by ring
  have eb : 3 * x + (k : ℝ) + 2 = 3 * x + ((k : ℝ) + 1) + 1 := by ring
  have e1 : 2 * x + ↑(k + 1) + 1 = (2 * x + ((k : ℝ) + 1)) + 1 := by push_cast; ring
  have e2 : 3 * x + ↑(k + 1) + 2 = (3 * x + ((k : ℝ) + 1) + 1) + 1 := by push_cast; ring
  rw [ea, eb, e1, Real.Gamma_add_one h2xt, e2, Real.Gamma_add_one h3xt1]
  set G1 := Real.Gamma (x + 1)
  set G2 := Real.Gamma (2 * x + 1)
  set G3 := Real.Gamma (2 * x + ((k : ℝ) + 1))
  set G4 := Real.Gamma (3 * x + ((k : ℝ) + 1) + 1)
  field_simp

/-- Core 1-step WZ identity: `wzA x k - wzA (x + 1) k = wzB x k - wzB x (k + 1)` for `x > -1/4`. -/
lemma wz_step (x : ℝ) (hx : -1/4 < x) (k : ℕ) :
    wzA x k - wzA (x + 1) k = wzB x k - wzB x (k + 1) := by
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hx1 : x + 1 ≠ 0 := by linarith
  have h2x1 : 2 * x + 1 ≠ 0 := by linarith
  have h3xt1 : 3 * x + ((k : ℝ) + 1) + 1 ≠ 0 := by linarith
  have h3xt2 : 3 * x + ((k : ℝ) + 1) + 2 ≠ 0 := by linarith
  have h3xt3 : 3 * x + ((k : ℝ) + 1) + 3 ≠ 0 := by linarith
  have hA_x1 := wzA_x_add_one x hx k
  have hA_k1 := wzA_k_add_one x hx k
  have hB0 : wzB x k =
      wzQ x ((k : ℝ) + 1) /
        (2 * (2 * x + 1) * (3 * x + ((k : ℝ) + 1) + 1) ^ 2 * (3 * x + ((k : ℝ) + 1) + 2) ^ 2) *
        wzA x k := by
    unfold wzB
    have eb : 3 * x + (k : ℝ) + 2 = 3 * x + ((k : ℝ) + 1) + 1 := by ring
    have ec : 3 * x + (k : ℝ) + 3 = 3 * x + ((k : ℝ) + 1) + 2 := by ring
    rw [eb, ec]
  have hB1 : wzB x (k + 1) =
      wzQ x (((k : ℝ) + 1) + 1) /
        (2 * (2 * x + 1) * (3 * x + ((k : ℝ) + 1) + 2) ^ 2 * (3 * x + ((k : ℝ) + 1) + 3) ^ 2) *
        ((2 * x + ((k : ℝ) + 1)) ^ 2 / (3 * x + ((k : ℝ) + 1) + 1) ^ 2) * wzA x k := by
    unfold wzB
    rw [hA_k1]
    have e1 : (↑(k + 1) : ℝ) + 1 = ((k : ℝ) + 1) + 1 := by push_cast; ring
    have e2 : 3 * x + ↑(k + 1) + 2 = 3 * x + ((k : ℝ) + 1) + 2 := by push_cast; ring
    have e3 : 3 * x + ↑(k + 1) + 3 = 3 * x + ((k : ℝ) + 1) + 3 := by push_cast; ring
    rw [e1, e2, e3, ← mul_assoc]
  rw [hA_x1, hB0, hB1]
  have hpoly := wz_rat_identity x ((k : ℝ) + 1) hx1 h2x1 h3xt1 h3xt2 h3xt3
  have hL1 : wzA x k -
      (x + 1) ^ 4 * ((2 * x + ((k : ℝ) + 1) + 1) * (2 * x + ((k : ℝ) + 1))) ^ 2 /
        ((2 * x + 2) * (2 * x + 1) *
          ((3 * x + ((k : ℝ) + 1) + 3) * (3 * x + ((k : ℝ) + 1) + 2) * (3 * x + ((k : ℝ) + 1) + 1)) ^ 2) * wzA x k =
      (1 - (x + 1) ^ 4 * ((2 * x + ((k : ℝ) + 1) + 1) * (2 * x + ((k : ℝ) + 1))) ^ 2 /
        ((2 * x + 2) * (2 * x + 1) *
          ((3 * x + ((k : ℝ) + 1) + 3) * (3 * x + ((k : ℝ) + 1) + 2) * (3 * x + ((k : ℝ) + 1) + 1)) ^ 2)) * wzA x k := by
    rw [sub_mul, one_mul]
  have hR1 : wzQ x ((k : ℝ) + 1) /
        (2 * (2 * x + 1) * (3 * x + ((k : ℝ) + 1) + 1) ^ 2 * (3 * x + ((k : ℝ) + 1) + 2) ^ 2) * wzA x k -
      wzQ x (((k : ℝ) + 1) + 1) /
        (2 * (2 * x + 1) * (3 * x + ((k : ℝ) + 1) + 2) ^ 2 * (3 * x + ((k : ℝ) + 1) + 3) ^ 2) *
        ((2 * x + ((k : ℝ) + 1)) ^ 2 / (3 * x + ((k : ℝ) + 1) + 1) ^ 2) * wzA x k =
      (wzQ x ((k : ℝ) + 1) /
        (2 * (2 * x + 1) * (3 * x + ((k : ℝ) + 1) + 1) ^ 2 * (3 * x + ((k : ℝ) + 1) + 2) ^ 2) -
       wzQ x (((k : ℝ) + 1) + 1) /
        (2 * (2 * x + 1) * (3 * x + ((k : ℝ) + 1) + 2) ^ 2 * (3 * x + ((k : ℝ) + 1) + 3) ^ 2) *
         ((2 * x + ((k : ℝ) + 1)) ^ 2 / (3 * x + ((k : ℝ) + 1) + 1) ^ 2)) * wzA x k := by
    rw [sub_mul]
  rw [hL1, hR1, hpoly]

/-- Factor `wzA x k` into `prefactorC x * prodTermM x k`. -/
lemma wzA_eq_prefactorC_mul_prodTermM (x : ℝ) (hx : -1/4 < x) (k : ℕ) :
    wzA x k = prefactorC x * prodTermM x k := by
  have hG2 : Real.Gamma (2 * x + 1) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by linarith))
  have hG3 : Real.Gamma (3 * x + 1) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by linarith))
  have hprod : ∀ m : ℕ,
      Real.Gamma (2 * x + (m : ℝ) + 1) / Real.Gamma (3 * x + (m : ℝ) + 1) =
      (Real.Gamma (2 * x + 1) / Real.Gamma (3 * x + 1)) *
        ∏ j ∈ Finset.range m, ((1 + 2 * x / ((j : ℝ) + 1)) / (1 + 3 * x / ((j : ℝ) + 1))) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, ← mul_assoc, ← ih]
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have h2m : 2 * x + (m : ℝ) + 1 ≠ 0 := by linarith
      have h3m : 3 * x + (m : ℝ) + 1 ≠ 0 := by linarith
      have e1 : 2 * x + ↑(m + 1) + 1 = (2 * x + (m : ℝ) + 1) + 1 := by push_cast; ring
      have e2 : 3 * x + ↑(m + 1) + 1 = (3 * x + (m : ℝ) + 1) + 1 := by push_cast; ring
      rw [e1, e2, Real.Gamma_add_one h2m, Real.Gamma_add_one h3m]
      have hG3m : Real.Gamma (3 * x + (m : ℝ) + 1) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by linarith))
      field_simp
      ring
  unfold wzA prefactorC prodTermM
  have h3k : 3 * x + (k : ℝ) + 1 ≠ 0 := by linarith
  have h3k' : (k : ℝ) + 1 + 3 * x = 3 * x + (k : ℝ) + 1 := by ring
  have hG3k : Real.Gamma (3 * x + (k : ℝ) + 1) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by linarith))
  have e3 : 3 * x + (k : ℝ) + 2 = (3 * x + (k : ℝ) + 1) + 1 := by ring
  rw [e3, Real.Gamma_add_one h3k, h3k']
  have hsq := congrArg (fun u => u ^ 2) (hprod k)
  simp only [div_pow, mul_pow] at hsq
  calc 2 * Real.Gamma (x + 1) ^ 4 * Real.Gamma (2 * x + ↑k + 1) ^ 2 /
        (Real.Gamma (2 * x + 1) * ((3 * x + ↑k + 1) * Real.Gamma (3 * x + ↑k + 1)) ^ 2)
      = (2 * Real.Gamma (x + 1) ^ 4 / (Real.Gamma (2 * x + 1) * (3 * x + ↑k + 1) ^ 2)) *
          (Real.Gamma (2 * x + ↑k + 1) ^ 2 / Real.Gamma (3 * x + ↑k + 1) ^ 2) := by
          field_simp
    _ = (2 * Real.Gamma (x + 1) ^ 4 / (Real.Gamma (2 * x + 1) * (3 * x + ↑k + 1) ^ 2)) *
          (Real.Gamma (2 * x + 1) ^ 2 / Real.Gamma (3 * x + 1) ^ 2 *
            (∏ j ∈ Finset.range k, ((1 + 2 * x / ((j : ℝ) + 1)) / (1 + 3 * x / ((j : ℝ) + 1)))) ^ 2) := by
          rw [hsq]
    _ = 2 * Real.Gamma (x + 1) ^ 4 * Real.Gamma (2 * x + 1) / Real.Gamma (3 * x + 1) ^ 2 *
          (1 / (3 * x + ↑k + 1) ^ 2 *
            (∏ j ∈ Finset.range k, ((1 + 2 * x / ((j : ℝ) + 1)) / (1 + 3 * x / ((j : ℝ) + 1)))) ^ 2) := by
          field_simp

/-- Positivity of `wzA x k` for `x > -1/4`. -/
lemma wzA_pos (x : ℝ) (hx : -1/4 < x) (k : ℕ) : 0 < wzA x k := by
  unfold wzA
  have h1 : 0 < Real.Gamma (x + 1) := Real.Gamma_pos_of_pos (by linarith)
  have h2 : 0 < Real.Gamma (2 * x + (k : ℝ) + 1) := Real.Gamma_pos_of_pos (by linarith)
  have h3 : 0 < Real.Gamma (2 * x + 1) := Real.Gamma_pos_of_pos (by linarith)
  have h4 : 0 < Real.Gamma (3 * x + (k : ℝ) + 2) := Real.Gamma_pos_of_pos (by linarith)
  positivity

/-- Asymptotic power bound on `wzA x k`: for `x > -1/4`, there is `C ≥ 0` such that
`wzA x k ≤ C * ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ))`. -/
lemma wzA_le_const_div_rpow (x : ℝ) (hx : -1/4 < x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, wzA x k ≤ C * ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
  have h4x : 0 < 4 * x + 1 := by linarith
  -- Write `u = k + 1`; expand `u^3 * (u + (3x+1))^4 - (u + 1)^3 * (u + 2x)^4` in powers of `u`:
  --   `u^3 * (u^4 + 4 a u^3 + 6 a^2 u^2 + 4 a^3 u + a^4)`
  -- `- (u^3 + 3 u^2 + 3 u + 1) * (u^4 + 4 b u^3 + 6 b^2 u^2 + 4 b^3 u + b^4)`
  -- Leading `u^6` coeff: `4a - (4b + 3) = 4(3x+1) - (8x+3) = 4x + 1 > 0`!
  have hev : ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      ((k : ℝ) + 2) ^ 3 * (2 * x + (k : ℝ) + 1) ^ 4 ≤
      ((k : ℝ) + 1) ^ 3 * (3 * x + (k : ℝ) + 2) ^ 4 := by
    let a : ℝ := 3 * x + 1
    let b : ℝ := 2 * x
    let c1 : ℝ := 6 * a ^ 2 - (6 * b ^ 2 + 12 * b + 3)
    let c2 : ℝ := 4 * a ^ 3 - (4 * b ^ 3 + 18 * b ^ 2 + 12 * b + 1)
    let c3 : ℝ := a ^ 4 - (b ^ 4 + 12 * b ^ 3 + 18 * b ^ 2 + 4 * b)
    let c4 : ℝ := -(3 * b ^ 4 + 12 * b ^ 3 + 6 * b ^ 2)
    let c5 : ℝ := -(3 * b ^ 4 + 4 * b ^ 3)
    let c6 : ℝ := -b ^ 4
    have hlim : Tendsto (fun k : ℕ =>
        (((k : ℝ) + 1) ^ 3 * (3 * x + (k : ℝ) + 2) ^ 4 -
         ((k : ℝ) + 2) ^ 3 * (2 * x + (k : ℝ) + 1) ^ 4) / ((k : ℝ) + 1) ^ 6)
        atTop (𝓝 (4 * x + 1)) := by
      have hexp : ∀ k : ℕ,
          (((k : ℝ) + 1) ^ 3 * (3 * x + (k : ℝ) + 2) ^ 4 -
           ((k : ℝ) + 2) ^ 3 * (2 * x + (k : ℝ) + 1) ^ 4) / ((k : ℝ) + 1) ^ 6 =
          (4 * x + 1) +
          c1 * (1 / ((k : ℝ) + 1)) +
          c2 * (1 / ((k : ℝ) + 1)) ^ 2 +
          c3 * (1 / ((k : ℝ) + 1)) ^ 3 +
          c4 * (1 / ((k : ℝ) + 1)) ^ 4 +
          c5 * (1 / ((k : ℝ) + 1)) ^ 5 +
          c6 * (1 / ((k : ℝ) + 1)) ^ 6 := by
        intro k
        have hk : (k : ℝ) + 1 ≠ 0 := by positivity
        simp only [a, b, c1, c2, c3, c4, c5, c6]
        field_simp
        ring
      simp_rw [hexp]
      have hz : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h1 := hz.const_mul c1
      have h2 := (hz.pow 2).const_mul c2
      have h3 := (hz.pow 3).const_mul c3
      have h4 := (hz.pow 4).const_mul c4
      have h5 := (hz.pow 5).const_mul c5
      have h6 := (hz.pow 6).const_mul c6
      have htot := ((((((tendsto_const_nhds (x := 4 * x + 1)).add h1).add h2).add h3).add h4).add h5).add h6
      simpa using htot
    have hpos := hlim.eventually (Ioi_mem_nhds h4x)
    rw [Filter.eventually_atTop] at hpos
    rcases hpos with ⟨K, hK⟩
    refine ⟨K, fun k hk => ?_⟩
    have hdiv := hK k hk
    have hden : (0 : ℝ) < ((k : ℝ) + 1) ^ 6 := by positivity
    have hnum : 0 < ((k : ℝ) + 1) ^ 3 * (3 * x + (k : ℝ) + 2) ^ 4 -
        ((k : ℝ) + 2) ^ 3 * (2 * x + (k : ℝ) + 1) ^ 4 :=
      (div_pos_iff_of_pos_right hden).mp hdiv
    linarith
  rcases hev with ⟨K, hK⟩
  have hstep : ∀ k : ℕ, K ≤ k →
      wzA x (k + 1) * ((k : ℝ) + 2) ^ (3 / 2 : ℝ) ≤ wzA x k * ((k : ℝ) + 1) ^ (3 / 2 : ℝ) := by
    intro k hk
    have hratio : wzA x (k + 1) = ((2 * x + (k : ℝ) + 1) ^ 2 / (3 * x + (k : ℝ) + 2) ^ 2) * wzA x k := by
      unfold wzA
      have h2k : 2 * x + (k : ℝ) + 1 ≠ 0 := by linarith
      have h3k : 3 * x + (k : ℝ) + 2 ≠ 0 := by linarith
      have e1 : 2 * x + ↑(k + 1) + 1 = (2 * x + (k : ℝ) + 1) + 1 := by push_cast; ring
      have e2 : 3 * x + ↑(k + 1) + 2 = (3 * x + (k : ℝ) + 2) + 1 := by push_cast; ring
      rw [e1, e2, Real.Gamma_add_one h2k, Real.Gamma_add_one h3k]
      have hG2 : Real.Gamma (2 * x + 1) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by linarith))
      have hG3 : Real.Gamma (3 * x + (k : ℝ) + 2) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by linarith))
      field_simp
    rw [hratio, mul_assoc, mul_comm (wzA x k), ← mul_assoc, mul_comm (wzA x k)]
    refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (wzA_pos x hx k))
    have hsq : (((2 * x + (k : ℝ) + 1) ^ 2 / (3 * x + (k : ℝ) + 2) ^ 2) * ((k : ℝ) + 2) ^ (3 / 2 : ℝ)) ^ 2 ≤
        (((k : ℝ) + 1) ^ (3 / 2 : ℝ)) ^ 2 := by
      rw [mul_pow, div_pow, ← pow_mul, ← pow_mul,
          ← Real.rpow_natCast (((k : ℝ) + 2) ^ (3 / 2 : ℝ)) 2,
          ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (k : ℝ) + 2),
          ← Real.rpow_natCast (((k : ℝ) + 1) ^ (3 / 2 : ℝ)) 2,
          ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
      norm_num
      have h3pos : 0 < 3 * x + (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < (3 * x + (k : ℝ) + 2) ^ 4)]
      linarith [hK k hk]
    have hnn1 : 0 ≤ ((2 * x + (k : ℝ) + 1) ^ 2 / (3 * x + (k : ℝ) + 2) ^ 2) * ((k : ℝ) + 2) ^ (3 / 2 : ℝ) := by positivity
    have hnn2 : 0 ≤ ((k : ℝ) + 1) ^ (3 / 2 : ℝ) := by positivity
    nlinarith [sq_nonneg (((2 * x + (k : ℝ) + 1) ^ 2 / (3 * x + (k : ℝ) + 2) ^ 2) * ((k : ℝ) + 2) ^ (3 / 2 : ℝ) - ((k : ℝ) + 1) ^ (3 / 2 : ℝ))]
  have hmono : ∀ m : ℕ, wzA x (K + m) * ((K + m : ℕ) + 1 : ℝ) ^ (3 / 2 : ℝ) ≤
      wzA x K * ((K : ℝ) + 1) ^ (3 / 2 : ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 := hstep (K + m) (Nat.le_add_right K m)
      have he1 : ((K + (m + 1) : ℕ) : ℝ) + 1 = ((K + m : ℕ) : ℝ) + 2 := by push_cast; ring
      rw [he1]
      exact le_trans h1 ih
  set f : ℕ → ℝ := fun k => wzA x k * ((k : ℝ) + 1) ^ (3 / 2 : ℝ)
  set C : ℝ := (Finset.range (K + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos K)⟩ f
  refine ⟨C, ?_, fun k => ?_⟩
  · have h0 : f 0 ≤ C := Finset.le_sup' f (Finset.mem_range.mpr (Nat.succ_pos K))
    have hp : 0 ≤ f 0 := by simp only [f]; have := wzA_pos x hx 0; positivity
    linarith
  · have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [Real.rpow_neg (le_of_lt hk1), ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hk1 (3 / 2 : ℝ))]
    by_cases hkK : k ≤ K
    · exact Finset.le_sup' f (Finset.mem_range.mpr (Nat.lt_succ_of_le hkK))
    · push Not at hkK
      have hm : k = K + (k - K) := (Nat.add_sub_cancel' (le_of_lt hkK)).symm
      calc wzA x k * ((k : ℝ) + 1) ^ (3 / 2 : ℝ)
          = wzA x (K + (k - K)) * ((K + (k - K) : ℕ) + 1 : ℝ) ^ (3 / 2 : ℝ) := by
              conv_lhs => rw [hm]
        _ ≤ f K := hmono (k - K)
        _ ≤ C := Finset.le_sup' f (Finset.mem_range.mpr (Nat.lt_succ_self K))

/-- `wzA x` is summable for all `x > -1/4`. -/
lemma summable_wzA (x : ℝ) (hx : -1/4 < x) : Summable (wzA x) := by
  rcases wzA_le_const_div_rpow x hx with ⟨C, _, hC⟩
  have hbase : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ))) := by
    have h1 : Summable (fun k : ℕ => 1 / (k : ℝ) ^ (3 / 2 : ℝ)) :=
      Real.summable_one_div_nat_rpow.mpr (by norm_num)
    have h2 := h1.comp_injective Nat.succ_injective
    refine h2.congr fun k => ?_
    simp only [Function.comp_apply, Nat.cast_succ, one_div, Real.rpow_neg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
  exact Summable.of_nonneg_of_le (fun k => le_of_lt (wzA_pos x hx k)) hC (hbase.mul_left C)

/-- `wzB x k → 0` as `k → ∞` for `x > -1/4`. -/
lemma tendsto_wzB_zero (x : ℝ) (hx : -1/4 < x) :
    Tendsto (fun k : ℕ => wzB x k) atTop (𝓝 0) := by
  rcases wzA_le_const_div_rpow x hx with ⟨C, _, hC⟩
  have hrat : Tendsto (fun k : ℕ =>
      wzQ x ((k : ℝ) + 1) / (2 * (2 * x + 1) * (3 * x + (k : ℝ) + 2) ^ 2 * (3 * x + (k : ℝ) + 3) ^ 2 * ((k : ℝ) + 1)))
      atTop (𝓝 (1 / (2 * x + 1))) := by
    have hnum : Tendsto (fun k : ℕ => wzQ x ((k : ℝ) + 1) / ((k : ℝ) + 1) ^ 5) atTop (𝓝 2) := by
      have hexp : ∀ k : ℕ, wzQ x ((k : ℝ) + 1) / ((k : ℝ) + 1) ^ 5 =
          2 + (31 * x + 13) * (1 / ((k : ℝ) + 1)) +
          (192 * x ^ 2 + 162 * x + 32) * (1 / ((k : ℝ) + 1)) ^ 2 +
          (596 * x ^ 3 + 762 * x ^ 2 + 307 * x + 39) * (1 / ((k : ℝ) + 1)) ^ 3 +
          (928 * x ^ 4 + 1600 * x ^ 3 + 984 * x ^ 2 + 256 * x + 24) * (1 / ((k : ℝ) + 1)) ^ 4 +
          (580 * x ^ 5 + 1266 * x ^ 4 + 1060 * x ^ 3 + 430 * x ^ 2 + 88 * x + 8) * (1 / ((k : ℝ) + 1)) ^ 5 := by
        intro k; unfold wzQ; have hk : (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp; ring
      simp_rw [hexp]
      have hz : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h1 := hz.const_mul (31 * x + 13)
      have h2 := (hz.pow 2).const_mul (192 * x ^ 2 + 162 * x + 32)
      have h3 := (hz.pow 3).const_mul (596 * x ^ 3 + 762 * x ^ 2 + 307 * x + 39)
      have h4 := (hz.pow 4).const_mul (928 * x ^ 4 + 1600 * x ^ 3 + 984 * x ^ 2 + 256 * x + 24)
      have h5 := (hz.pow 5).const_mul (580 * x ^ 5 + 1266 * x ^ 4 + 1060 * x ^ 3 + 430 * x ^ 2 + 88 * x + 8)
      have htot := (((((tendsto_const_nhds (x := (2 : ℝ))).add h1).add h2).add h3).add h4).add h5
      simpa using htot
    have hden : Tendsto (fun k : ℕ =>
        2 * (2 * x + 1) * ((3 * x + (k : ℝ) + 2) / ((k : ℝ) + 1)) ^ 2 *
          ((3 * x + (k : ℝ) + 3) / ((k : ℝ) + 1)) ^ 2) atTop (𝓝 (2 * (2 * x + 1))) := by
      have ha : Tendsto (fun k : ℕ => (3 * x + (k : ℝ) + 2) / ((k : ℝ) + 1)) atTop (𝓝 1) := by
        have e : (fun k : ℕ => (3 * x + (k : ℝ) + 2) / ((k : ℝ) + 1)) =
            fun k : ℕ => 1 + (3 * x + 1) * (1 / ((k : ℝ) + 1)) := by
          ext k
          have hk : (k : ℝ) + 1 ≠ 0 := by positivity
          field_simp
          ring
        rw [e]
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (3 * x + 1)).const_add (1 : ℝ)
      have hb : Tendsto (fun k : ℕ => (3 * x + (k : ℝ) + 3) / ((k : ℝ) + 1)) atTop (𝓝 1) := by
        have e : (fun k : ℕ => (3 * x + (k : ℝ) + 3) / ((k : ℝ) + 1)) =
            fun k : ℕ => 1 + (3 * x + 2) * (1 / ((k : ℝ) + 1)) := by
          ext k
          have hk : (k : ℝ) + 1 ≠ 0 := by positivity
          field_simp
          ring
        rw [e]
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (3 * x + 2)).const_add (1 : ℝ)
      simpa using ((ha.pow 2).const_mul (2 * (2 * x + 1))).mul (hb.pow 2)
    have hdiv := hnum.div hden (by linarith : 2 * (2 * x + 1) ≠ 0)
    have hsimp : (2 : ℝ) / (2 * (2 * x + 1)) = 1 / (2 * x + 1) := by
      have : 2 * x + 1 ≠ 0 := by linarith
      field_simp
    rw [hsimp] at hdiv
    refine hdiv.congr fun k => ?_
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    have h2x1 : 2 * x + 1 ≠ 0 := by linarith
    have h3k2 : 3 * x + (k : ℝ) + 2 ≠ 0 := by linarith
    have h3k3 : 3 * x + (k : ℝ) + 3 ≠ 0 := by linarith
    simp only [Pi.div_apply]
    field_simp
  have hkA : Tendsto (fun k : ℕ => ((k : ℝ) + 1) * wzA x k) atTop (𝓝 0) := by
    have hpow : Tendsto (fun k : ℕ => C * ((k : ℝ) + 1) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ => ((k : ℝ) + 1) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
        have := tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)
        exact this.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using h0.const_mul C
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow (fun k => ?_) (fun k => ?_)
    · exact le_of_lt (mul_pos (by positivity) (wzA_pos x hx k))
    · have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      calc ((k : ℝ) + 1) * wzA x k
          ≤ ((k : ℝ) + 1) * (C * ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left (hC k) (le_of_lt hk1)
        _ = C * (((k : ℝ) + 1) ^ (1 : ℝ) * ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ))) := by
            rw [Real.rpow_one]; ring
        _ = C * ((k : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
            rw [← Real.rpow_add hk1]; norm_num
  have hprod := hrat.mul hkA
  simp only [mul_zero] at hprod
  refine hprod.congr fun k => ?_
  unfold wzB
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- One-step telescoped sum: `OMA.S_mo_508845.S (x + 1) = (∑' k, wzA x k) - (∑' k, wzA (x + 1) k)`. -/
lemma S_eq_tsum_wzA_sub (x : ℝ) (hx : -1/4 < x) :
    OMA.S_mo_508845.S (x + 1) = (∑' k : ℕ, wzA x k) - (∑' k : ℕ, wzA (x + 1) k) := by
  have hs0 := summable_wzA x hx
  have hs1 := summable_wzA (x + 1) (by linarith)
  have hsub := hs0.sub hs1
  have hsum : HasSum (fun k => wzA x k - wzA (x + 1) k) (wzB x 0) := by
    rw [hasSum_iff_tendsto_nat_of_summable_norm hsub.norm]
    have htele : ∀ K : ℕ, ∑ k ∈ Finset.range K, (wzA x k - wzA (x + 1) k) = wzB x 0 - wzB x K := by
      intro K
      induction K with
      | zero => simp
      | succ K ih =>
        rw [Finset.sum_range_succ, ih, wz_step x hx K]
        ring
    simp_rw [htele]
    simpa using tendsto_const_nhds.sub (tendsto_wzB_zero x hx)
  rw [← wzB_zero x hx, ← hsum.tsum_eq, hs0.tsum_sub hs1]

/-- Geometric decay in `n`: for `y ≥ 1/2` and any `k : ℕ`, `wzA (y + 1) k ≤ (1 / 2) * wzA y k`. -/
lemma wzA_add_one_le_half (y : ℝ) (hy : 1/2 ≤ y) (k : ℕ) :
    wzA (y + 1) k ≤ (1 / 2) * wzA y k := by
  have hy' : -1/4 < y := by linarith
  set t : ℝ := (k : ℝ) + 1
  have ht : 1 ≤ t := by simp only [t]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hy1 : y + 1 ≠ 0 := by linarith
  have h2y1 : 2 * y + 1 ≠ 0 := by linarith
  have h2y2 : 2 * y + 2 ≠ 0 := by linarith
  have h2yt : 2 * y + t ≠ 0 := by linarith
  have h2yt1 : 2 * y + t + 1 ≠ 0 := by linarith
  have h3yt1 : 3 * y + t + 1 ≠ 0 := by linarith
  have h3yt2 : 3 * y + t + 2 ≠ 0 := by linarith
  have h3yt3 : 3 * y + t + 3 ≠ 0 := by linarith
  have hG2 : Real.Gamma (2 * y + 1) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by linarith))
  have hG3 : Real.Gamma (3 * y + t + 1) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by linarith))
  have hrat : wzA (y + 1) k =
      ((y + 1) ^ 4 * ((2 * y + t + 1) * (2 * y + t)) ^ 2 /
        ((2 * y + 2) * (2 * y + 1) * ((3 * y + t + 3) * (3 * y + t + 2) * (3 * y + t + 1)) ^ 2)) *
        wzA y k := by
    unfold wzA
    have e1 : y + 1 + 1 = (y + 1) + 1 := rfl
    have e2 : 2 * (y + 1) + 1 = (2 * y + 2) + 1 := by ring
    have e2' : 2 * y + 2 = (2 * y + 1) + 1 := by ring
    have e3 : 2 * (y + 1) + (k : ℝ) + 1 = (2 * y + t + 1) + 1 := by simp only [t]; ring
    have e3' : 2 * y + t + 1 = (2 * y + t) + 1 := rfl
    have e4 : 3 * (y + 1) + (k : ℝ) + 2 = (3 * y + t + 3) + 1 := by simp only [t]; ring
    have e4' : 3 * y + t + 3 = (3 * y + t + 2) + 1 := by ring
    have e4'' : 3 * y + t + 2 = (3 * y + t + 1) + 1 := by ring
    have e5 : 2 * y + (k : ℝ) + 1 = 2 * y + t := by simp only [t]; ring
    have e6 : 3 * y + (k : ℝ) + 2 = 3 * y + t + 1 := by simp only [t]; ring
    rw [e1, Real.Gamma_add_one hy1, e2, Real.Gamma_add_one h2y2, e2', Real.Gamma_add_one h2y1,
        e3, Real.Gamma_add_one h2yt1, e3', Real.Gamma_add_one h2yt,
        e4, Real.Gamma_add_one h3yt3, e4', Real.Gamma_add_one h3yt2, e4'', Real.Gamma_add_one h3yt1,
        e5, e6]
    field_simp
  rw [hrat]
  refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (wzA_pos y hy' k))
  have hden : 0 < (2 * y + 2) * (2 * y + 1) * ((3 * y + t + 3) * (3 * y + t + 2) * (3 * y + t + 1)) ^ 2 := by positivity
  rw [div_le_iff₀ hden]
  have h1 : (2 * y + t) ^ 2 ≤ (3 * y + t + 1) ^ 2 := by nlinarith
  have h2 : (2 * y + t + 1) ^ 2 ≤ (3 * y + t + 2) ^ 2 := by nlinarith
  have h3 : (y + 1) ^ 3 ≤ (2 * y + 1) * (3 * y + t + 3) ^ 2 := by
    have h3a : (3 * y + 4) ^ 2 ≤ (3 * y + t + 3) ^ 2 := by nlinarith
    have h3b : (y + 1) ^ 3 ≤ (2 * y + 1) * (3 * y + 4) ^ 2 := by
      have hd : (2 * y + 1) * (3 * y + 4) ^ 2 - (y + 1) ^ 3 =
          17 * y ^ 3 + 54 * y ^ 2 + 53 * y + 15 := by ring
      have hy0 : 0 ≤ y := by linarith
      have : 0 ≤ 17 * y ^ 3 + 54 * y ^ 2 + 53 * y + 15 := by positivity
      linarith
    have h2y1_nn : 0 ≤ 2 * y + 1 := by linarith
    nlinarith
  have h12 : ((2 * y + t + 1) * (2 * y + t)) ^ 2 ≤ ((3 * y + t + 2) * (3 * y + t + 1)) ^ 2 := by
    rw [mul_pow, mul_pow]
    exact mul_le_mul h2 h1 (by positivity) (by positivity)
  have hprod := mul_le_mul h3 h12 (by positivity) (by positivity)
  have h4 : (y + 1) ^ 4 = (1 / 2 : ℝ) * (2 * y + 2) * (y + 1) ^ 3 := by ring
  nlinarith

/-- Main theorem of Module 1: for all `x > -1/4`,
`∑_{n ≥ 0} S (x + n + 1) = prefactorC x * ∑' k, prodTermM x k`. -/
theorem hasSum_S_eq_wzA (x : ℝ) (hx : -1/4 < x) :
    HasSum (fun n : ℕ => OMA.S_mo_508845.S (x + (n : ℝ) + 1)) (∑' k : ℕ, wzA x k) := by
  have hS_nonneg : ∀ n : ℕ, 0 ≤ OMA.S_mo_508845.S (x + (n : ℝ) + 1) := by
    intro n
    unfold OMA.S_mo_508845.S
    set y : ℝ := x + (n : ℝ) + 1
    have hy : 3 / 4 < y := by simp only [y]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hpoly : 0 < 145 * y ^ 2 - 104 * y + 18 := by
      have : 145 * y ^ 2 - 104 * y + 18 = 145 * (y - 52 / 145) ^ 2 - 94 / 145 := by ring
      nlinarith
    have hG1 : 0 < Real.Gamma (2 * y - 1) := Real.Gamma_pos_of_pos (by linarith)
    have hG2 : 0 < Real.Gamma y := Real.Gamma_pos_of_pos (by linarith)
    have hG3 : 0 < Real.Gamma (3 * y) := Real.Gamma_pos_of_pos (by linarith)
    positivity
  rw [hasSum_iff_tendsto_nat_of_nonneg hS_nonneg]
  have htele : ∀ N : ℕ, ∑ n ∈ Finset.range N, OMA.S_mo_508845.S (x + (n : ℝ) + 1) =
      (∑' k : ℕ, wzA x k) - (∑' k : ℕ, wzA (x + (N : ℝ)) k) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have hstep := S_eq_tsum_wzA_sub (x + (N : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) N])
      have harg : x + (N : ℝ) + 1 = x + ↑(N + 1) := by push_cast; ring
      rw [← harg, hstep]
      ring
  simp_rw [htele]
  have htail : Tendsto (fun N : ℕ => ∑' k : ℕ, wzA (x + (N : ℝ)) k) atTop (𝓝 0) := by
    have hbound : ∀ m : ℕ, ∑' k : ℕ, wzA (x + 1 + (m : ℝ)) k ≤ (1 / 2 : ℝ) ^ m * (∑' k : ℕ, wzA (x + 1) k) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hstep : ∑' k : ℕ, wzA (x + 1 + ↑(m + 1)) k ≤ (1 / 2 : ℝ) * ∑' k : ℕ, wzA (x + 1 + (m : ℝ)) k := by
          have e : x + 1 + ↑(m + 1) = (x + 1 + (m : ℝ)) + 1 := by push_cast; ring
          rw [e, ← tsum_mul_left]
          exact (summable_wzA _ (by linarith [Nat.cast_nonneg (α := ℝ) m])).tsum_le_tsum
            (wzA_add_one_le_half (x + 1 + (m : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) m]))
            ((summable_wzA _ (by linarith [Nat.cast_nonneg (α := ℝ) m])).mul_left (1 / 2))
        calc ∑' k : ℕ, wzA (x + 1 + ↑(m + 1)) k
            ≤ (1 / 2 : ℝ) * ∑' k : ℕ, wzA (x + 1 + (m : ℝ)) k := hstep
          _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ m * ∑' k : ℕ, wzA (x + 1) k) :=
              mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = (1 / 2 : ℝ) ^ (m + 1) * ∑' k : ℕ, wzA (x + 1) k := by rw [pow_succ']; ring
    have hgeom : Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ (N - 1) * (∑' k : ℕ, wzA (x + 1) k)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have h1 : Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ (N - 1)) atTop (𝓝 0) :=
        h0.comp (tendsto_sub_atTop_nat 1)
      simpa using h1.mul_const (∑' k : ℕ, wzA (x + 1) k)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgeom
      (Eventually.of_forall fun N => tsum_nonneg fun k => le_of_lt (wzA_pos (x + (N : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) N]) k))
      ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have e : x + (N : ℝ) = x + 1 + ↑(N - 1) := by
      have : (N : ℝ) = 1 + ↑(N - 1) := by exact_mod_cast (Nat.add_sub_cancel' hN).symm
      linarith
    rw [e]
    exact hbound (N - 1)
  simpa using tendsto_const_nhds.sub htail

theorem hasSum_S_eq_prefactorC_mul_tsum (x : ℝ) (hx : -1/4 < x) :
    HasSum (fun n : ℕ => OMA.S_mo_508845.S (x + (n : ℝ) + 1))
      (prefactorC x * ∑' k : ℕ, prodTermM x k) := by
  have h := hasSum_S_eq_wzA x hx
  have heq : (∑' k : ℕ, wzA x k) = prefactorC x * ∑' k : ℕ, prodTermM x k := by
    rw [← tsum_mul_left]
    congr 1; ext k
    exact wzA_eq_prefactorC_mul_prodTermM x hx k
  rwa [heq] at h


/-! ## Section 2: MZV Stuffle, Shuffle, FDS, RDS1, and Duality -/



/-- A composition `c = [s₁, ..., s_d]` represents `∑_{n₁ > ... > n_d ≥ 1} 1 / (n₁^{s₁} ⋯ n_d^{s_d})`.
The empty composition `[]` represents `1`. -/
abbrev Comp := List ℕ

/-- Valid composition: every entry is `≥ 1`. -/
def ValidComp : Comp → Prop
  | [] => True
  | s :: rest => 1 ≤ s ∧ ValidComp rest

/-- Convergent composition: either `[]` or `s₁ ≥ 2` and the tail is valid. -/
def ConvComp : Comp → Prop
  | [] => True
  | s :: rest => 2 ≤ s ∧ ValidComp rest

lemma ConvComp.valid {c : Comp} (hc : ConvComp c) : ValidComp c := by
  cases c with
  | nil => trivial
  | cons s rest => exact ⟨by have := hc.1; omega, hc.2⟩

/-- Computable Boolean check for `ValidComp`. -/
def isValidComp : Comp → Bool
  | [] => true
  | s :: rest => decide (1 ≤ s) && isValidComp rest

/-- Computable Boolean check for `ConvComp`. -/
def isConvComp : Comp → Bool
  | [] => true
  | s :: rest => decide (2 ≤ s) && isValidComp rest

lemma isValidComp_iff (c : Comp) : isValidComp c = true ↔ ValidComp c := by
  induction c with
  | nil => simp [isValidComp, ValidComp]
  | cons s rest ih => simp [isValidComp, ValidComp, ih]

lemma isConvComp_iff (c : Comp) : isConvComp c = true ↔ ConvComp c := by
  cases c with
  | nil => simp [isConvComp, ConvComp]
  | cons s rest => simp [isConvComp, ConvComp, isValidComp_iff]

/-- Finite partial MZV sum `mzvTail [s₁, ..., s_d] N = ∑_{N > n₁ > ... > n_d ≥ 1} 1/(n₁^{s₁} ⋯ n_d^{s_d})`. -/
noncomputable def mzvTail : Comp → ℕ → ℝ
  | [], _ => 1
  | s :: rest, N => ∑ n ∈ Finset.Ico 1 N, (1 / (n : ℝ) ^ s) * mzvTail rest n

lemma mzvTail_nonneg (c : Comp) (N : ℕ) : 0 ≤ mzvTail c N := by
  induction c generalizing N with
  | nil => simp [mzvTail]
  | cons s rest ih =>
    simp only [mzvTail]
    exact Finset.sum_nonneg fun n _ => mul_nonneg (by positivity) (ih n)

lemma mzvTail_zero (s : ℕ) (rest : Comp) : mzvTail (s :: rest) 0 = 0 := by
  simp [mzvTail]

lemma mzvTail_one (s : ℕ) (rest : Comp) : mzvTail (s :: rest) 1 = 0 := by
  simp [mzvTail]

lemma mzvTail_succ (s : ℕ) (rest : Comp) (N : ℕ) :
    mzvTail (s :: rest) (N + 1) =
      mzvTail (s :: rest) N + if 1 ≤ N then (1 / (N : ℝ) ^ s) * mzvTail rest N else 0 := by
  simp only [mzvTail]
  by_cases hN : 1 ≤ N
  · rw [Finset.sum_Ico_succ_top hN, if_pos hN]
  · have hN0 : N = 0 := by omega
    subst hN0
    simp

lemma mzvTail_succ_pos (s : ℕ) (rest : Comp) (N : ℕ) (hN : 1 ≤ N) :
    mzvTail (s :: rest) (N + 1) = mzvTail (s :: rest) N + (1 / (N : ℝ) ^ s) * mzvTail rest N := by
  rw [mzvTail_succ, if_pos hN]

lemma mzvTail_mono (c : Comp) : Monotone (mzvTail c) := by
  cases c with
  | nil => intro a b _; simp [mzvTail]
  | cons s rest =>
    refine monotone_nat_of_le_succ fun N => ?_
    rw [mzvTail_succ]
    split_ifs
    · have : 0 ≤ (1 / (N : ℝ) ^ s) * mzvTail rest N := mul_nonneg (by positivity) (mzvTail_nonneg rest N)
      linarith
    · linarith

/-- Harmonic number `harm N = ∑_{1 ≤ n < N} 1/n`. -/
noncomputable def harm (N : ℕ) : ℝ := ∑ n ∈ Finset.Ico 1 N, (1 / (n : ℝ))

lemma harm_nonneg (N : ℕ) : 0 ≤ harm N :=
  Finset.sum_nonneg fun _ _ => by positivity

lemma harm_mono : Monotone harm := by
  refine monotone_nat_of_le_succ fun N => ?_
  unfold harm
  by_cases h : 1 ≤ N
  · rw [Finset.sum_Ico_succ_top h]; linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]
  · have : N = 0 := by omega
    subst this; simp

lemma mzvTail_le_harm_pow {c : Comp} (hc : ValidComp c) (N : ℕ) :
    mzvTail c N ≤ harm N ^ c.length := by
  induction c generalizing N with
  | nil => simp [mzvTail]
  | cons s rest ih =>
    rcases hc with ⟨hs, hrest⟩
    simp only [mzvTail, List.length_cons, pow_succ']
    calc ∑ n ∈ Finset.Ico 1 N, (1 / (n : ℝ) ^ s) * mzvTail rest n
        ≤ ∑ n ∈ Finset.Ico 1 N, (1 / (n : ℝ)) * harm N ^ rest.length := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
          have hnN : n ≤ N := le_of_lt (Finset.mem_Ico.mp hn).2
          have h1 : 1 / (n : ℝ) ^ s ≤ 1 / (n : ℝ) := by
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
            have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
            have hpow : (n : ℝ) ≤ (n : ℝ) ^ s := by
              simpa using pow_le_pow_right₀ hn_ge hs
            exact one_div_le_one_div_of_le hn_pos hpow
          have h2 : mzvTail rest n ≤ harm N ^ rest.length :=
            le_trans (ih hrest n) (pow_le_pow_left₀ (harm_nonneg n) (harm_mono hnN) rest.length)
          exact mul_le_mul h1 h2 (mzvTail_nonneg rest n) (by positivity)
      _ = harm N * harm N ^ rest.length := by rw [← Finset.sum_mul]; rfl

/-- Elementary sub-polynomial bound: for `0 < α ≤ 1`, `harm N ≤ (2 / α) * (N : ℝ) ^ α`. -/
lemma harm_le_rpow {α : ℝ} (hα : 0 < α) (N : ℕ) :
    harm N ≤ (2 / α) * (N : ℝ) ^ α := by
  induction N with
  | zero => simp [harm]; positivity
  | succ N ih =>
    by_cases hN : N = 0
    · subst hN; simp [harm]; positivity
    · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN
      have hNr : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
      have hN1pos : (0 : ℝ) < (N : ℝ) + 1 := by linarith
      unfold harm at ih ⊢
      rw [Finset.sum_Ico_succ_top hN1]
      -- Show `1 / N ≤ (2 / α) * ((N + 1)^α - N^α)`!
      have hlog : 1 / ((N : ℝ) + 1) ≤ Real.log (((N : ℝ) + 1) / (N : ℝ)) := by
        have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (N : ℝ) / ((N : ℝ) + 1) by positivity)
        have h2 : Real.log ((N : ℝ) / ((N : ℝ) + 1)) = -Real.log (((N : ℝ) + 1) / (N : ℝ)) := by
          rw [← Real.log_inv, inv_div]
        have h3 : (N : ℝ) / ((N : ℝ) + 1) - 1 = -(1 / ((N : ℝ) + 1)) := by
          field_simp; ring
        linarith
      have hhalf : 1 / (2 * (N : ℝ)) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le hN1pos (by linarith)
      have hexp : 1 + α * (1 / (2 * (N : ℝ))) ≤ (((N : ℝ) + 1) / (N : ℝ)) ^ α := by
        rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < ((N : ℝ) + 1) / (N : ℝ)), mul_comm _ α]
        calc 1 + α * (1 / (2 * (N : ℝ)))
            ≤ α * Real.log (((N : ℝ) + 1) / (N : ℝ)) + 1 := by nlinarith
          _ ≤ Real.exp (α * Real.log (((N : ℝ) + 1) / (N : ℝ))) := Real.add_one_le_exp _
      have hNpow_ge : (1 : ℝ) ≤ (N : ℝ) ^ α := Real.one_le_rpow hNr (le_of_lt hα)
      have hstep : α * (1 / (2 * (N : ℝ))) ≤ ((N : ℝ) + 1) ^ α - (N : ℝ) ^ α := by
        have hmul : (N : ℝ) ^ α * (α * (1 / (2 * (N : ℝ)))) ≤
            (N : ℝ) ^ α * ((((N : ℝ) + 1) / (N : ℝ)) ^ α - 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have hdiv : (N : ℝ) ^ α * ((((N : ℝ) + 1) / (N : ℝ)) ^ α - 1) =
            ((N : ℝ) + 1) ^ α - (N : ℝ) ^ α := by
          rw [mul_sub, mul_one, Real.div_rpow (le_of_lt hN1pos) (le_of_lt hNpos)]
          have : (N : ℝ) ^ α ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hNpos α)
          field_simp
        have hge : α * (1 / (2 * (N : ℝ))) ≤ (N : ℝ) ^ α * (α * (1 / (2 * (N : ℝ)))) := by
          nlinarith [show (0 : ℝ) ≤ α * (1 / (2 * (N : ℝ))) by positivity]
        linarith
      have hstep2 : 1 / (N : ℝ) ≤ (2 / α) * (((N : ℝ) + 1) ^ α - (N : ℝ) ^ α) := by
        have : (2 / α) * (α * (1 / (2 * (N : ℝ)))) = 1 / (N : ℝ) := by field_simp
        have := mul_le_mul_of_nonneg_left hstep (by positivity : (0 : ℝ) ≤ 2 / α)
        linarith
      push_cast
      linarith

/-- For any valid composition `c`, `mzvTail c N ≤ C * (N : ℝ) ^ (1 / 4 : ℝ)` for some `C ≥ 0`. -/
lemma mzvTail_le_rpow_quarter {c : Comp} (hc : ValidComp c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, mzvTail c N ≤ C * ((N : ℝ) + 1) ^ (1 / 4 : ℝ) := by
  by_cases hd : c.length = 0
  · refine ⟨1, by norm_num, fun N => ?_⟩
    have hc0 : c = [] := List.eq_nil_of_length_eq_zero hd
    subst hc0
    simp only [mzvTail, one_mul]
    exact Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) N]) (by norm_num)
  · set d : ℕ := c.length
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
    set α : ℝ := 1 / (4 * (d : ℝ))
    have hα : 0 < α := by positivity
    refine ⟨(2 / α) ^ d, by positivity, fun N => ?_⟩
    have h1 := mzvTail_le_harm_pow hc N
    have h2 := pow_le_pow_left₀ (harm_nonneg N) (harm_le_rpow hα N) d
    rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ α) d, ← Real.rpow_mul (Nat.cast_nonneg N)] at h2
    have hexp : α * (d : ℝ) = 1 / 4 := by
      simp only [α]
      have hd0 : (d : ℝ) ≠ 0 := by positivity
      field_simp
    rw [hexp] at h2
    have hmono : (N : ℝ) ^ (1 / 4 : ℝ) ≤ ((N : ℝ) + 1) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg N) (by linarith) (by norm_num)
    exact le_trans (le_trans h1 h2) (mul_le_mul_of_nonneg_left hmono (by positivity))

/-- Convergent multiple zeta value `mzv c`. -/
noncomputable def mzv : Comp → ℝ
  | [] => 1
  | s :: rest => ∑' n : ℕ, (1 / ((n : ℝ) + 1) ^ s) * mzvTail rest (n + 1)

lemma summable_mzv_term {s : ℕ} {rest : Comp} (hs : 2 ≤ s) (hrest : ValidComp rest) :
    Summable (fun n : ℕ => (1 / ((n : ℝ) + 1) ^ s) * mzvTail rest (n + 1)) := by
  rcases mzvTail_le_rpow_quarter hrest with ⟨C, hC0, hC⟩
  have hbase : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-(7 / 4 : ℝ))) := by
    have h1 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ (7 / 4 : ℝ)) :=
      Real.summable_one_div_nat_rpow.mpr (by norm_num)
    exact (h1.comp_injective Nat.succ_injective).congr fun n => by
      simp only [Function.comp_apply, Nat.cast_succ, one_div, Real.rpow_neg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
  -- Also `((n + 1) + 1)^(1/4) ≤ 2^(1/4) * (n + 1)^(1/4)`
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (mzvTail_nonneg rest (n + 1))) ?_
    (hbase.mul_left (C * 2 ^ (1 / 4 : ℝ)))
  intro n
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hpow2 : ((n : ℝ) + 1) ^ (2 : ℕ) ≤ ((n : ℝ) + 1) ^ s :=
    pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) hs
  have hinv : 1 / ((n : ℝ) + 1) ^ s ≤ 1 / ((n : ℝ) + 1) ^ (2 : ℕ) :=
    one_div_le_one_div_of_le (by positivity) hpow2
  have htail : mzvTail rest (n + 1) ≤ C * 2 ^ (1 / 4 : ℝ) * ((n : ℝ) + 1) ^ (1 / 4 : ℝ) := by
    have h := hC (n + 1)
    have h2 : (((n + 1 : ℕ) : ℝ) + 1) ≤ 2 * ((n : ℝ) + 1) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
    have h3 : (((n + 1 : ℕ) : ℝ) + 1) ^ (1 / 4 : ℝ) ≤ (2 * ((n : ℝ) + 1)) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h2 (by norm_num)
    rw [Real.mul_rpow (by norm_num) (le_of_lt hn1)] at h3
    calc mzvTail rest (n + 1) ≤ C * (((n + 1 : ℕ) : ℝ) + 1) ^ (1 / 4 : ℝ) := h
      _ ≤ C * (2 ^ (1 / 4 : ℝ) * ((n : ℝ) + 1) ^ (1 / 4 : ℝ)) := mul_le_mul_of_nonneg_left h3 hC0
      _ = C * 2 ^ (1 / 4 : ℝ) * ((n : ℝ) + 1) ^ (1 / 4 : ℝ) := by ring
  calc (1 / ((n : ℝ) + 1) ^ s) * mzvTail rest (n + 1)
      ≤ (1 / ((n : ℝ) + 1) ^ (2 : ℕ)) * (C * 2 ^ (1 / 4 : ℝ) * ((n : ℝ) + 1) ^ (1 / 4 : ℝ)) :=
        mul_le_mul hinv htail (mzvTail_nonneg rest (n + 1)) (by positivity)
    _ = C * 2 ^ (1 / 4 : ℝ) * (((n : ℝ) + 1) ^ (1 / 4 : ℝ) * ((n : ℝ) + 1) ^ (-(2 : ℝ))) := by
        rw [Real.rpow_neg (le_of_lt hn1), Real.rpow_two]; ring
    _ = C * 2 ^ (1 / 4 : ℝ) * ((n : ℝ) + 1) ^ (-(7 / 4 : ℝ)) := by
        rw [← Real.rpow_add hn1]; norm_num

lemma mzvTail_eq_sum_range (s : ℕ) (rest : Comp) (N : ℕ) :
    mzvTail (s :: rest) (N + 1) =
      ∑ n ∈ Finset.range N, (1 / ((n : ℝ) + 1) ^ s) * mzvTail rest (n + 1) := by
  induction N with
  | zero => simp [mzvTail]
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih, mzvTail_succ_pos s rest (N + 1) (Nat.succ_pos N)]
    push_cast; rfl

lemma tendsto_mzvTail {c : Comp} (hc : ConvComp c) :
    Tendsto (mzvTail c) atTop (𝓝 (mzv c)) := by
  cases c with
  | nil => simp [mzvTail, mzv]
  | cons s rest =>
    rcases hc with ⟨hs, hrest⟩
    have hsum : HasSum (fun n : ℕ => (1 / ((n : ℝ) + 1) ^ s) * mzvTail rest (n + 1)) (mzv (s :: rest)) :=
      (summable_mzv_term hs hrest).hasSum
    have ht : Tendsto (fun N : ℕ => mzvTail (s :: rest) (N + 1)) atTop (𝓝 (mzv (s :: rest))) := by
      simp_rw [mzvTail_eq_sum_range]
      exact hsum.tendsto_sum_nat
    exact (tendsto_add_atTop_iff_nat 1).mp ht

lemma mzvTail_le_mzv {c : Comp} (hc : ConvComp c) (N : ℕ) : mzvTail c N ≤ mzv c :=
  ge_of_tendsto (tendsto_mzvTail hc) (eventually_atTop.mpr ⟨N, fun _ h => mzvTail_mono c h⟩)

/-- Stuffle (quasi-shuffle) product of compositions (as a multiset represented by a list). -/
def stuffle : Comp → Comp → List Comp
  | [], b => [b]
  | a, [] => [a]
  | x :: xs, y :: ys =>
      (stuffle xs (y :: ys)).map (x :: ·) ++
      (stuffle (x :: xs) ys).map (y :: ·) ++
      (stuffle xs ys).map ((x + y) :: ·)

lemma stuffle_valid {a b : Comp} (ha : ValidComp a) (hb : ValidComp b) :
    ∀ c ∈ stuffle a b, ValidComp c := by
  match a, b with
  | [], b => intro c hc; simp only [stuffle, List.mem_singleton] at hc; rwa [hc]
  | x :: xs, [] => intro c hc; simp only [stuffle, List.mem_singleton] at hc; rwa [hc]
  | x :: xs, y :: ys =>
    intro c hc
    simp only [stuffle, List.mem_append, List.mem_map] at hc
    rcases hc with (⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩) | ⟨d, hd, rfl⟩
    · exact ⟨ha.1, stuffle_valid ha.2 hb d hd⟩
    · exact ⟨hb.1, stuffle_valid ha hb.2 d hd⟩
    · exact ⟨by have := ha.1; have := hb.1; omega, stuffle_valid ha.2 hb.2 d hd⟩

lemma stuffle_conv {a b : Comp} (ha : ConvComp a) (hb : ConvComp b) :
    ∀ c ∈ stuffle a b, ConvComp c := by
  match a, b with
  | [], b => intro c hc; simp only [stuffle, List.mem_singleton] at hc; rwa [hc]
  | x :: xs, [] => intro c hc; simp only [stuffle, List.mem_singleton] at hc; rwa [hc]
  | x :: xs, y :: ys =>
    intro c hc
    simp only [stuffle, List.mem_append, List.mem_map] at hc
    rcases hc with (⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩) | ⟨d, hd, rfl⟩
    · exact ⟨ha.1, stuffle_valid ha.2 hb.valid d hd⟩
    · exact ⟨hb.1, stuffle_valid ha.valid hb.2 d hd⟩
    · exact ⟨by have := ha.1; have := hb.1; omega, stuffle_valid ha.2 hb.2 d hd⟩

/-- Finite stuffle identity at EVERY `N : ℕ` (by pure induction on `N`, valid for ALL `a, b`!). -/
theorem mzvTail_mul_eq_stuffle (a b : Comp) (N : ℕ) :
    mzvTail a N * mzvTail b N = ((stuffle a b).map (fun c => mzvTail c N)).sum := by
  match a, b with
  | [], b => simp [mzvTail, stuffle]
  | x :: xs, [] => simp [mzvTail, stuffle]
  | x :: xs, y :: ys =>
    induction N with
    | zero =>
      simp only [mzvTail_zero, zero_mul]
      have h0 : ∀ c ∈ stuffle (x :: xs) (y :: ys), mzvTail c 0 = 0 := by
        intro c hc
        simp only [stuffle, List.mem_append, List.mem_map] at hc
        rcases hc with (⟨d, _, rfl⟩ | ⟨d, _, rfl⟩) | ⟨d, _, rfl⟩ <;> simp [mzvTail_zero]
      symm
      exact List.sum_eq_zero fun r hr => by
        rcases List.mem_map.mp hr with ⟨c, hc, rfl⟩
        exact h0 c hc
    | succ N ih =>
      by_cases hN : 1 ≤ N
      · rw [mzvTail_succ_pos x xs N hN, mzvTail_succ_pos y ys N hN]
        have h1 := mzvTail_mul_eq_stuffle xs (y :: ys) N
        have h2 := mzvTail_mul_eq_stuffle (x :: xs) ys N
        have h3 := mzvTail_mul_eq_stuffle xs ys N
        have hpow : (1 / (N : ℝ) ^ x) * (1 / (N : ℝ) ^ y) = 1 / (N : ℝ) ^ (x + y) := by
          rw [pow_add]; ring
        have hmap_succ : ∀ (s : ℕ) (L : List Comp),
            (L.map (fun d => mzvTail (s :: d) (N + 1))).sum =
            (L.map (fun d => mzvTail (s :: d) N)).sum +
              (1 / (N : ℝ) ^ s) * (L.map (fun d => mzvTail d N)).sum := by
          intro s L
          induction L with
          | nil => simp
          | cons d ds ihL =>
            simp only [List.map_cons, List.sum_cons, mzvTail_succ_pos s d N hN, ihL]
            ring
        simp only [stuffle, List.map_append, List.sum_append, List.map_map, Function.comp_def]
        rw [hmap_succ x, hmap_succ y, hmap_succ (x + y)]
        simp only [stuffle, List.map_append, List.sum_append, List.map_map, Function.comp_def] at ih
        rw [← h1, ← h2, ← h3]
        calc (mzvTail (x :: xs) N + 1 / (N : ℝ) ^ x * mzvTail xs N) *
              (mzvTail (y :: ys) N + 1 / (N : ℝ) ^ y * mzvTail ys N)
            = mzvTail (x :: xs) N * mzvTail (y :: ys) N +
              (1 / (N : ℝ) ^ x) * (mzvTail xs N * mzvTail (y :: ys) N) +
              (1 / (N : ℝ) ^ y) * (mzvTail (x :: xs) N * mzvTail ys N) +
              ((1 / (N : ℝ) ^ x) * (1 / (N : ℝ) ^ y)) * (mzvTail xs N * mzvTail ys N) := by ring
          _ = _ := by rw [ih, hpow]; ring
      · have hN0 : N = 0 := by omega
        subst hN0
        simp only [zero_add, mzvTail_one, zero_mul]
        have h1 : ∀ c ∈ stuffle (x :: xs) (y :: ys), mzvTail c 1 = 0 := by
          intro c hc
          simp only [stuffle, List.mem_append, List.mem_map] at hc
          rcases hc with (⟨d, _, rfl⟩ | ⟨d, _, rfl⟩) | ⟨d, _, rfl⟩ <;> simp [mzvTail_one]
        symm
        exact List.sum_eq_zero fun r hr => by
          rcases List.mem_map.mp hr with ⟨c, hc, rfl⟩
          exact h1 c hc

/-- Convergent stuffle product theorem: `mzv a * mzv b = ((stuffle a b).map mzv).sum`. -/
theorem mzv_mul_eq_stuffle {a b : Comp} (ha : ConvComp a) (hb : ConvComp b) :
    mzv a * mzv b = ((stuffle a b).map mzv).sum := by
  have hlhs : Tendsto (fun N => mzvTail a N * mzvTail b N) atTop (𝓝 (mzv a * mzv b)) :=
    (tendsto_mzvTail ha).mul (tendsto_mzvTail hb)
  have hrhs : Tendsto (fun N => ((stuffle a b).map (fun c => mzvTail c N)).sum)
      atTop (𝓝 (((stuffle a b).map mzv).sum)) := by
    have hgen : ∀ (L : List Comp), (∀ c ∈ L, ConvComp c) →
        Tendsto (fun N => (L.map (fun c => mzvTail c N)).sum) atTop (𝓝 ((L.map mzv).sum)) := by
      intro L hL
      induction L with
      | nil => simp
      | cons c cs ih =>
        simp only [List.map_cons, List.sum_cons]
        exact (tendsto_mzvTail (hL c List.mem_cons_self)).add
          (ih fun d hd => hL d (List.mem_cons_of_mem c hd))
    exact hgen (stuffle a b) (stuffle_conv ha hb)
  have heq : (fun N => mzvTail a N * mzvTail b N) =
      (fun N => ((stuffle a b).map (fun c => mzvTail c N)).sum) := by
    ext N; exact mzvTail_mul_eq_stuffle a b N
  rw [heq] at hlhs
  exact tendsto_nhds_unique hlhs hrhs

/-! ### Power series `mzvPow`, words, shuffle, and duality (pure 1D power series + MVT!) -/

/-- Generating power series `mzvPow [s₁, ..., s_d] x = ∑_{n ≥ 1} x^n / n^{s₁} * mzvTail rest n`. -/
noncomputable def mzvPow : Comp → ℝ → ℝ
  | [], _ => 1
  | s :: rest, x => ∑' n : ℕ, (x ^ (n + 1) / ((n : ℝ) + 1) ^ s) * mzvTail rest (n + 1)

/-- Coefficient of `x ^ n` in `mzvPow (s :: rest) x` (0 at `n = 0`). -/
noncomputable def mzvCoeff (s : ℕ) (rest : Comp) : ℕ → ℝ
  | 0 => 0
  | n + 1 => (1 / ((n : ℝ) + 1) ^ s) * mzvTail rest (n + 1)

lemma summable_norm_mzvCoeff_mul_pow {s : ℕ} {rest : Comp} (hrest : ValidComp rest)
    {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ => ‖mzvCoeff s rest n * x ^ n‖) := by
  rcases mzvTail_le_rpow_quarter hrest with ⟨C, hC0, hC⟩
  have hgeom : Summable (fun n : ℕ => ((n : ℝ) + 1) * |x| ^ n) := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 (show ‖|x|‖ < 1 by simpa using hx)
    have h2 := summable_geometric_of_lt_one (abs_nonneg x) hx
    exact (h1.add h2).congr fun n => by simp [pow_one]; ring
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (hgeom.mul_left (C * 2))
  intro n
  cases n with
  | zero => simp [mzvCoeff]; positivity
  | succ m =>
    simp only [mzvCoeff, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_one]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hdiv : 1 / |(m : ℝ) + 1| ^ s ≤ 1 := by
      rw [abs_of_nonneg (by linarith)]
      exact div_le_one_of_le₀ (one_le_pow₀ hm1) (by positivity)
    have htail : |mzvTail rest (m + 1)| ≤ C * 2 * ((m + 1 : ℕ) + 1 : ℝ) := by
      rw [abs_of_nonneg (mzvTail_nonneg rest (m + 1))]
      have h := hC (m + 1)
      have h1 : (((m + 1 : ℕ) : ℝ) + 1) ^ (1 / 4 : ℝ) ≤ (((m + 1 : ℕ) : ℝ) + 1) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by push_cast; linarith) (by norm_num)
      rw [Real.rpow_one] at h1
      have h2 : C * (((m + 1 : ℕ) : ℝ) + 1) ^ (1 / 4 : ℝ) ≤ C * (((m + 1 : ℕ) : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left h1 hC0
      nlinarith [show (0 : ℝ) ≤ C * (((m + 1 : ℕ) : ℝ) + 1) by positivity]
    calc 1 / |(m : ℝ) + 1| ^ s * |mzvTail rest (m + 1)| * |x| ^ (m + 1)
        ≤ 1 * (C * 2 * (((m + 1 : ℕ) : ℝ) + 1)) * |x| ^ (m + 1) := by gcongr
      _ = C * 2 * ((((m + 1 : ℕ) : ℝ) + 1) * |x| ^ (m + 1)) := by ring

lemma summable_mzvPow_term {s : ℕ} {rest : Comp} (hrest : ValidComp rest)
    {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ => (x ^ (n + 1) / ((n : ℝ) + 1) ^ s) * mzvTail rest (n + 1)) := by
  have h := (summable_norm_mzvCoeff_mul_pow (s := s) hrest hx).of_norm
  have h1 := h.comp_injective Nat.succ_injective
  refine h1.congr fun n => ?_
  simp only [Function.comp_apply, mzvCoeff, Nat.succ_eq_add_one]
  ring

lemma mzvPow_eq_tsum_mzvCoeff {s : ℕ} {rest : Comp} (hrest : ValidComp rest)
    {x : ℝ} (hx : |x| < 1) :
    mzvPow (s :: rest) x = ∑' n : ℕ, mzvCoeff s rest n * x ^ n := by
  have h := (summable_norm_mzvCoeff_mul_pow (s := s) hrest hx).of_norm
  rw [h.tsum_eq_zero_add]
  simp only [mzvCoeff, zero_mul, zero_add, mzvPow]
  congr 1; ext n; ring

lemma mzvPow_zero_of_cons (s : ℕ) (rest : Comp) : mzvPow (s :: rest) 0 = 0 := by
  simp [mzvPow]

lemma mzvPow_nonneg (c : Comp) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ mzvPow c x := by
  cases c with
  | nil => simp [mzvPow]
  | cons s rest =>
    simp only [mzvPow]
    exact tsum_nonneg fun n => mul_nonneg (by positivity) (mzvTail_nonneg rest (n + 1))

/-- Derivative and continuity of a scalar power series `∑' n, a n * x ^ n` on `(-1, 1)`. -/
lemma hasDerivAt_power_series (a : ℕ → ℝ)
    (hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, |a n| ≤ C * ((n : ℝ) + 1))
    {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (fun t => ∑' n : ℕ, a n * t ^ n)
      (∑' n : ℕ, ((n : ℝ) + 1) * a (n + 1) * x ^ n) x := by
  rcases hbound with ⟨C, hC0, hC⟩
  -- Pick `r ∈ (|x|, 1)` and apply `hasDerivAt_tsum_of_isPreconnected` on `(-r, r)`!
  set r : ℝ := (|x| + 1) / 2
  have hxr : |x| < r := by simp only [r]; linarith
  have hr1 : r < 1 := by simp only [r]; linarith
  have hr0 : 0 ≤ r := by simp only [r]; linarith [abs_nonneg x]
  have hmem : x ∈ Metric.ball (0 : ℝ) r := by simpa [Real.dist_eq] using hxr
  have hu : Summable (fun n : ℕ => C * ((n : ℝ) + 1) ^ 2 * r ^ (n - 1)) := by
    have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 (show ‖r‖ < 1 by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1)
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 (show ‖r‖ < 1 by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1)
    have h0 := summable_geometric_of_lt_one hr0 hr1
    have hsum : Summable (fun n : ℕ => ((n : ℝ) + 2) ^ 2 * r ^ n) := by
      have hcomb := ((h2.add (h1.mul_left 4)).add (h0.mul_left 4))
      refine hcomb.congr fun n => ?_
      simp [pow_one]; ring
    have hshift : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ 2 * r ^ (n - 1)) := by
      rw [← summable_nat_add_iff 1]
      refine hsum.congr fun n => ?_
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring
    exact (hshift.mul_left C).congr fun n => by ring
  have hder : ∀ n : ℕ, ∀ y ∈ Metric.ball (0 : ℝ) r,
      HasDerivAt (fun t => a n * t ^ n) (a n * ((n : ℝ) * y ^ (n - 1))) y := by
    intro n y _
    simpa [mul_assoc] using (hasDerivAt_pow n y).const_mul (a n)
  have hle : ∀ n : ℕ, ∀ y ∈ Metric.ball (0 : ℝ) r,
      ‖a n * ((n : ℝ) * y ^ (n - 1))‖ ≤ C * ((n : ℝ) + 1) ^ 2 * r ^ (n - 1) := by
    intro n y hy
    have hyr : |y| < r := by simpa [Real.dist_eq] using hy
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n)]
    have hn_le : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
    have hp_le : |y| ^ (n - 1) ≤ r ^ (n - 1) := pow_le_pow_left₀ (abs_nonneg y) (le_of_lt hyr) _
    calc |a n| * ((n : ℝ) * |y| ^ (n - 1))
        ≤ (C * ((n : ℝ) + 1)) * (((n : ℝ) + 1) * r ^ (n - 1)) := by gcongr; exact hC n
      _ = C * ((n : ℝ) + 1) ^ 2 * r ^ (n - 1) := by ring
  have hs0 : Summable (fun n : ℕ => a n * (0 : ℝ) ^ n) := by
    refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
    have hn0 : n ≠ 0 := by simpa using hn
    simp [zero_pow hn0]
  have htsum := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℝ) r).isPreconnected hder hle (Metric.mem_ball_self (by linarith [abs_nonneg x])) hs0 hmem
  have hEq : (∑' n : ℕ, a n * ((n : ℝ) * x ^ (n - 1))) = ∑' n : ℕ, ((n : ℝ) + 1) * a (n + 1) * x ^ n := by
    have hsu : Summable (fun n : ℕ => a n * ((n : ℝ) * x ^ (n - 1))) :=
      Summable.of_norm_bounded hu (fun n => hle n x hmem)
    rw [hsu.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    congr 1; ext n; ring
  rwa [hEq] at htsum

lemma mzvCoeff_abs_bound {s : ℕ} {rest : Comp} (hrest : ValidComp rest) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, |mzvCoeff s rest n| ≤ C * ((n : ℝ) + 1) := by
  rcases mzvTail_le_rpow_quarter hrest with ⟨C, hC0, hC⟩
  refine ⟨C * 2, by positivity, fun n => ?_⟩
  cases n with
  | zero => simp [mzvCoeff]; positivity
  | succ m =>
    simp only [mzvCoeff, abs_mul, abs_div, abs_pow, abs_one]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hdiv : 1 / |(m : ℝ) + 1| ^ s ≤ 1 := by
      rw [abs_of_nonneg (by linarith)]
      exact div_le_one_of_le₀ (one_le_pow₀ hm1) (by positivity)
    rw [abs_of_nonneg (mzvTail_nonneg rest (m + 1))]
    have h := hC (m + 1)
    have h1 : (((m + 1 : ℕ) : ℝ) + 1) ^ (1 / 4 : ℝ) ≤ (((m + 1 : ℕ) : ℝ) + 1) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by push_cast; linarith) (by norm_num)
    rw [Real.rpow_one] at h1
    have h2 : C * (((m + 1 : ℕ) : ℝ) + 1) ^ (1 / 4 : ℝ) ≤ C * (((m + 1 : ℕ) : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left h1 hC0
    have h3 : mzvTail rest (m + 1) ≤ C * 2 * (((m + 1 : ℕ) : ℝ) + 1) := by
      nlinarith [show (0 : ℝ) ≤ C * (((m + 1 : ℕ) : ℝ) + 1) by positivity]
    calc 1 / |(m : ℝ) + 1| ^ s * mzvTail rest (m + 1)
        ≤ 1 * (C * 2 * (((m + 1 : ℕ) : ℝ) + 1)) :=
          mul_le_mul hdiv h3 (mzvTail_nonneg rest (m + 1)) (by norm_num)
      _ = C * 2 * (((m + 1 : ℕ) : ℝ) + 1) := one_mul _

/-- Continuity of `mzvPow c` on `(-1, 1)` (in particular on `[0, 1)`). -/
lemma continuousOn_mzvPow {c : Comp} (hc : ValidComp c) :
    ContinuousOn (mzvPow c) (Set.Ioo (-1 : ℝ) 1) := by
  cases c with
  | nil =>
    change ContinuousOn (fun _ : ℝ => (1 : ℝ)) _
    exact continuousOn_const
  | cons s rest =>
    intro x hx
    have habs : |x| < 1 := abs_lt.mpr hx
    have hder := hasDerivAt_power_series (mzvCoeff s rest) (mzvCoeff_abs_bound hc.2) habs
    have hcont : ContinuousAt (fun t => ∑' n : ℕ, mzvCoeff s rest n * t ^ n) x := hder.continuousAt
    have hev : (fun t => ∑' n : ℕ, mzvCoeff s rest n * t ^ n) =ᶠ[𝓝 x] mzvPow (s :: rest) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
      exact (mzvPow_eq_tsum_mzvCoeff hc.2 (abs_lt.mpr ht)).symm
    exact (hcont.congr hev).continuousWithinAt

/-- Derivative rule 1 (for `s ≥ 1`): `(d/dx) mzvPow ((s + 1) :: rest) x = mzvPow (s :: rest) x / x` on `(0, 1)`. -/
lemma hasDerivAt_mzvPow_succ {s : ℕ} {rest : Comp} (hrest : ValidComp rest)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (mzvPow ((s + 1) :: rest)) (mzvPow (s :: rest) x / x) x := by
  have habs : |x| < 1 := abs_lt.mpr ⟨by linarith, hx1⟩
  have hder := hasDerivAt_power_series (mzvCoeff (s + 1) rest) (mzvCoeff_abs_bound hrest) habs
  have hev : (fun t => ∑' n : ℕ, mzvCoeff (s + 1) rest n * t ^ n) =ᶠ[𝓝 x] mzvPow ((s + 1) :: rest) := by
    filter_upwards [isOpen_Ioo.mem_nhds (show x ∈ Set.Ioo (-1 : ℝ) 1 from ⟨by linarith, hx1⟩)] with t ht
    exact (mzvPow_eq_tsum_mzvCoeff hrest (abs_lt.mpr ht)).symm
  have hder' := hder.congr_of_eventuallyEq hev.symm
  have hval : (∑' n : ℕ, ((n : ℝ) + 1) * mzvCoeff (s + 1) rest (n + 1) * x ^ n) =
      mzvPow (s :: rest) x / x := by
    unfold mzvPow
    rw [← tsum_div_const]
    congr 1; ext n
    simp only [mzvCoeff, pow_succ]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    have hxne : x ≠ 0 := ne_of_gt hx0
    field_simp
  rwa [hval] at hder'

/-- Derivative rule 2 (`s = 1`): `(d/dx) mzvPow (1 :: rest) x = mzvPow rest x / (1 - x)` on `(0, 1)`. -/
lemma hasDerivAt_mzvPow_one {rest : Comp} (hrest : ValidComp rest)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (mzvPow (1 :: rest)) (mzvPow rest x / (1 - x)) x := by
  have habs : |x| < 1 := abs_lt.mpr ⟨by linarith, hx1⟩
  have hder := hasDerivAt_power_series (mzvCoeff 1 rest) (mzvCoeff_abs_bound hrest) habs
  have hev : (fun t => ∑' n : ℕ, mzvCoeff 1 rest n * t ^ n) =ᶠ[𝓝 x] mzvPow (1 :: rest) := by
    filter_upwards [isOpen_Ioo.mem_nhds (show x ∈ Set.Ioo (-1 : ℝ) 1 from ⟨by linarith, hx1⟩)] with t ht
    exact (mzvPow_eq_tsum_mzvCoeff hrest (abs_lt.mpr ht)).symm
  have hder' := hder.congr_of_eventuallyEq hev.symm
  have hval : (∑' n : ℕ, ((n : ℝ) + 1) * mzvCoeff 1 rest (n + 1) * x ^ n) =
      mzvPow rest x / (1 - x) := by
    have hsimp : (∑' n : ℕ, ((n : ℝ) + 1) * mzvCoeff 1 rest (n + 1) * x ^ n) =
        ∑' n : ℕ, mzvTail rest (n + 1) * x ^ n := by
      congr 1; ext n
      simp only [mzvCoeff, pow_one]
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    rw [hsimp]
    cases rest with
    | nil =>
      simp only [mzvTail, one_mul, mzvPow, one_div]
      exact tsum_geometric_of_abs_lt_one habs
    | cons r rest' =>
      rw [mzvPow_eq_tsum_mzvCoeff hrest.2 habs, div_eq_mul_inv,
          ← tsum_geometric_of_abs_lt_one habs]
      have hs1 := summable_norm_mzvCoeff_mul_pow (s := r) hrest.2 habs
      have hs2 : Summable (fun n : ℕ => ‖x ^ n‖) := by
        simpa [Real.norm_eq_abs, abs_pow] using summable_geometric_of_lt_one (abs_nonneg x) habs
      rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs1 hs2]
      congr 1; ext n
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k l => (mzvCoeff r rest' k * x ^ k) * x ^ l)]
      have hpow : ∀ k ∈ Finset.range (n + 1), (mzvCoeff r rest' k * x ^ k) * x ^ (n - k) =
          mzvCoeff r rest' k * x ^ n := by
        intro k hk
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hkn]
      rw [Finset.sum_congr rfl hpow, ← Finset.sum_mul]
      congr 1
      -- `mzvTail (r :: rest') (n + 1) = ∑ k ∈ range (n + 1), mzvCoeff r rest' k`
      rw [Finset.sum_range_succ']
      simp only [mzvCoeff, add_zero]
      exact mzvTail_eq_sum_range r rest' n
  rwa [hval] at hder'

private lemma hasDerivAt_one_sub (x : ℝ) : HasDerivAt (fun u : ℝ => 1 - u) (-1) x := by
  rw [show (-1 : ℝ) = 0 - 1 by norm_num]
  exact (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)

private lemma hasDerivAt_neg_log_one_sub {x : ℝ} (hx : x < 1) :
    HasDerivAt (fun u : ℝ => -Real.log (1 - u)) (1 / (1 - x)) x := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx
  have hlog : HasDerivAt (fun u : ℝ => Real.log (1 - u)) ((1 - x)⁻¹ * (-1)) x :=
    (Real.hasDerivAt_log (ne_of_gt h1x)).comp x (hasDerivAt_one_sub x)
  rw [show (1 : ℝ) / (1 - x) = -((1 - x)⁻¹ * (-1)) by rw [one_div]; ring]
  exact hlog.neg

private lemma eq_of_hasDerivAt_zero_Icc {g : ℝ → ℝ} {x : ℝ} (hx0 : 0 ≤ x)
    (hcont : ContinuousOn g (Set.Icc 0 x))
    (hder : ∀ t ∈ Set.Ioo (0 : ℝ) x, HasDerivAt g 0 t) : g x = g 0 := by
  have hdiff : DifferentiableOn ℝ g (interior (Set.Icc 0 x)) := by
    rw [interior_Icc]
    exact fun t ht => (hder t ht).differentiableAt.differentiableWithinAt
  have hle : g 0 ≤ g x :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 x) hcont hdiff
      (fun t ht => by rw [interior_Icc] at ht; rw [(hder t ht).deriv])
      (Set.left_mem_Icc.mpr hx0) (Set.right_mem_Icc.mpr hx0) hx0
  have hge : g x ≤ g 0 :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 x) hcont hdiff
      (fun t ht => by rw [interior_Icc] at ht; rw [(hder t ht).deriv])
      (Set.left_mem_Icc.mpr hx0) (Set.right_mem_Icc.mpr hx0) hx0
  linarith

private lemma tendsto_one_sub_nhdsLT : Tendsto (fun x : ℝ => 1 - x) (𝓝[<] 1) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hc : Continuous (fun x : ℝ => (1 : ℝ) - x) := continuous_const.sub continuous_id
    have h1 : Tendsto (fun x : ℝ => (1 : ℝ) - x) (𝓝[<] 1) (𝓝 (1 - 1)) :=
      hc.continuousWithinAt (s := Set.Iio (1 : ℝ)) (x := (1 : ℝ))
    simpa only [sub_self] using h1
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact sub_pos.mpr (Set.mem_Iio.mp hx)

private lemma tendsto_one_sub_nhdsGT : Tendsto (fun x : ℝ => 1 - x) (𝓝[>] 0) (𝓝[<] 1) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hc : Continuous (fun x : ℝ => (1 : ℝ) - x) := continuous_const.sub continuous_id
    have h1 : Tendsto (fun x : ℝ => (1 : ℝ) - x) (𝓝[>] 0) (𝓝 (1 - 0)) :=
      hc.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := (0 : ℝ))
    simpa only [sub_zero] using h1
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have h0 : 0 < x := Set.mem_Ioi.mp hx
    change 1 - x < 1; linarith

/-- Upper bound `mzvPow c x ≤ (-Real.log (1 - x)) ^ c.length` for all `ValidComp c` and `x ∈ [0, 1)`. -/
lemma mzvPow_le_neg_log_pow {c : Comp} (hc : ValidComp c) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    mzvPow c x ≤ (-Real.log (1 - x)) ^ c.length := by
  induction c generalizing x with
  | nil => simp [mzvPow]
  | cons s rest ih =>
    rcases hc with ⟨hs, hrest⟩
    have hle1 : mzvPow (s :: rest) x ≤ mzvPow (1 :: rest) x := by
      unfold mzvPow
      exact (summable_mzvPow_term (s := s) hrest (abs_lt.mpr ⟨by linarith, hx1⟩)).tsum_le_tsum
        (fun n => by
          have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          have hpow : ((n : ℝ) + 1) ^ 1 ≤ ((n : ℝ) + 1) ^ s := pow_le_pow_right₀ hn1 hs
          have hdiv : x ^ (n + 1) / ((n : ℝ) + 1) ^ s ≤ x ^ (n + 1) / ((n : ℝ) + 1) ^ 1 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
          exact mul_le_mul_of_nonneg_right hdiv (mzvTail_nonneg rest (n + 1)))
        (summable_mzvPow_term (s := 1) hrest (abs_lt.mpr ⟨by linarith, hx1⟩))
    refine le_trans hle1 ?_
    set d : ℕ := rest.length
    have hL_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) x, 0 ≤ -Real.log (1 - t) := by
      intro t ht
      have h1 : 1 - t ≤ 1 := by linarith [ht.1]
      have h2 : 0 < 1 - t := by linarith [ht.2]
      linarith [Real.log_nonpos (le_of_lt h2) h1]
    set g : ℝ → ℝ := fun t => (-Real.log (1 - t)) ^ (d + 1) - mzvPow (1 :: rest) t
    have hg0 : g 0 = 0 := by simp [g, mzvPow_zero_of_cons]
    have hcont : ContinuousOn g (Set.Icc 0 x) := by
      have hc1 : ContinuousOn (fun t : ℝ => (-Real.log (1 - t)) ^ (d + 1)) (Set.Icc 0 x) := by
        have hsub : ContinuousOn (fun t : ℝ => (1 : ℝ) - t) (Set.Icc 0 x) :=
          continuousOn_const.sub continuousOn_id
        refine (hsub.log fun t ht => ?_).neg.pow _
        have : t ≤ x := ht.2; linarith
      have hvalid1 : ValidComp (1 :: rest) := ⟨le_refl 1, hrest⟩
      have hc2 : ContinuousOn (mzvPow (1 :: rest)) (Set.Icc 0 x) :=
        (continuousOn_mzvPow hvalid1).mono fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact hc1.sub hc2
    have hdg_at : ∀ t ∈ Set.Ioo (0 : ℝ) x,
        HasDerivAt g (((d : ℝ) + 1) * (-Real.log (1 - t)) ^ d * (1 / (1 - t)) - mzvPow rest t / (1 - t)) t := by
      intro t ht
      have ht1 : t < 1 := lt_trans ht.2 hx1
      have hd_pow : HasDerivAt (fun u : ℝ => (-Real.log (1 - u)) ^ (d + 1))
          (((d : ℝ) + 1) * (-Real.log (1 - t)) ^ d * (1 / (1 - t))) t := by
        rw [show ((d : ℝ) + 1) * (-Real.log (1 - t)) ^ d * (1 / (1 - t)) =
            ((d + 1 : ℕ) : ℝ) * (-Real.log (1 - t)) ^ (d + 1 - 1) * (1 / (1 - t)) by simp]
        exact (hasDerivAt_neg_log_one_sub ht1).pow (d + 1)
      exact hd_pow.sub (hasDerivAt_mzvPow_one hrest ht.1 ht1)
    have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) x, 0 ≤ deriv g t := by
      intro t ht
      have ht1 : t < 1 := lt_trans ht.2 hx1
      have h1t : 0 < 1 - t := by linarith
      rw [(hdg_at t ht).deriv]
      have hih := ih hrest (le_of_lt ht.1) ht1
      have hnn : 0 ≤ (-Real.log (1 - t)) ^ d := pow_nonneg (hL_nonneg t ⟨le_of_lt ht.1, le_of_lt ht.2⟩) d
      have hd1_ge : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
      have hmul : mzvPow rest t ≤ ((d : ℝ) + 1) * (-Real.log (1 - t)) ^ d := by nlinarith
      rw [sub_nonneg, mul_one_div]
      exact div_le_div_of_nonneg_right hmul (le_of_lt h1t)
    have hmono : g 0 ≤ g x :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 x) hcont
        (fun t ht => by rw [interior_Icc] at ht; exact (hdg_at t ht).differentiableAt.differentiableWithinAt)
        (fun t ht => by rw [interior_Icc] at ht; exact hderiv t ht)
        (Set.left_mem_Icc.mpr hx0) (Set.right_mem_Icc.mpr hx0) hx0
    simp only [List.length_cons]
    linarith

/-- Quantitative convergence `mzvPow c x → mzv c` as `x → 1⁻` for `ConvComp c`:
`0 ≤ mzv c - mzvPow c x ≤ C * √(1 - x)` for all `x ∈ [0, 1)`. -/
lemma mzv_sub_mzvPow_le_sqrt {c : Comp} (hc : ConvComp c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → x < 1 →
      0 ≤ mzv c - mzvPow c x ∧ mzv c - mzvPow c x ≤ C * Real.sqrt (1 - x) := by
  cases c with
  | nil =>
    refine ⟨0, le_refl 0, fun x _ _ => by simp [mzv, mzvPow]⟩
  | cons s rest =>
    rcases hc with ⟨hs, hrest⟩
    rcases mzvTail_le_rpow_quarter hrest with ⟨C0, hC0, hC⟩
    have hbase : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-(5 / 4 : ℝ))) := by
      have h1 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ (5 / 4 : ℝ)) :=
        Real.summable_one_div_nat_rpow.mpr (by norm_num)
      exact (h1.comp_injective Nat.succ_injective).congr fun n => by
        simp only [Function.comp_apply, Nat.cast_succ, one_div, Real.rpow_neg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
    set Sbase : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(5 / 4 : ℝ))
    have hSbase_nn : 0 ≤ Sbase := tsum_nonneg fun _ => by positivity
    refine ⟨C0 * 2 ^ (1 / 4 : ℝ) * Sbase, by positivity, fun x hx0 hx1 => ?_⟩
    have hs_mzv := summable_mzv_term hs hrest
    have hs_pow := summable_mzvPow_term (s := s) hrest (abs_lt.mpr ⟨by linarith, hx1⟩)
    have hdiff : mzv (s :: rest) - mzvPow (s :: rest) x =
        ∑' n : ℕ, ((1 - x ^ (n + 1)) / ((n : ℝ) + 1) ^ s) * mzvTail rest (n + 1) := by
      unfold mzv mzvPow
      rw [← hs_mzv.tsum_sub hs_pow]
      congr 1; ext n; ring
    rw [hdiff]
    constructor
    · refine tsum_nonneg fun n => ?_
      have hxpow : x ^ (n + 1) ≤ 1 := pow_le_one₀ hx0 (le_of_lt hx1)
      exact mul_nonneg (div_nonneg (by linarith) (by positivity)) (mzvTail_nonneg rest (n + 1))
    · -- Bound `1 - x^(n+1) ≤ √((n+1) * (1 - x))`:
      -- Since `0 ≤ 1 - x^(n+1) ≤ 1` and `1 - x^(n+1) ≤ (n+1)*(1-x)`, `(1 - x^(n+1))^2 ≤ 1 * (n+1)*(1-x)`!
      have hterm : ∀ n : ℕ,
          ((1 - x ^ (n + 1)) / ((n : ℝ) + 1) ^ s) * mzvTail rest (n + 1) ≤
          (C0 * 2 ^ (1 / 4 : ℝ) * Real.sqrt (1 - x)) * ((n : ℝ) + 1) ^ (-(5 / 4 : ℝ)) := by
        intro n
        have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have h1x_nn : 0 ≤ 1 - x := by linarith
        have hgeom_sum : 1 - x ^ (n + 1) ≤ ((n : ℝ) + 1) * (1 - x) := by
          have h := geom_sum_mul x (n + 1)
          have hsum_le : ∑ i ∈ Finset.range (n + 1), x ^ i ≤ (n : ℝ) + 1 := by
            calc ∑ i ∈ Finset.range (n + 1), x ^ i
                ≤ ∑ _i ∈ Finset.range (n + 1), (1 : ℝ) :=
                  Finset.sum_le_sum fun i _ => pow_le_one₀ (n := i) hx0 (le_of_lt hx1)
              _ = (n : ℝ) + 1 := by simp
          have heq : 1 - x ^ (n + 1) = (∑ i ∈ Finset.range (n + 1), x ^ i) * (1 - x) := by
            linarith
          rw [heq]
          exact mul_le_mul_of_nonneg_right hsum_le h1x_nn
        have h1_le : 1 - x ^ (n + 1) ≤ 1 := by linarith [pow_nonneg hx0 (n + 1)]
        have h0_le : 0 ≤ 1 - x ^ (n + 1) := by linarith [pow_le_one₀ (n := n + 1) hx0 (le_of_lt hx1)]
        have hsqrt : 1 - x ^ (n + 1) ≤ ((n : ℝ) + 1) ^ (1 / 2 : ℝ) * Real.sqrt (1 - x) := by
          rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (le_of_lt hn1)]
          exact Real.le_sqrt_of_sq_le (by nlinarith)
        have hpow2 : ((n : ℝ) + 1) ^ (2 : ℕ) ≤ ((n : ℝ) + 1) ^ s :=
          pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) hs
        have htail : mzvTail rest (n + 1) ≤ C0 * 2 ^ (1 / 4 : ℝ) * ((n : ℝ) + 1) ^ (1 / 4 : ℝ) := by
          have h := hC (n + 1)
          have h2 : (((n + 1 : ℕ) : ℝ) + 1) ≤ 2 * ((n : ℝ) + 1) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
          have h3 : (((n + 1 : ℕ) : ℝ) + 1) ^ (1 / 4 : ℝ) ≤ (2 * ((n : ℝ) + 1)) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (by positivity) h2 (by norm_num)
          rw [Real.mul_rpow (by norm_num) (le_of_lt hn1)] at h3
          calc mzvTail rest (n + 1) ≤ C0 * (((n + 1 : ℕ) : ℝ) + 1) ^ (1 / 4 : ℝ) := h
            _ ≤ C0 * (2 ^ (1 / 4 : ℝ) * ((n : ℝ) + 1) ^ (1 / 4 : ℝ)) := mul_le_mul_of_nonneg_left h3 hC0
            _ = C0 * 2 ^ (1 / 4 : ℝ) * ((n : ℝ) + 1) ^ (1 / 4 : ℝ) := by ring
        calc ((1 - x ^ (n + 1)) / ((n : ℝ) + 1) ^ s) * mzvTail rest (n + 1)
            ≤ (((n : ℝ) + 1) ^ (1 / 2 : ℝ) * Real.sqrt (1 - x) / ((n : ℝ) + 1) ^ (2 : ℕ)) *
                (C0 * 2 ^ (1 / 4 : ℝ) * ((n : ℝ) + 1) ^ (1 / 4 : ℝ)) := by
              refine mul_le_mul ?_ htail (mzvTail_nonneg rest (n + 1)) (by positivity)
              calc (1 - x ^ (n + 1)) / ((n : ℝ) + 1) ^ s
                  ≤ (1 - x ^ (n + 1)) / ((n : ℝ) + 1) ^ (2 : ℕ) :=
                    div_le_div_of_nonneg_left h0_le (by positivity) hpow2
                _ ≤ (((n : ℝ) + 1) ^ (1 / 2 : ℝ) * Real.sqrt (1 - x)) / ((n : ℝ) + 1) ^ (2 : ℕ) :=
                    div_le_div_of_nonneg_right hsqrt (by positivity)
          _ = (C0 * 2 ^ (1 / 4 : ℝ) * Real.sqrt (1 - x)) *
                ((((n : ℝ) + 1) ^ (1 / 2 : ℝ) * ((n : ℝ) + 1) ^ (1 / 4 : ℝ)) * ((n : ℝ) + 1) ^ (-(2 : ℝ))) := by
              rw [Real.rpow_neg (le_of_lt hn1), Real.rpow_two]; ring
          _ = (C0 * 2 ^ (1 / 4 : ℝ) * Real.sqrt (1 - x)) * ((n : ℝ) + 1) ^ (-(5 / 4 : ℝ)) := by
              rw [← Real.rpow_add hn1, ← Real.rpow_add hn1]; norm_num
      have hs_diff : Summable (fun n : ℕ => ((1 - x ^ (n + 1)) / ((n : ℝ) + 1) ^ s) * mzvTail rest (n + 1)) := by
        refine (hs_mzv.sub hs_pow).congr fun n => ?_; ring
      calc ∑' n : ℕ, ((1 - x ^ (n + 1)) / ((n : ℝ) + 1) ^ s) * mzvTail rest (n + 1)
          ≤ ∑' n : ℕ, (C0 * 2 ^ (1 / 4 : ℝ) * Real.sqrt (1 - x)) * ((n : ℝ) + 1) ^ (-(5 / 4 : ℝ)) :=
            hs_diff.tsum_le_tsum hterm (hbase.mul_left _)
        _ = C0 * 2 ^ (1 / 4 : ℝ) * Sbase * Real.sqrt (1 - x) := by
            rw [tsum_mul_left]; simp only [Sbase]; ring

lemma tendsto_mzvPow_one {c : Comp} (hc : ConvComp c) :
    Tendsto (mzvPow c) (𝓝[<] 1) (𝓝 (mzv c)) := by
  rcases mzv_sub_mzvPow_le_sqrt hc with ⟨C, _, hC⟩
  have hsqrt : Tendsto (fun x : ℝ => C * Real.sqrt (1 - x)) (𝓝[<] 1) (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => 1 - x) (𝓝[<] 1) (𝓝 0) :=
      tendsto_nhds_of_tendsto_nhdsWithin tendsto_one_sub_nhdsLT
    have h2 : Tendsto (fun x : ℝ => Real.sqrt (1 - x)) (𝓝[<] 1) (𝓝 0) := by
      have h := (Real.continuous_sqrt.tendsto 0).comp h1
      simpa only [Function.comp_def, Real.sqrt_zero] using h
    simpa only [mul_zero] using h2.const_mul C
  have hsub : Tendsto (fun x : ℝ => mzv c - mzvPow c x) (𝓝[<] 1) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt ?_ ?_
    · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with x hx
      exact (hC x (le_of_lt hx.1) hx.2).1
    · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with x hx
      exact (hC x (le_of_lt hx.1) hx.2).2
  have hres := (tendsto_const_nhds (x := mzv c)).sub hsub
  simpa using hres

/-! ### Words (`false` = `dt/t`, `true` = `dt/(1-t)`), shuffle product, `FDS`, `RDS1`, and `DUAL` -/

abbrev Word := List Bool

/-- A valid word is either `[]` or ends with `true`. -/
def ValidWord : Word → Prop
  | [] => True
  | [true] => True
  | [false] => False
  | _ :: b :: rest => ValidWord (b :: rest)

lemma validWord_cons_of_nonempty {a : Bool} {w : Word} (hw : w ≠ []) (hv : ValidWord w) :
    ValidWord (a :: w) := by
  cases w with
  | nil => exact absurd rfl hw
  | cons b rest => simpa [ValidWord] using hv

lemma validWord_tail {a : Bool} {w : Word} (hv : ValidWord (a :: w)) : ValidWord w := by
  cases w with
  | nil => trivial
  | cons b rest => simpa [ValidWord] using hv

/-- Convert a composition to its outer-to-inner binary word:
`[s₁, ..., s_d] ↦ [0^{s₁-1}, 1, ..., 0^{s_d-1}, 1]`. -/
def compToWord : Comp → Word
  | [] => []
  | s :: rest => List.replicate (s - 1) false ++ (true :: compToWord rest)

/-- Convert a valid word back to a composition (outer-to-inner). -/
def wordToCompAux (zeros : ℕ) : Word → Comp
  | [] => []
  | false :: rest => wordToCompAux (zeros + 1) rest
  | true :: rest => (zeros + 1) :: wordToCompAux 0 rest

def wordToComp (w : Word) : Comp := wordToCompAux 0 w

lemma wordToCompAux_add (k z : ℕ) (w : Word) (hw : w ≠ []) :
    wordToCompAux (k + z) w =
      match wordToCompAux z w with
      | [] => []
      | s :: rest => (k + s) :: rest := by
  induction w generalizing k z with
  | nil => exact absurd rfl hw
  | cons b rest ih =>
    cases b with
    | true => simp [wordToCompAux]; omega
    | false =>
      cases rest with
      | nil => simp [wordToCompAux]
      | cons b' rest' =>
        simp only [wordToCompAux]
        have h := ih k (z + 1) (List.cons_ne_nil b' rest')
        rw [show k + z + 1 = k + (z + 1) by omega]
        exact h

lemma wordToCompAux_replicate_false (k z : ℕ) (w : Word) :
    wordToCompAux z (List.replicate k false ++ true :: w) = (z + k + 1) :: wordToCompAux 0 w := by
  induction k generalizing z with
  | zero => simp [wordToCompAux]
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, wordToCompAux]
    rw [ih (z + 1)]
    congr 1; omega

lemma wordToComp_compToWord {c : Comp} (hc : ValidComp c) : wordToComp (compToWord c) = c := by
  induction c with
  | nil => rfl
  | cons s rest ih =>
    rcases hc with ⟨hs, hrest⟩
    unfold wordToComp compToWord
    rw [wordToCompAux_replicate_false]
    simp only [zero_add, Nat.sub_add_cancel hs]
    exact congrArg (s :: ·) (ih hrest)

lemma wordToCompAux_valid (z : ℕ) (w : Word) : ValidComp (wordToCompAux z w) := by
  induction w generalizing z with
  | nil => trivial
  | cons b rest ih =>
    cases b with
    | false => exact ih (z + 1)
    | true => exact ⟨by omega, ih 0⟩

lemma wordToComp_valid (w : Word) : ValidComp (wordToComp w) := wordToCompAux_valid 0 w

lemma wordToComp_cons_true (w : Word) : wordToComp (true :: w) = 1 :: wordToComp w := rfl

lemma wordToComp_cons_false {w : Word} (hw : ValidWord w) (hne : w ≠ []) :
    ∃ s rest, wordToComp w = s :: rest ∧ 1 ≤ s ∧ wordToComp (false :: w) = (s + 1) :: rest := by
  have hne_c : wordToComp w ≠ [] := by
    -- Any nonempty ValidWord contains `true`, hence produces a nonempty `wordToCompAux`.
    have haux : ∀ (z : ℕ) (u : Word), ValidWord u → u ≠ [] → wordToCompAux z u ≠ [] := by
      intro z u hu hune
      induction u generalizing z with
      | nil => exact absurd rfl hune
      | cons b rest ih =>
        cases b with
        | true => simp [wordToCompAux]
        | false =>
          cases rest with
          | nil => exact False.elim hu
          | cons b' rest' => exact ih (z + 1) hu (List.cons_ne_nil _ _)
    exact haux 0 w hw hne
  cases h : wordToComp w with
  | nil => exact absurd h hne_c
  | cons s rest =>
    have hs : 1 ≤ s := (h ▸ wordToComp_valid w).1
    refine ⟨s, rest, rfl, hs, ?_⟩
    unfold wordToComp
    simp only [wordToCompAux]
    have h1 := wordToCompAux_add 1 0 w hne
    simp only [add_zero] at h1
    change wordToCompAux 1 w = (s + 1) :: rest
    rw [h1]
    change (match wordToComp w with | [] => [] | s' :: rest' => (1 + s') :: rest') = (s + 1) :: rest
    rw [h]
    simp only [add_comm 1 s]

lemma compToWord_valid {c : Comp} (hc : ValidComp c) : ValidWord (compToWord c) := by
  induction c with
  | nil => trivial
  | cons s rest ih =>
    have hrep : ∀ (k : ℕ) (u : Word), ValidWord u → u ≠ [] → ValidWord (List.replicate k false ++ u) := by
      intro k u hu hne
      induction k with
      | zero => simpa using hu
      | succ k ihk =>
        simp only [List.replicate_succ, List.cons_append]
        have hne' : List.replicate k false ++ u ≠ [] := by
          cases k <;> simp [hne]
        exact validWord_cons_of_nonempty hne' ihk
    have htu : ValidWord (true :: compToWord rest) := by
      cases h : compToWord rest with
      | nil => trivial
      | cons b r => exact validWord_cons_of_nonempty (List.cons_ne_nil b r) (h ▸ ih hc.2)
    exact hrep (s - 1) (true :: compToWord rest) htu (List.cons_ne_nil _ _)

lemma compToWord_ne_nil_of_cons (s : ℕ) (rest : Comp) : compToWord (s :: rest) ≠ [] := by
  unfold compToWord
  cases s - 1 <;> simp

lemma compToWord_head_false {s : ℕ} {rest : Comp} (hs : 2 ≤ s) :
    ∃ w', compToWord (s :: rest) = false :: w' := by
  unfold compToWord
  obtain ⟨k, hk⟩ : ∃ k, s - 1 = k + 1 := ⟨s - 2, by omega⟩
  rw [hk, List.replicate_succ, List.cons_append]
  exact ⟨_, rfl⟩

lemma wordToComp_conv_of_false {w : Word} (hw : ValidWord w) (hne : w ≠ []) :
    ConvComp (wordToComp (false :: w)) := by
  rcases wordToComp_cons_false hw hne with ⟨s, rest, h1, hs, h2⟩
  rw [h2]
  have hvalid := (h1 ▸ wordToComp_valid w).2
  exact ⟨by omega, hvalid⟩

/-- Power series indexed by a word: `wordPow w x = mzvPow (wordToComp w) x`. -/
noncomputable def wordPow (w : Word) (x : ℝ) : ℝ := mzvPow (wordToComp w) x

/-- Elementary 1-form weight `ω_false(x) = 1/x`, `ω_true(x) = 1/(1 - x)`. -/
noncomputable def omegaForm (b : Bool) (x : ℝ) : ℝ :=
  if b then 1 / (1 - x) else 1 / x

lemma wordPow_nil (x : ℝ) : wordPow [] x = 1 := rfl

lemma wordPow_zero {w : Word} (hw : ValidWord w) (hne : w ≠ []) : wordPow w 0 = 0 := by
  have hne_c : wordToComp w ≠ [] := by
    have haux : ∀ (z : ℕ) (u : Word), ValidWord u → u ≠ [] → wordToCompAux z u ≠ [] := by
      intro z u hu hune
      induction u generalizing z with
      | nil => exact absurd rfl hune
      | cons b rest ih =>
        cases b with
        | true => simp [wordToCompAux]
        | false =>
          cases rest with
          | nil => exact False.elim hu
          | cons b' rest' => exact ih (z + 1) hu (List.cons_ne_nil _ _)
    exact haux 0 w hw hne
  unfold wordPow
  cases h : wordToComp w with
  | nil => exact absurd h hne_c
  | cons s rest => exact mzvPow_zero_of_cons s rest

lemma continuousOn_wordPow (w : Word) : ContinuousOn (wordPow w) (Set.Ioo (-1 : ℝ) 1) :=
  continuousOn_mzvPow (wordToComp_valid w)

/-- Unified derivative rule for `wordPow`:
`HasDerivAt (wordPow (b :: w)) (omegaForm b x * wordPow w x) x` on `(0, 1)`. -/
lemma hasDerivAt_wordPow_cons {b : Bool} {w : Word} (hw : ValidWord (b :: w))
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (wordPow (b :: w)) (omegaForm b x * wordPow w x) x := by
  cases b with
  | true =>
    have heq : wordPow (true :: w) = mzvPow (1 :: wordToComp w) := rfl
    rw [heq]
    have h := hasDerivAt_mzvPow_one (wordToComp_valid w) hx0 hx1
    have hval : mzvPow (wordToComp w) x / (1 - x) = omegaForm true x * wordPow w x := by
      simp only [omegaForm, ↓reduceIte, wordPow]; ring
    rwa [hval] at h
  | false =>
    cases w with
    | nil => exact False.elim hw
    | cons b' rest' =>
      have hw' : ValidWord (b' :: rest') := validWord_tail hw
      rcases wordToComp_cons_false hw' (List.cons_ne_nil b' rest') with ⟨s, rest, h1, _, h2⟩
      have heq : wordPow (false :: b' :: rest') = mzvPow ((s + 1) :: rest) := by
        ext t; simp only [wordPow, h2]
      rw [heq]
      have h := hasDerivAt_mzvPow_succ (s := s) (h1 ▸ wordToComp_valid (b' :: rest')).2 hx0 hx1
      have hval : mzvPow (s :: rest) x / x = omegaForm false x * wordPow (b' :: rest') x := by
        simp only [omegaForm, Bool.false_eq_true, ↓reduceIte, wordPow, h1]
        ring
      rwa [hval] at h

/-- Shuffle product of two words (as a list with multiplicity). -/
def shuffle : Word → Word → List Word
  | [], v => [v]
  | u, [] => [u]
  | a :: u, b :: v =>
      (shuffle u (b :: v)).map (a :: ·) ++ (shuffle (a :: u) v).map (b :: ·)

lemma shuffle_valid {u v : Word} (hu : ValidWord u) (hv : ValidWord v) :
    ∀ w ∈ shuffle u v, ValidWord w := by
  match u, v with
  | [], v => intro w hw; simp only [shuffle, List.mem_singleton] at hw; rwa [hw]
  | a :: u, [] => intro w hw; simp only [shuffle, List.mem_singleton] at hw; rwa [hw]
  | a :: u, b :: v =>
    intro w hw
    simp only [shuffle, List.mem_append, List.mem_map] at hw
    have hne_sh : ∀ p q : Word, ∀ r ∈ shuffle p q, (p ≠ [] ∨ q ≠ []) → r ≠ [] := by
      intro p q r hr hpq
      match p, q with
      | [], [] => simp at hpq
      | [], b0 :: q0 => simp only [shuffle, List.mem_singleton] at hr; rw [hr]; exact List.cons_ne_nil _ _
      | a0 :: p0, [] => simp only [shuffle, List.mem_singleton] at hr; rw [hr]; exact List.cons_ne_nil _ _
      | a0 :: p0, b0 :: q0 =>
        simp only [shuffle, List.mem_append, List.mem_map] at hr
        rcases hr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact List.cons_ne_nil _ _
    rcases hw with ⟨w', hw', rfl⟩ | ⟨w', hw', rfl⟩
    · exact validWord_cons_of_nonempty (hne_sh u (b :: v) w' hw' (Or.inr (List.cons_ne_nil _ _)))
        (shuffle_valid (validWord_tail hu) hv w' hw')
    · exact validWord_cons_of_nonempty (hne_sh (a :: u) v w' hw' (Or.inl (List.cons_ne_nil _ _)))
        (shuffle_valid hu (validWord_tail hv) w' hw')

lemma shuffle_ne_nil {u v : Word} (huv : u ≠ [] ∨ v ≠ []) :
    ∀ w ∈ shuffle u v, w ≠ [] := by
  match u, v with
  | [], [] => simp at huv
  | [], b :: v => intro w hw; simp only [shuffle, List.mem_singleton] at hw; rw [hw]; exact List.cons_ne_nil _ _
  | a :: u, [] => intro w hw; simp only [shuffle, List.mem_singleton] at hw; rw [hw]; exact List.cons_ne_nil _ _
  | a :: u, b :: v =>
    intro w hw
    simp only [shuffle, List.mem_append, List.mem_map] at hw
    rcases hw with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact List.cons_ne_nil _ _

lemma hasDerivAt_list_sum {α : Type*} (L : List α) (f : α → ℝ → ℝ) (f' : α → ℝ) (x : ℝ)
    (h : ∀ a ∈ L, HasDerivAt (f a) (f' a) x) :
    HasDerivAt (fun t => (L.map (fun a => f a t)).sum) ((L.map f').sum) x := by
  induction L with
  | nil => simpa using hasDerivAt_const x (0 : ℝ)
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h a List.mem_cons_self).add (ih fun b hb => h b (List.mem_cons_of_mem a hb))

/-- Shuffle product theorem for power series on `[0, 1)` (pure 1D FTC / MVT, ZERO integrals!!):
`wordPow u x * wordPow v x = ((shuffle u v).map (fun w => wordPow w x)).sum` for all `x ∈ [0, 1)`. -/
theorem wordPow_mul_eq_shuffle {u v : Word} (hu : ValidWord u) (hv : ValidWord v)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    wordPow u x * wordPow v x = ((shuffle u v).map (fun w => wordPow w x)).sum := by
  -- Strong induction on `n = u.length + v.length`
  suffices hmain : ∀ n : ℕ, ∀ u v : Word, u.length + v.length = n →
      ValidWord u → ValidWord v → ∀ x : ℝ, 0 ≤ x → x < 1 →
      wordPow u x * wordPow v x = ((shuffle u v).map (fun w => wordPow w x)).sum from
    hmain (u.length + v.length) u v rfl hu hv x hx0 hx1
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u v hlen hu hv x hx0 hx1
    cases u with
    | nil => simp [wordPow_nil, shuffle]
    | cons a u' =>
      cases v with
      | nil => simp [wordPow_nil, shuffle]
      | cons b v' =>
        have hu' : ValidWord u' := validWord_tail hu
        have hv' : ValidWord v' := validWord_tail hv
        set g : ℝ → ℝ := fun t =>
          wordPow (a :: u') t * wordPow (b :: v') t -
            ((shuffle (a :: u') (b :: v')).map (fun w => wordPow w t)).sum
        have hg0 : g 0 = 0 := by
          simp only [g, wordPow_zero hu (List.cons_ne_nil a u'), zero_mul, zero_sub, neg_eq_zero]
          refine List.sum_eq_zero fun r hr => ?_
          rcases List.mem_map.mp hr with ⟨w, hw, rfl⟩
          exact wordPow_zero (shuffle_valid hu hv w hw) (shuffle_ne_nil (Or.inl (List.cons_ne_nil _ _)) w hw)
        have hcont : ContinuousOn g (Set.Icc 0 x) := by
          have hc1 : ContinuousOn (fun t => wordPow (a :: u') t * wordPow (b :: v') t) (Set.Icc 0 x) :=
            ((continuousOn_wordPow _).mono fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩).mul
            ((continuousOn_wordPow _).mono fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
          have hc_sum : ∀ L : List Word, ContinuousOn (fun t => (L.map (fun w => wordPow w t)).sum) (Set.Icc 0 x) := by
            intro L
            induction L with
            | nil => simp; exact continuousOn_const
            | cons w ws ihL =>
              simp only [List.map_cons, List.sum_cons]
              exact ((continuousOn_wordPow w).mono fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩).add ihL
          exact hc1.sub (hc_sum _)
        have hder0 : ∀ t ∈ Set.Ioo (0 : ℝ) x, HasDerivAt g 0 t := by
          intro t ht
          have ht1 : t < 1 := lt_trans ht.2 hx1
          have hdL : HasDerivAt (fun t => wordPow (a :: u') t * wordPow (b :: v') t)
              ((omegaForm a t * wordPow u' t) * wordPow (b :: v') t +
               wordPow (a :: u') t * (omegaForm b t * wordPow v' t)) t :=
            (hasDerivAt_wordPow_cons hu ht.1 ht1).mul (hasDerivAt_wordPow_cons hv ht.1 ht1)
          have hdR : HasDerivAt (fun t => ((shuffle (a :: u') (b :: v')).map (fun w => wordPow w t)).sum)
              (((shuffle u' (b :: v')).map (fun w => omegaForm a t * wordPow w t)).sum +
               ((shuffle (a :: u') v').map (fun w => omegaForm b t * wordPow w t)).sum) t := by
            have h1 := hasDerivAt_list_sum ((shuffle u' (b :: v')).map (a :: ·))
              (fun w s => wordPow w s)
              (fun w => match w with | [] => 0 | c :: r => omegaForm c t * wordPow r t) t
              (fun w hw => by
                rcases List.mem_map.mp hw with ⟨w', hw', rfl⟩
                have hvw' : ValidWord (a :: w') :=
                  validWord_cons_of_nonempty (shuffle_ne_nil (Or.inr (List.cons_ne_nil _ _)) w' hw')
                    (shuffle_valid hu' hv w' hw')
                exact hasDerivAt_wordPow_cons hvw' ht.1 ht1)
            have h2 := hasDerivAt_list_sum ((shuffle (a :: u') v').map (b :: ·))
              (fun w s => wordPow w s)
              (fun w => match w with | [] => 0 | c :: r => omegaForm c t * wordPow r t) t
              (fun w hw => by
                rcases List.mem_map.mp hw with ⟨w', hw', rfl⟩
                have hvw' : ValidWord (b :: w') :=
                  validWord_cons_of_nonempty (shuffle_ne_nil (Or.inl (List.cons_ne_nil _ _)) w' hw')
                    (shuffle_valid hu hv' w' hw')
                exact hasDerivAt_wordPow_cons hvw' ht.1 ht1)
            have hsum := h1.fun_add h2
            have hfun : (fun s => ((shuffle (a :: u') (b :: v')).map (fun w => wordPow w s)).sum) =
                (fun s => ((shuffle u' (b :: v')).map (a :: ·) |>.map (fun w => wordPow w s)).sum +
                  ((shuffle (a :: u') v').map (b :: ·) |>.map (fun w => wordPow w s)).sum) := by
              ext s; simp only [shuffle, List.map_append, List.sum_append]
            have hder_eq :
                (((shuffle u' (b :: v')).map (a :: ·) |>.map
                    (fun w => match w with | [] => 0 | c :: r => omegaForm c t * wordPow r t)).sum +
                  ((shuffle (a :: u') v').map (b :: ·) |>.map
                    (fun w => match w with | [] => 0 | c :: r => omegaForm c t * wordPow r t)).sum) =
                (((shuffle u' (b :: v')).map (fun w => omegaForm a t * wordPow w t)).sum +
                  ((shuffle (a :: u') v').map (fun w => omegaForm b t * wordPow w t)).sum) := by
              simp only [List.map_map, Function.comp_def]
            rw [hfun, ← hder_eq]
            exact hsum
          have heq1 := ih (u'.length + (b :: v').length) (by simp only [List.length_cons] at hlen ⊢; omega)
            u' (b :: v') rfl hu' hv t (le_of_lt ht.1) ht1
          have heq2 := ih ((a :: u').length + v'.length) (by simp only [List.length_cons] at hlen ⊢; omega)
            (a :: u') v' rfl hu hv' t (le_of_lt ht.1) ht1
          have hpull : ∀ (c : ℝ) (L : List Word),
              (L.map (fun w => c * wordPow w t)).sum = c * (L.map (fun w => wordPow w t)).sum := by
            intro c L
            induction L with
            | nil => simp
            | cons w ws ihL => simp only [List.map_cons, List.sum_cons, ihL]; ring
          have hzero : ((omegaForm a t * wordPow u' t) * wordPow (b :: v') t +
               wordPow (a :: u') t * (omegaForm b t * wordPow v' t)) -
              (((shuffle u' (b :: v')).map (fun w => omegaForm a t * wordPow w t)).sum +
               ((shuffle (a :: u') v').map (fun w => omegaForm b t * wordPow w t)).sum) = 0 := by
            rw [hpull, hpull, ← heq1, ← heq2]
            ring
          have hdsub := hdL.sub hdR
          rw [hzero] at hdsub
          exact hdsub
        have hgx : g x = g 0 := eq_of_hasDerivAt_zero_Icc hx0 hcont hder0
        linarith [hgx, hg0]

/-- Convergent shuffle product: for convergent `a, b`,
`mzv a * mzv b = ((shuffle (compToWord a) (compToWord b)).map (fun w => mzv (wordToComp w))).sum`. -/
theorem mzv_mul_eq_shuffle {a b : Comp} (ha : ConvComp a) (hb : ConvComp b) :
    mzv a * mzv b = ((shuffle (compToWord a) (compToWord b)).map (fun w => mzv (wordToComp w))).sum := by
  have hconv_sh : ∀ w ∈ shuffle (compToWord a) (compToWord b), ConvComp (wordToComp w) := by
    cases a with
    | nil =>
      intro w hw
      simp only [compToWord, shuffle, List.mem_singleton] at hw
      rw [hw, wordToComp_compToWord hb.valid]
      exact hb
    | cons sa ra =>
      cases b with
      | nil =>
        intro w hw
        have hsh_nil : shuffle (compToWord (sa :: ra)) [] = [compToWord (sa :: ra)] := by
          cases h : compToWord (sa :: ra) <;> simp [shuffle]
        simp only [compToWord] at hw
        change w ∈ shuffle (compToWord (sa :: ra)) [] at hw
        rw [hsh_nil, List.mem_singleton] at hw
        rw [hw, wordToComp_compToWord ha.valid]
        exact ha
      | cons sb rb =>
        rcases compToWord_head_false ha.1 with ⟨wa, hwa⟩
        rcases compToWord_head_false hb.1 with ⟨wb, hwb⟩
        intro w hw
        rw [hwa, hwb] at hw
        simp only [shuffle, List.mem_append, List.mem_map] at hw
        have hva := compToWord_valid ha.valid
        have hvb := compToWord_valid hb.valid
        rw [hwa] at hva; rw [hwb] at hvb
        have hva' : ValidWord wa := validWord_tail hva
        have hvb' : ValidWord wb := validWord_tail hvb
        rcases hw with ⟨w', hw', rfl⟩ | ⟨w', hw', rfl⟩
        · exact wordToComp_conv_of_false (shuffle_valid hva' hvb w' hw')
            (shuffle_ne_nil (Or.inr (List.cons_ne_nil _ _)) w' hw')
        · exact wordToComp_conv_of_false (shuffle_valid hva hvb' w' hw')
            (shuffle_ne_nil (Or.inl (List.cons_ne_nil _ _)) w' hw')
  have hlhs : Tendsto (fun x => wordPow (compToWord a) x * wordPow (compToWord b) x)
      (𝓝[<] 1) (𝓝 (mzv a * mzv b)) := by
    have h1 : wordPow (compToWord a) = mzvPow a := by
      ext x; simp only [wordPow, wordToComp_compToWord ha.valid]
    have h2 : wordPow (compToWord b) = mzvPow b := by
      ext x; simp only [wordPow, wordToComp_compToWord hb.valid]
    rw [h1, h2]
    exact (tendsto_mzvPow_one ha).mul (tendsto_mzvPow_one hb)
  have hrhs : Tendsto (fun x => ((shuffle (compToWord a) (compToWord b)).map (fun w => wordPow w x)).sum)
      (𝓝[<] 1) (𝓝 (((shuffle (compToWord a) (compToWord b)).map (fun w => mzv (wordToComp w))).sum)) := by
    have hgen : ∀ L : List Word, (∀ w ∈ L, ConvComp (wordToComp w)) →
        Tendsto (fun x => (L.map (fun w => wordPow w x)).sum)
          (𝓝[<] 1) (𝓝 ((L.map (fun w => mzv (wordToComp w))).sum)) := by
      intro L hL
      induction L with
      | nil => simp
      | cons w ws ih =>
        simp only [List.map_cons, List.sum_cons]
        exact (tendsto_mzvPow_one (hL w List.mem_cons_self)).add
          (ih fun w' hw' => hL w' (List.mem_cons_of_mem w hw'))
    exact hgen _ hconv_sh
  have hev : (fun x => wordPow (compToWord a) x * wordPow (compToWord b) x) =ᶠ[𝓝[<] 1]
      (fun x => ((shuffle (compToWord a) (compToWord b)).map (fun w => wordPow w x)).sum) := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with x hx
    exact wordPow_mul_eq_shuffle (compToWord_valid ha.valid) (compToWord_valid hb.valid) (le_of_lt hx.1) hx.2
  exact tendsto_nhds_unique (hlhs.congr' hev) hrhs

/-- **Finite Double Shuffle (`FDS`)**: for any convergent compositions `a, b`,
`((stuffle a b).map mzv).sum = ((shuffle (compToWord a) (compToWord b)).map (fun w => mzv (wordToComp w))).sum`. -/
theorem fds_eq {a b : Comp} (ha : ConvComp a) (hb : ConvComp b) :
    ((stuffle a b).map mzv).sum =
      ((shuffle (compToWord a) (compToWord b)).map (fun w => mzv (wordToComp w))).sum := by
  rw [← mzv_mul_eq_stuffle ha hb, mzv_mul_eq_shuffle ha hb]

/-! ### Regularized Double Shuffle with `[1]` (`RDS1`) -/

/-- The convergent remainder of `stuffle a [1]` after removing the single divergent term `1 :: a`. -/
def stuffleOneRest : Comp → List Comp
  | [] => []
  | x :: xs => (stuffle xs [1]).map (x :: ·) ++ [(x + 1) :: xs]

/-- The convergent remainder of `shuffle (compToWord a) [true]` after removing `true :: compToWord a`
(which corresponds to `1 :: a`). -/
def shuffleOneRest (a : Comp) : List Comp :=
  match compToWord a with
  | [] => []
  | b :: rest => ((shuffle rest [true]).map (b :: ·)).map wordToComp

lemma stuffle_one_eq (s : ℕ) (rest : Comp) :
    stuffle (s :: rest) [1] =
      (stuffle rest [1]).map (s :: ·) ++ [1 :: s :: rest] ++ [(s + 1) :: rest] := by
  cases rest <;> simp [stuffle]

lemma stuffleOneRest_conv {s : ℕ} {rest : Comp} (hs : 2 ≤ s) (hrest : ValidComp rest) :
    ∀ c ∈ stuffleOneRest (s :: rest), ConvComp c := by
  intro c hc
  simp only [stuffleOneRest, List.mem_append, List.mem_map, List.mem_singleton] at hc
  have h1v : ValidComp [1] := ⟨le_refl 1, trivial⟩
  rcases hc with ⟨d, hd, rfl⟩ | rfl
  · exact ⟨hs, stuffle_valid hrest h1v d hd⟩
  · exact ⟨by omega, hrest⟩

lemma shuffleOneRest_conv {s : ℕ} {rest : Comp} (hs : 2 ≤ s) (hrest : ValidComp rest) :
    ∀ c ∈ shuffleOneRest (s :: rest), ConvComp c := by
  rcases compToWord_head_false (rest := rest) hs with ⟨w', hw'⟩
  have hvw := compToWord_valid (c := s :: rest) ⟨by omega, hrest⟩
  rw [hw'] at hvw
  have hvw' : ValidWord w' := validWord_tail hvw
  intro c hc
  unfold shuffleOneRest at hc
  rw [hw'] at hc
  simp only [List.mem_map] at hc
  rcases hc with ⟨w1, ⟨w2, hw2, rfl⟩, rfl⟩
  exact wordToComp_conv_of_false (shuffle_valid hvw' (show ValidWord [true] from trivial) w2 hw2)
    (shuffle_ne_nil (Or.inr (List.cons_ne_nil _ _)) w2 hw2)

/-- Elementary limit `√u * (-log u) → 0` as `u → 0⁺`. -/
lemma tendsto_sqrt_mul_neg_log_zero :
    Tendsto (fun u : ℝ => Real.sqrt u * (-Real.log u)) (𝓝[>] 0) (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero
  have hcomp := h.comp tendsto_inv_nhdsGT_zero
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu_pos : 0 < u := hu
  simp only [Function.comp_apply, Real.log_inv]
  rw [Real.inv_rpow (le_of_lt hu_pos), div_inv_eq_mul, ← Real.sqrt_eq_rpow]
  ring

/-- **Regularized Double Shuffle with `[1]` (`RDS1`)**: for any nonempty convergent `a = s :: rest`,
`((stuffleOneRest (s :: rest)).map mzv).sum = ((shuffleOneRest (s :: rest)).map mzv).sum`. -/
theorem rds1_eq {s : ℕ} {rest : Comp} (hs : 2 ≤ s) (hrest : ValidComp rest) :
    ((stuffleOneRest (s :: rest)).map mzv).sum =
      ((shuffleOneRest (s :: rest)).map mzv).sum := by
  set a : Comp := s :: rest
  have ha : ConvComp a := ⟨hs, hrest⟩
  -- Step 1: Identify `((stuffleOneRest a).map mzv).sum` with `∑' k, (mzv a - mzvTail a (k + 1)) / (k + 1)`!
  -- First, bound `mzv a - mzvTail a (k + 1) ≤ C * (k + 1)^(-3/4)`:
  have htail_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ,
      0 ≤ mzv a - mzvTail a (k + 1) ∧ mzv a - mzvTail a (k + 1) ≤ C * ((k : ℝ) + 1) ^ (-(3 / 4 : ℝ)) := by
    rcases mzvTail_le_rpow_quarter hrest with ⟨C0, hC0, hC⟩
    -- Use `(1 / (n+1)^s) * mzvTail rest (n+1) ≤ C0 * 2^(1/4) * (n+1)^(-7/4)`
    -- and integral/telescoping bound `∑_{n ≥ k} (n+1)^(-7/4) ≤ 8 * (k+1)^(-3/4)`!
    -- Elementary telescoping: for `m ≥ 1`, `((m:ℝ))^(-7/4) ≤ (4/3) * ((m:ℝ)^(-3/4) - (m+1)^(-3/4))`?
    -- Actually check `m^(-3/4) - (m+1)^(-3/4) ≥ (3/4) * (m+1)^(-7/4)` by MVT on `t^(-3/4)`!
    -- So `(m+1)^(-7/4) ≤ (4/3) * (m^(-3/4) - (m+1)^(-3/4))`, which sums from `m = k` to `∞` cleanly!
    have hstep_rpow : ∀ m : ℕ, 1 ≤ m →
        ((m : ℝ) + 1) ^ (-(7 / 4 : ℝ)) ≤ (4 / 3 : ℝ) * ((m : ℝ) ^ (-(3 / 4 : ℝ)) - ((m : ℝ) + 1) ^ (-(3 / 4 : ℝ))) := by
      intro m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hsub := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ (-(3 / 4 : ℝ)))
        (fun t : ℝ => (-(3 / 4 : ℝ)) * t ^ (-(7 / 4 : ℝ)))
        (show (m : ℝ) < (m : ℝ) + 1 by linarith)
        (continuousOn_id.rpow_const fun t ht => Or.inl (ne_of_gt (lt_of_lt_of_le hm_pos ht.1)))
        (fun t ht => by
          have ht0 : 0 < t := lt_trans hm_pos ht.1
          simpa [show -(3 / 4 : ℝ) - 1 = -(7 / 4 : ℝ) by norm_num] using
            (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt ht0)) (p := -(3 / 4 : ℝ))))
      rcases hsub with ⟨ξ, hξ, hslope⟩
      have hξ_pos : 0 < ξ := lt_trans hm_pos hξ.1
      have hξ_le : ξ ≤ (m : ℝ) + 1 := le_of_lt hξ.2
      have hpow_le : ((m : ℝ) + 1) ^ (-(7 / 4 : ℝ)) ≤ ξ ^ (-(7 / 4 : ℝ)) := by
        rw [Real.rpow_neg (by linarith), Real.rpow_neg (le_of_lt hξ_pos)]
        exact inv_anti₀ (Real.rpow_pos_of_pos hξ_pos _) (Real.rpow_le_rpow (le_of_lt hξ_pos) hξ_le (by norm_num))
      have hdiff : ((m : ℝ) + 1) ^ (-(3 / 4 : ℝ)) - (m : ℝ) ^ (-(3 / 4 : ℝ)) =
          -(3 / 4 : ℝ) * ξ ^ (-(7 / 4 : ℝ)) := by
        have h1 : ((m : ℝ) + 1) - (m : ℝ) = 1 := by ring
        rw [h1, div_one] at hslope
        linarith
      linarith
    have hsum_tail : ∀ k : ℕ, 1 ≤ k →
        ∑' n : ℕ, ((n + k : ℕ) + 1 : ℝ) ^ (-(7 / 4 : ℝ)) ≤ (4 / 3 : ℝ) * (k : ℝ) ^ (-(3 / 4 : ℝ)) := by
      intro k hk
      have hs74 : Summable (fun n : ℕ => ((n + k : ℕ) + 1 : ℝ) ^ (-(7 / 4 : ℝ))) := by
        have h1 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ (7 / 4 : ℝ)) :=
          Real.summable_one_div_nat_rpow.mpr (by norm_num)
        exact (h1.comp_injective (fun i j h => by dsimp at h; omega : Function.Injective (fun n => n + k + 1))).congr fun n => by
          simp only [Function.comp_apply, one_div, Nat.cast_add, Nat.cast_one,
            Real.rpow_neg (by positivity : (0 : ℝ) ≤ (n : ℝ) + (k : ℝ) + 1)]
      refine le_of_tendsto hs74.hasSum.tendsto_sum_nat (Eventually.of_forall fun N => ?_)
      have htele : ∑ n ∈ Finset.range N, ((n + k : ℕ) + 1 : ℝ) ^ (-(7 / 4 : ℝ)) ≤
          (4 / 3 : ℝ) * ((k : ℝ) ^ (-(3 / 4 : ℝ)) - ((N + k : ℕ) : ℝ) ^ (-(3 / 4 : ℝ))) := by
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ]
          have h1 := hstep_rpow (N + k) (by omega)
          have heq : (((N + k : ℕ) : ℝ) + 1) = ((N + 1 + k : ℕ) : ℝ) := by push_cast; ring
          rw [heq] at h1
          have heq2 : ((N + k : ℕ) + 1 : ℝ) = ((N + 1 + k : ℕ) : ℝ) := by push_cast; ring
          rw [heq2]
          linarith
      have hnn : (0 : ℝ) ≤ ((N + k : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) := by positivity
      linarith
    set C1 : ℝ := max (mzv a) (C0 * 2 ^ (1 / 4 : ℝ) * (4 / 3 : ℝ) * 2 ^ (3 / 4 : ℝ))
    have hmzv_nn : 0 ≤ mzv a :=
      ge_of_tendsto (tendsto_mzvTail ha) (Eventually.of_forall fun N => mzvTail_nonneg a N)
    refine ⟨C1, le_trans hmzv_nn (le_max_left _ _), fun k => ?_⟩
    refine ⟨sub_nonneg.mpr (mzvTail_le_mzv ha (k + 1)), ?_⟩
    by_cases hk0 : k = 0
    · subst hk0
      simp only [Nat.cast_zero, zero_add, Real.one_rpow, mul_one, mzvTail_one, sub_zero, a]
      exact le_max_left _ _
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hs_mzv := summable_mzv_term hs hrest
      have hrem : mzv a - mzvTail a (k + 1) =
          ∑' n : ℕ, (1 / (((n + k : ℕ) : ℝ) + 1) ^ s) * mzvTail rest (n + k + 1) := by
        simp only [a, mzv, mzvTail_eq_sum_range]
        rw [← hs_mzv.sum_add_tsum_nat_add k]
        ring
      rw [hrem]
      have hs_shift : Summable (fun n : ℕ => ((n + k : ℕ) + 1 : ℝ) ^ (-(7 / 4 : ℝ))) := by
        have h1 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ (7 / 4 : ℝ)) :=
          Real.summable_one_div_nat_rpow.mpr (by norm_num)
        exact (h1.comp_injective (fun a b h => by dsimp at h; omega : Function.Injective (fun n => n + k + 1))).congr fun n => by
          simp only [Function.comp_apply, one_div, Nat.cast_add, Nat.cast_one,
            Real.rpow_neg (by positivity : (0 : ℝ) ≤ (n : ℝ) + (k : ℝ) + 1)]
      have hle_t : ∑' n : ℕ, (1 / (((n + k : ℕ) : ℝ) + 1) ^ s) * mzvTail rest (n + k + 1) ≤
          (C0 * 2 ^ (1 / 4 : ℝ)) * ∑' n : ℕ, ((n + k : ℕ) + 1 : ℝ) ^ (-(7 / 4 : ℝ)) := by
        rw [← tsum_mul_left]
        refine ((summable_nat_add_iff k).mpr hs_mzv).tsum_le_tsum (fun n => ?_) (hs_shift.mul_left _)
        set m := n + k
        have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hpow2 : ((m : ℝ) + 1) ^ (2 : ℕ) ≤ ((m : ℝ) + 1) ^ s :=
          pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) hs
        have hinv : 1 / ((m : ℝ) + 1) ^ s ≤ 1 / ((m : ℝ) + 1) ^ (2 : ℕ) :=
          one_div_le_one_div_of_le (by positivity) hpow2
        have htail : mzvTail rest (m + 1) ≤ C0 * 2 ^ (1 / 4 : ℝ) * ((m : ℝ) + 1) ^ (1 / 4 : ℝ) := by
          have h := hC (m + 1)
          have h2 : (((m + 1 : ℕ) : ℝ) + 1) ≤ 2 * ((m : ℝ) + 1) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
          have h3 : (((m + 1 : ℕ) : ℝ) + 1) ^ (1 / 4 : ℝ) ≤ (2 * ((m : ℝ) + 1)) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (by positivity) h2 (by norm_num)
          rw [Real.mul_rpow (by norm_num) (le_of_lt hm1)] at h3
          calc mzvTail rest (m + 1) ≤ C0 * (((m + 1 : ℕ) : ℝ) + 1) ^ (1 / 4 : ℝ) := h
            _ ≤ C0 * (2 ^ (1 / 4 : ℝ) * ((m : ℝ) + 1) ^ (1 / 4 : ℝ)) := mul_le_mul_of_nonneg_left h3 hC0
            _ = C0 * 2 ^ (1 / 4 : ℝ) * ((m : ℝ) + 1) ^ (1 / 4 : ℝ) := by ring
        calc (1 / ((m : ℝ) + 1) ^ s) * mzvTail rest (m + 1)
            ≤ (1 / ((m : ℝ) + 1) ^ (2 : ℕ)) * (C0 * 2 ^ (1 / 4 : ℝ) * ((m : ℝ) + 1) ^ (1 / 4 : ℝ)) :=
              mul_le_mul hinv htail (mzvTail_nonneg rest (m + 1)) (by positivity)
          _ = C0 * 2 ^ (1 / 4 : ℝ) * (((m : ℝ) + 1) ^ (1 / 4 : ℝ) * ((m : ℝ) + 1) ^ (-(2 : ℝ))) := by
              rw [Real.rpow_neg (le_of_lt hm1), Real.rpow_two]; ring
          _ = C0 * 2 ^ (1 / 4 : ℝ) * ((m : ℝ) + 1) ^ (-(7 / 4 : ℝ)) := by
              rw [← Real.rpow_add hm1]; norm_num
      have hk_r : (k : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 2 ^ (3 / 4 : ℝ) * ((k : ℝ) + 1) ^ (-(3 / 4 : ℝ)) := by
        have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have h2k : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by linarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk1]
        have h1 : ((k : ℝ) + 1) ^ (3 / 4 : ℝ) ≤ (2 * (k : ℝ)) ^ (3 / 4 : ℝ) :=
          Real.rpow_le_rpow (by positivity) h2k (by norm_num)
        rw [Real.mul_rpow (by norm_num) (le_of_lt hkpos)] at h1
        rw [Real.rpow_neg (le_of_lt hkpos), Real.rpow_neg (by positivity),
            ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) _)]
        have h2 : ((k : ℝ) ^ (3 / 4 : ℝ))⁻¹ * ((k : ℝ) + 1) ^ (3 / 4 : ℝ) ≤ 2 ^ (3 / 4 : ℝ) := by
          rw [inv_mul_le_iff₀ (Real.rpow_pos_of_pos hkpos _)]
          linarith
        linarith
      calc ∑' n : ℕ, (1 / (((n + k : ℕ) : ℝ) + 1) ^ s) * mzvTail rest (n + k + 1)
          ≤ (C0 * 2 ^ (1 / 4 : ℝ)) * ((4 / 3 : ℝ) * (k : ℝ) ^ (-(3 / 4 : ℝ))) :=
            le_trans hle_t (mul_le_mul_of_nonneg_left (hsum_tail k hk1) (by positivity))
        _ ≤ (C0 * 2 ^ (1 / 4 : ℝ)) * ((4 / 3 : ℝ) * (2 ^ (3 / 4 : ℝ) * ((k : ℝ) + 1) ^ (-(3 / 4 : ℝ)))) := by
            gcongr
        _ = (C0 * 2 ^ (1 / 4 : ℝ) * (4 / 3 : ℝ) * 2 ^ (3 / 4 : ℝ)) * ((k : ℝ) + 1) ^ (-(3 / 4 : ℝ)) := by ring
        _ ≤ C1 * ((k : ℝ) + 1) ^ (-(3 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  rcases htail_bound with ⟨Ct, hCt0, hCt⟩
  -- Step 2: Summability of `(mzv a - mzvTail a (k + 1)) / (k + 1)` and equality with `((stuffleOneRest a).map mzv).sum`!
  have hs_diff : Summable (fun k : ℕ => (mzv a - mzvTail a (k + 1)) / ((k : ℝ) + 1)) := by
    have hbase : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ (-(7 / 4 : ℝ))) := by
      have h1 : Summable (fun k : ℕ => 1 / (k : ℝ) ^ (7 / 4 : ℝ)) :=
        Real.summable_one_div_nat_rpow.mpr (by norm_num)
      exact (h1.comp_injective Nat.succ_injective).congr fun k => by
        simp only [Function.comp_apply, Nat.cast_succ, one_div, Real.rpow_neg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
    refine Summable.of_nonneg_of_le (fun k => div_nonneg (hCt k).1 (by positivity)) (fun k => ?_) (hbase.mul_left Ct)
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    calc (mzv a - mzvTail a (k + 1)) / ((k : ℝ) + 1)
        ≤ (Ct * ((k : ℝ) + 1) ^ (-(3 / 4 : ℝ))) / ((k : ℝ) + 1) :=
          div_le_div_of_nonneg_right (hCt k).2 (le_of_lt hk1)
      _ = Ct * (((k : ℝ) + 1) ^ (-(3 / 4 : ℝ)) * ((k : ℝ) + 1) ^ (-(1 : ℝ))) := by
          rw [Real.rpow_neg_one]; ring
      _ = Ct * ((k : ℝ) + 1) ^ (-(7 / 4 : ℝ)) := by
          rw [← Real.rpow_add hk1]; norm_num
  have hstuf_eq : ((stuffleOneRest a).map mzv).sum =
      ∑' k : ℕ, (mzv a - mzvTail a (k + 1)) / ((k : ℝ) + 1) := by
    -- At finite `N`, `((stuffleOneRest a).map (fun c => mzvTail c (N + 1))).sum`
    -- `= harm (N + 1) * mzvTail a (N + 1) - mzvTail (1 :: a) (N + 1)`
    -- `= ∑ k ∈ range N, (mzvTail a (N + 1) - mzvTail a (k + 1)) / (k + 1)`
    -- `= ∑ k ∈ range N, (mzv a - mzvTail a (k + 1)) / (k + 1) - harm (N + 1) * (mzv a - mzvTail a (N + 1))`!
    have hfin : ∀ N : ℕ,
        ((stuffleOneRest a).map (fun c => mzvTail c (N + 1))).sum =
        (∑ k ∈ Finset.range N, (mzv a - mzvTail a (k + 1)) / ((k : ℝ) + 1)) -
          harm (N + 1) * (mzv a - mzvTail a (N + 1)) := by
      intro N
      have hst := mzvTail_mul_eq_stuffle a [1] (N + 1)
      have h1_tail : mzvTail [1] (N + 1) = harm (N + 1) := by
        simp [mzvTail, harm]
      rw [h1_tail] at hst
      have hst_split : ((stuffle a [1]).map (fun c => mzvTail c (N + 1))).sum =
          ((stuffleOneRest a).map (fun c => mzvTail c (N + 1))).sum + mzvTail (1 :: a) (N + 1) := by
        simp only [a, stuffle_one_eq, stuffleOneRest, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        ring
      have h1a : mzvTail (1 :: a) (N + 1) = ∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1)) * mzvTail a (k + 1) := by
        simpa [pow_one] using mzvTail_eq_sum_range 1 a N
      have hharm : harm (N + 1) = ∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1)) := by
        simpa [mzvTail, harm, pow_one] using mzvTail_eq_sum_range 1 [] N
      have hsum_eq : (∑ k ∈ Finset.range N, (mzv a - mzvTail a (k + 1)) / ((k : ℝ) + 1)) =
          harm (N + 1) * mzv a - mzvTail (1 :: a) (N + 1) := by
        rw [hharm, h1a, Finset.sum_mul, ← Finset.sum_sub_distrib]
        congr 1; ext k; ring
      linarith
    have hlimL : Tendsto (fun N : ℕ => ((stuffleOneRest a).map (fun c => mzvTail c (N + 1))).sum)
        atTop (𝓝 (((stuffleOneRest a).map mzv).sum)) := by
      have hgen : ∀ L : List Comp, (∀ c ∈ L, ConvComp c) →
          Tendsto (fun N : ℕ => (L.map (fun c => mzvTail c (N + 1))).sum) atTop (𝓝 ((L.map mzv).sum)) := by
        intro L hL
        induction L with
        | nil => simp
        | cons c cs ih =>
          simp only [List.map_cons, List.sum_cons]
          exact ((tendsto_mzvTail (hL c List.mem_cons_self)).comp (tendsto_add_atTop_nat 1)).add
            (ih fun d hd => hL d (List.mem_cons_of_mem c hd))
      exact hgen _ (stuffleOneRest_conv hs hrest)
    have herr : Tendsto (fun N : ℕ => harm (N + 1) * (mzv a - mzvTail a (N + 1))) atTop (𝓝 0) := by
      have hhi : Tendsto (fun N : ℕ => (8 * Ct) * ((N : ℝ) + 1) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
        have h0 : Tendsto (fun N : ℕ => ((N : ℝ) + 1) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
          (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using h0.const_mul (8 * Ct)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi
        (fun N => mul_nonneg (harm_nonneg (N + 1)) (hCt N).1) (fun N => ?_)
      have h1 := harm_le_rpow (α := 1 / 4) (by norm_num) (N + 1)
      have h2 := (hCt N).2
      have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      calc harm (N + 1) * (mzv a - mzvTail a (N + 1))
          ≤ ((2 / (1 / 4 : ℝ)) * (((N + 1 : ℕ) : ℝ)) ^ (1 / 4 : ℝ)) * (Ct * ((N : ℝ) + 1) ^ (-(3 / 4 : ℝ))) :=
            mul_le_mul h1 h2 (hCt N).1 (by positivity)
        _ = (8 * Ct) * (((N : ℝ) + 1) ^ (1 / 4 : ℝ) * ((N : ℝ) + 1) ^ (-(3 / 4 : ℝ))) := by
            push_cast; ring
        _ = (8 * Ct) * ((N : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
            rw [← Real.rpow_add hN1]; norm_num
    have hlimR : Tendsto (fun N : ℕ =>
        (∑ k ∈ Finset.range N, (mzv a - mzvTail a (k + 1)) / ((k : ℝ) + 1)) -
          harm (N + 1) * (mzv a - mzvTail a (N + 1)))
        atTop (𝓝 (∑' k : ℕ, (mzv a - mzvTail a (k + 1)) / ((k : ℝ) + 1))) := by
      simpa using hs_diff.hasSum.tendsto_sum_nat.sub herr
    simp_rw [hfin] at hlimL
    exact tendsto_nhds_unique hlimL hlimR
  -- Step 3: Show `((shuffleOneRest a).map mzv).sum = ∑' k, (mzv a - mzvTail a (k + 1)) / (k + 1)` by taking `x → 1⁻`!
  have hshuf_eq : ((shuffleOneRest a).map mzv).sum =
      ∑' k : ℕ, (mzv a - mzvTail a (k + 1)) / ((k : ℝ) + 1) := by
    rcases compToWord_head_false (rest := rest) hs with ⟨w', hw'⟩
    have hsh_x : ∀ x : ℝ, 0 ≤ x → x < 1 →
        ((shuffleOneRest a).map (fun c => mzvPow c x)).sum =
        (∑' k : ℕ, x ^ (k + 1) * ((mzv a - mzvTail a (k + 1)) / ((k : ℝ) + 1))) -
          (-Real.log (1 - x)) * (mzv a - mzvPow a x) := by
      intro x hx0 hx1
      have hsh := wordPow_mul_eq_shuffle (compToWord_valid ha.valid) (v := [true]) trivial hx0 hx1
      have hlog : wordPow [true] x = -Real.log (1 - x) := by
        have h1 : wordPow [true] x = ∑' n : ℕ, x ^ (n + 1) / ((n : ℝ) + 1) := by
          simp [wordPow, wordToComp, wordToCompAux, mzvPow, mzvTail]
        rw [h1]
        exact (Real.hasSum_pow_div_log_of_abs_lt_one (abs_lt.mpr ⟨by linarith, hx1⟩)).tsum_eq
      have hwa : wordPow (compToWord a) x = mzvPow a x := by
        simp [wordPow, wordToComp_compToWord ha.valid]
      rw [hwa, hlog] at hsh
      have hsplit : ((shuffle (compToWord a) [true]).map (fun w => wordPow w x)).sum =
          ((shuffleOneRest a).map (fun c => mzvPow c x)).sum + mzvPow (1 :: a) x := by
        have h_1a : mzvPow (wordToComp (true :: compToWord a)) x = mzvPow (1 :: a) x := by
          simp [wordToComp_cons_true, wordToComp_compToWord ha.valid]
        unfold shuffleOneRest
        rw [hw']
        simp only [shuffle, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
          List.map_map, Function.comp_def, wordPow]
        rw [← hw', h_1a]
      -- Also `(-log(1-x)) * mzv a - mzvPow (1 :: a) x = ∑' k, x^(k+1) * (mzv a - mzvTail a (k+1)) / (k+1)`!
      have hs_log : Summable (fun k : ℕ => (x ^ (k + 1) / ((k : ℝ) + 1)) * mzv a) :=
        (Real.hasSum_pow_div_log_of_abs_lt_one (abs_lt.mpr ⟨by linarith, hx1⟩)).summable.mul_right (mzv a)
      have hs_1a : Summable (fun k : ℕ => (x ^ (k + 1) / ((k : ℝ) + 1) ^ 1) * mzvTail a (k + 1)) :=
        summable_mzvPow_term (s := 1) ha.valid (abs_lt.mpr ⟨by linarith, hx1⟩)
      have htsum_eq : (-Real.log (1 - x)) * mzv a - mzvPow (1 :: a) x =
          ∑' k : ℕ, x ^ (k + 1) * ((mzv a - mzvTail a (k + 1)) / ((k : ℝ) + 1)) := by
        have hl : (-Real.log (1 - x)) * mzv a = ∑' k : ℕ, (x ^ (k + 1) / ((k : ℝ) + 1)) * mzv a := by
          rw [tsum_mul_right, (Real.hasSum_pow_div_log_of_abs_lt_one (abs_lt.mpr ⟨by linarith, hx1⟩)).tsum_eq]
        rw [hl, mzvPow, ← hs_log.tsum_sub hs_1a]
        congr 1; ext k; simp only [pow_one]; ring
      linarith
    have hlimL : Tendsto (fun x => ((shuffleOneRest a).map (fun c => mzvPow c x)).sum)
        (𝓝[<] 1) (𝓝 (((shuffleOneRest a).map mzv).sum)) := by
      have hgen : ∀ L : List Comp, (∀ c ∈ L, ConvComp c) →
          Tendsto (fun x => (L.map (fun c => mzvPow c x)).sum) (𝓝[<] 1) (𝓝 ((L.map mzv).sum)) := by
        intro L hL
        induction L with
        | nil => simp
        | cons c cs ih =>
          simp only [List.map_cons, List.sum_cons]
          exact (tendsto_mzvPow_one (hL c List.mem_cons_self)).add
            (ih fun d hd => hL d (List.mem_cons_of_mem c hd))
      exact hgen _ (shuffleOneRest_conv hs hrest)
    have hlim_sum : Tendsto (fun x => ∑' k : ℕ, x ^ (k + 1) * ((mzv a - mzvTail a (k + 1)) / ((k : ℝ) + 1)))
        (𝓝[<] 1) (𝓝 (∑' k : ℕ, (mzv a - mzvTail a (k + 1)) / ((k : ℝ) + 1))) := by
      refine tendsto_tsum_of_dominated_convergence hs_diff (fun k => ?_) ?_
      · have h1 : Tendsto (fun x : ℝ => x ^ (k + 1)) (𝓝[<] 1) (𝓝 1) := by
          have hc : Tendsto (fun x : ℝ => x ^ (k + 1)) (𝓝[<] 1) (𝓝 ((1 : ℝ) ^ (k + 1))) :=
            ((continuous_pow (k + 1) (M := ℝ)).tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
          simpa only [one_pow] using hc
        simpa only [one_mul] using h1.mul_const ((mzv a - mzvTail a (k + 1)) / ((k : ℝ) + 1))
      · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with x hx k
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (le_of_lt hx.1) _),
            abs_of_nonneg (div_nonneg (hCt k).1 (by positivity))]
        exact mul_le_of_le_one_left (div_nonneg (hCt k).1 (by positivity))
          (pow_le_one₀ (le_of_lt hx.1) (le_of_lt hx.2))
    have hlim_err : Tendsto (fun x => (-Real.log (1 - x)) * (mzv a - mzvPow a x)) (𝓝[<] 1) (𝓝 0) := by
      rcases mzv_sub_mzvPow_le_sqrt ha with ⟨Cs, _, hCs⟩
      have hhi : Tendsto (fun x : ℝ => Cs * (Real.sqrt (1 - x) * (-Real.log (1 - x)))) (𝓝[<] 1) (𝓝 0) := by
        simpa only [Function.comp_def, mul_zero] using (tendsto_sqrt_mul_neg_log_zero.comp tendsto_one_sub_nhdsLT).const_mul Cs
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
      · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with x hx
        have h0 : 0 ≤ 1 - x := by linarith [hx.2]
        have h1 : 1 - x ≤ 1 := by linarith [hx.1]
        have hlog_nn : 0 ≤ -Real.log (1 - x) := by linarith [Real.log_nonpos h0 h1]
        exact mul_nonneg hlog_nn (hCs x (le_of_lt hx.1) hx.2).1
      · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with x hx
        have h0 : 0 ≤ 1 - x := by linarith [hx.2]
        have h1 : 1 - x ≤ 1 := by linarith [hx.1]
        have hlog_nn : 0 ≤ -Real.log (1 - x) := by linarith [Real.log_nonpos h0 h1]
        calc (-Real.log (1 - x)) * (mzv a - mzvPow a x)
            ≤ (-Real.log (1 - x)) * (Cs * Real.sqrt (1 - x)) :=
              mul_le_mul_of_nonneg_left (hCs x (le_of_lt hx.1) hx.2).2 hlog_nn
          _ = Cs * (Real.sqrt (1 - x) * (-Real.log (1 - x))) := by ring
    have hev : (fun x => ((shuffleOneRest a).map (fun c => mzvPow c x)).sum) =ᶠ[𝓝[<] 1]
        (fun x => (∑' k : ℕ, x ^ (k + 1) * ((mzv a - mzvTail a (k + 1)) / ((k : ℝ) + 1))) -
          (-Real.log (1 - x)) * (mzv a - mzvPow a x)) := by
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with x hx
      exact hsh_x x (le_of_lt hx.1) hx.2
    have hlimR : Tendsto (fun x =>
        (∑' k : ℕ, x ^ (k + 1) * ((mzv a - mzvTail a (k + 1)) / ((k : ℝ) + 1))) -
          (-Real.log (1 - x)) * (mzv a - mzvPow a x))
        (𝓝[<] 1) (𝓝 (∑' k : ℕ, (mzv a - mzvTail a (k + 1)) / ((k : ℝ) + 1))) := by
      simpa using hlim_sum.sub hlim_err
    exact tendsto_nhds_unique (hlimL.congr' hev) hlimR
  rw [hstuf_eq, hshuf_eq]

/-! ### MZV Duality (`DUAL`) via 1-variable telescoping derivative (ZERO integrals!!) -/

/-- Dual word: reverse and flip `false ↔ true`. -/
def dualWord (w : Word) : Word := w.reverse.map (! ·)

/-- Dual composition of a convergent composition. -/
def dualComp (c : Comp) : Comp := wordToComp (dualWord (compToWord c))

lemma dualWord_nil : dualWord [] = [] := rfl

lemma dualWord_concat (u : Word) (a : Bool) :
    dualWord (u ++ [a]) = (!a) :: dualWord u := by
  simp [dualWord]

lemma dualWord_valid_of_head_false {u : Word} (h : ∃ u', u = false :: u') :
    ValidWord (dualWord u) ∧ dualWord u ≠ [] := by
  rcases h with ⟨u', rfl⟩
  have h1 : dualWord (false :: u') = dualWord u' ++ [true] := by
    simp [dualWord]
  rw [h1]
  have haux : ∀ L : Word, ValidWord (L ++ [true]) ∧ L ++ [true] ≠ [] := by
    intro L
    induction L with
    | nil => exact ⟨trivial, List.cons_ne_nil _ _⟩
    | cons b bs ih =>
      simp only [List.cons_append]
      exact ⟨validWord_cons_of_nonempty ih.2 ih.1, List.cons_ne_nil _ _⟩
  exact haux (dualWord u')

lemma dualComp_conv {s : ℕ} {rest : Comp} (hs : 2 ≤ s) (_hrest : ValidComp rest) :
    ConvComp (dualComp (s :: rest)) := by
  rcases compToWord_head_false (rest := rest) hs with ⟨w', hw'⟩
  have hvalid := dualWord_valid_of_head_false ⟨w', hw'⟩
  -- Since `compToWord (s :: rest)` ends with `true`, `dualWord` starts with `false`!
  have hend : ∃ u, compToWord (s :: rest) = u ++ [true] := by
    have haux : ∀ c : Comp, c ≠ [] → ∃ u, compToWord c = u ++ [true] := by
      intro c hc
      induction c with
      | nil => exact absurd rfl hc
      | cons r rs ih =>
        cases rs with
        | nil => exact ⟨List.replicate (r - 1) false, by simp [compToWord]⟩
        | cons r2 rs2 =>
          rcases ih (List.cons_ne_nil _ _) with ⟨u, hu⟩
          refine ⟨List.replicate (r - 1) false ++ true :: u, ?_⟩
          change List.replicate (r - 1) false ++ true :: compToWord (r2 :: rs2) = _
          rw [hu]
          simp [List.append_assoc]
    exact haux (s :: rest) (List.cons_ne_nil _ _)
  rcases hend with ⟨u, hu⟩
  unfold dualComp
  rw [hu, dualWord_concat]
  simp only [Bool.not_true]
  have hvw : ValidWord (false :: dualWord u) := by
    have := hvalid.1
    rw [hu, dualWord_concat] at this
    simpa using this
  cases hdu : dualWord u with
  | nil => rw [hdu] at hvw; exact False.elim hvw
  | cons b r =>
    rw [hdu] at hvw
    exact wordToComp_conv_of_false (validWord_tail hvw) (List.cons_ne_nil b r)

/-- Elementary bound: for nonempty `ValidComp c` and `x ∈ [0, 1/2]`, `mzvPow c x ≤ C * x`. -/
lemma mzvPow_le_mul_self {s : ℕ} {rest : Comp} (hrest : ValidComp rest) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 → mzvPow (s :: rest) x ≤ C * x := by
  have hs := summable_mzvPow_term (s := s) hrest (x := 1 / 2) (by norm_num)
  set C : ℝ := ∑' n : ℕ, ((1 / 2 : ℝ) ^ n / ((n : ℝ) + 1) ^ s) * mzvTail rest (n + 1)
  have hsC : Summable (fun n : ℕ => ((1 / 2 : ℝ) ^ n / ((n : ℝ) + 1) ^ s) * mzvTail rest (n + 1)) := by
    have h := hs.mul_left (2 : ℝ)
    refine h.congr fun n => ?_
    rw [pow_succ]; ring
  refine ⟨C, tsum_nonneg fun n => mul_nonneg (by positivity) (mzvTail_nonneg rest (n + 1)), fun x hx0 hx1 => ?_⟩
  unfold mzvPow
  have hsum_x := summable_mzvPow_term (s := s) hrest (abs_lt.mpr ⟨by linarith, by linarith⟩)
  rw [← tsum_mul_right]
  refine hsum_x.tsum_le_tsum (fun n => ?_) (hsC.mul_right x)
  rw [pow_succ]
  have hpow : x ^ n ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ hx0 hx1 n
  have h1 : x ^ n * x / ((n : ℝ) + 1) ^ s * mzvTail rest (n + 1) =
      (x ^ n / ((n : ℝ) + 1) ^ s * mzvTail rest (n + 1)) * x := by ring
  rw [h1]
  refine mul_le_mul_of_nonneg_right ?_ hx0
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpow (by positivity)) (mzvTail_nonneg rest (n + 1))

/-- Elementary limit `u * (-log u)^d → 0` as `u → 0⁺`. -/
lemma tendsto_self_mul_neg_log_pow_zero (d : ℕ) :
    Tendsto (fun u : ℝ => u * (-Real.log u) ^ d) (𝓝[>] 0) (𝓝 0) := by
  cases d with
  | zero =>
    simp only [pow_zero, mul_one]
    exact continuous_id.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := (0 : ℝ))
  | succ d =>
    have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / ((d : ℝ) + 1) by positivity)).tendsto_div_nhds_zero
    have hpow := h.pow (d + 1)
    rw [zero_pow (Nat.succ_ne_zero d)] at hpow
    have hcomp := hpow.comp tendsto_inv_nhdsGT_zero
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu_pos : 0 < u := hu
    simp only [Function.comp_apply, Real.log_inv, div_pow]
    rw [Real.inv_rpow (le_of_lt hu_pos), inv_pow, div_inv_eq_mul,
        ← Real.rpow_natCast (u ^ (1 / ((d : ℝ) + 1))) (d + 1),
        ← Real.rpow_mul (le_of_lt hu_pos)]
    have hexp : (1 / ((d : ℝ) + 1)) * ((d + 1 : ℕ) : ℝ) = 1 := by
      push_cast
      have : (d : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    rw [hexp, Real.rpow_one, mul_comm]

/-- Clean index-based **MZV Duality (`DUAL`)**: for any convergent nonempty `c = s :: rest`,
`mzv (s :: rest) = mzv (dualComp (s :: rest))`. -/
theorem dual_eq {s : ℕ} {rest : Comp} (hs : 2 ≤ s) (hrest : ValidComp rest) :
    mzv (s :: rest) = mzv (dualComp (s :: rest)) := by
  set w : Word := compToWord (s :: rest)
  have hw_valid : ValidWord w := compToWord_valid ⟨by omega, hrest⟩
  have hw_head : ∃ w', w = false :: w' := compToWord_head_false hs
  have htake_head : ∀ k : ℕ, 1 ≤ k → ∃ u', w.take k = false :: u' := by
    intro k hk
    rcases hw_head with ⟨w', hw'⟩
    cases k with
    | zero => omega
    | succ k' => exact ⟨w'.take k', by rw [hw']; simp⟩
  have hdrop_valid : ∀ k : ℕ, ValidWord (w.drop k) := by
    intro k
    have haux : ∀ (u : Word) (m : ℕ), ValidWord u → ValidWord (u.drop m) := by
      intro u m hu
      induction u generalizing m with
      | nil => simp; trivial
      | cons a r ih =>
        cases m with
        | zero => simpa using hu
        | succ m' =>
          simp only [List.drop_succ_cons]
          exact ih m' (validWord_tail hu)
    exact haux w k hw_valid
  have htake_dual_valid : ∀ k : ℕ, ValidWord (dualWord (w.take k)) := by
    intro k
    cases k with
    | zero => simp [dualWord]; trivial
    | succ k' => exact (dualWord_valid_of_head_false (htake_head (k' + 1) (Nat.succ_pos k'))).1
  set H : ℝ → ℝ := fun t =>
    ∑ k ∈ Finset.range (w.length + 1), wordPow (w.drop k) t * wordPow (dualWord (w.take k)) (1 - t)
  -- Step 1: For every `x ∈ (0, 1)`, `HasDerivAt H 0 x` (telescoping sum!)
  have hder0 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt H 0 x := by
    intro x hx
    set g : ℕ → ℝ := fun k =>
      if h : k < w.length then
        omegaForm (w[k]'h) x * wordPow (w.drop (k + 1)) x * wordPow (dualWord (w.take k)) (1 - x)
      else 0
    have hterm_der : ∀ k ∈ Finset.range (w.length + 1),
        HasDerivAt (fun t => wordPow (w.drop k) t * wordPow (dualWord (w.take k)) (1 - t))
          (g k - if 0 < k then g (k - 1) else 0) x := by
      intro k hk
      have hkle : k ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hd1 : HasDerivAt (wordPow (w.drop k))
          (if h : k < w.length then omegaForm (w[k]'h) x * wordPow (w.drop (k + 1)) x else 0) x := by
        by_cases hlt : k < w.length
        · rw [dif_pos hlt]
          have hdrop_eq : w.drop k = (w[k]'hlt) :: w.drop (k + 1) := List.drop_eq_getElem_cons hlt
          have hv : ValidWord ((w[k]'hlt) :: w.drop (k + 1)) := hdrop_eq ▸ hdrop_valid k
          rw [hdrop_eq]
          exact hasDerivAt_wordPow_cons hv hx.1 hx.2
        · rw [dif_neg hlt]
          have hnil : w.drop k = [] := List.drop_eq_nil_iff.mpr (by omega)
          rw [hnil]
          have hconst := hasDerivAt_const x (1 : ℝ)
          exact hconst
      have hd2 : HasDerivAt (fun t => wordPow (dualWord (w.take k)) (1 - t))
          (-(if h : 0 < k then omegaForm (w[k - 1]'(by omega)) x * wordPow (dualWord (w.take (k - 1))) (1 - x) else 0)) x := by
        by_cases hpos : 0 < k
        · rw [dif_pos hpos]
          have hkm1 : k - 1 < w.length := by omega
          have htake_eq : w.take k = w.take (k - 1) ++ [w[k - 1]'hkm1] := by
            have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hpos).symm
            conv_lhs => rw [hk_eq]
            exact List.take_succ_eq_append_getElem hkm1
          have hdual_eq : dualWord (w.take k) = (!(w[k - 1]'hkm1)) :: dualWord (w.take (k - 1)) := by
            rw [htake_eq, dualWord_concat]
          have hvd : ValidWord ((!(w[k - 1]'hkm1)) :: dualWord (w.take (k - 1))) := hdual_eq ▸ htake_dual_valid k
          have houter := hasDerivAt_wordPow_cons hvd (show 0 < 1 - x by linarith [hx.2]) (show 1 - x < 1 by linarith [hx.1])
          have hcomp : HasDerivAt (fun t => wordPow ((!(w[k - 1]'hkm1)) :: dualWord (w.take (k - 1))) (1 - t))
              ((omegaForm (!(w[k - 1]'hkm1)) (1 - x) * wordPow (dualWord (w.take (k - 1))) (1 - x)) * (-1)) x :=
            houter.comp x (hasDerivAt_one_sub x)
          have hom : omegaForm (!(w[k - 1]'hkm1)) (1 - x) = omegaForm (w[k - 1]'hkm1) x := by
            cases w[k - 1]'hkm1 <;> simp [omegaForm]
          rw [hom] at hcomp
          simp only [hdual_eq]
          convert hcomp using 1
          ring
        · rw [dif_neg hpos]
          have hk0 : k = 0 := by omega
          subst hk0
          simp only [List.take_zero, dualWord_nil, wordPow_nil, neg_zero]
          exact hasDerivAt_const x (1 : ℝ)
      have hmul := hd1.fun_mul hd2
      have hder_eq :
          (g k - if 0 < k then g (k - 1) else 0) =
          (if h : k < w.length then omegaForm (w[k]'h) x * wordPow (w.drop (k + 1)) x else 0) *
            wordPow (dualWord (w.take k)) (1 - x) +
          wordPow (w.drop k) x *
            -(if h : 0 < k then omegaForm (w[k - 1]'(by omega)) x * wordPow (dualWord (w.take (k - 1))) (1 - x) else 0) := by
        by_cases hlt : k < w.length <;> by_cases hpos : 0 < k
        · have hkm1 : k - 1 < w.length := by omega
          have hadd : k - 1 + 1 = k := Nat.sub_add_cancel hpos
          simp only [g, dif_pos hlt, dif_pos hpos, if_pos hpos, dif_pos hkm1, hadd]
          ring
        · simp only [g, dif_pos hlt, dif_neg hpos, if_neg hpos]
          ring
        · have hkm1 : k - 1 < w.length := by omega
          have hadd : k - 1 + 1 = k := Nat.sub_add_cancel hpos
          simp only [g, dif_neg hlt, dif_pos hpos, if_pos hpos, dif_pos hkm1, hadd]
          ring
        · simp only [g, dif_neg hlt, dif_neg hpos, if_neg hpos]
          ring
      rw [hder_eq]
      exact hmul
    have hsum := HasDerivAt.fun_sum hterm_der
    have htele : (∑ k ∈ Finset.range (w.length + 1), (g k - if 0 < k then g (k - 1) else 0)) = 0 := by
      rw [Finset.sum_sub_distrib]
      have hshift : ∑ k ∈ Finset.range (w.length + 1), (if 0 < k then g (k - 1) else 0) =
          ∑ k ∈ Finset.range w.length, g k := by
        rw [Finset.sum_range_succ']
        simp only [lt_self_iff_false, ↓reduceIte, add_zero]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp
      rw [hshift, Finset.sum_range_succ]
      have hg_end : g w.length = 0 := by simp [g]
      rw [hg_end]; ring
    rw [htele] at hsum
    exact hsum
  -- Step 2: `H` is constant on `(0, 1)`, so `H x = H (1/2)` for all `x ∈ (0, 1)`.
  have hconst : ∀ x ∈ Set.Ioo (0 : ℝ) 1, H x = H (1 / 2) := by
    intro x hx
    exact (convex_Ioo (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
      (fun y hy => (hder0 y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => by
        rw [fderivWithin_of_isOpen isOpen_Ioo hy, (hder0 y hy).hasFDerivAt.fderiv]
        simp)
      hx ⟨by norm_num, by norm_num⟩
  -- Step 3: Limit as `x → 1⁻` is `mzv (s :: rest)`!
  have hlim1 : Tendsto H (𝓝[<] 1) (𝓝 (mzv (s :: rest))) := by
    have h0 : Tendsto (fun x => wordPow (w.drop 0) x * wordPow (dualWord (w.take 0)) (1 - x))
        (𝓝[<] 1) (𝓝 (mzv (s :: rest))) := by
      have heq : (fun x => wordPow (w.drop 0) x * wordPow (dualWord (w.take 0)) (1 - x)) = mzvPow (s :: rest) := by
        ext x
        rw [List.drop_zero, List.take_zero, dualWord_nil, wordPow_nil, mul_one]
        simp only [wordPow, w, wordToComp_compToWord (show ValidComp (s :: rest) from ⟨by omega, hrest⟩)]
      rw [heq]
      exact tendsto_mzvPow_one (show ConvComp (s :: rest) from ⟨hs, hrest⟩)
    have htail : ∀ k ∈ Finset.range w.length,
        Tendsto (fun x => wordPow (w.drop (k + 1)) x * wordPow (dualWord (w.take (k + 1))) (1 - x))
          (𝓝[<] 1) (𝓝 0) := by
      intro k _
      have hvd := dualWord_valid_of_head_false (htake_head (k + 1) (Nat.succ_pos k))
      have hne_c : wordToComp (dualWord (w.take (k + 1))) ≠ [] := by
        have haux : ∀ (z : ℕ) (u : Word), ValidWord u → u ≠ [] → wordToCompAux z u ≠ [] := by
          intro z u hu hune
          induction u generalizing z with
          | nil => exact absurd rfl hune
          | cons b r ih =>
            cases b with
            | true => simp [wordToCompAux]
            | false =>
              cases r with
              | nil => exact False.elim hu
              | cons b' r' => exact ih (z + 1) (validWord_tail hu) (List.cons_ne_nil _ _)
        exact haux 0 _ hvd.1 hvd.2
      cases hc : wordToComp (dualWord (w.take (k + 1))) with
      | nil => exact absurd hc hne_c
      | cons s0 rest0 =>
        have hrest0 : ValidComp rest0 := (hc ▸ wordToComp_valid _).2
        rcases mzvPow_le_mul_self (s := s0) hrest0 with ⟨C, hC0, hC⟩
        set d := (wordToComp (w.drop (k + 1))).length
        have hhi : Tendsto (fun x : ℝ => C * ((1 - x) * (-Real.log (1 - x)) ^ d)) (𝓝[<] 1) (𝓝 0) := by
          simpa only [Function.comp_def, mul_zero] using
            ((tendsto_self_mul_neg_log_pow_zero d).comp tendsto_one_sub_nhdsLT).const_mul C
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
        · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with x hx
          exact mul_nonneg (mzvPow_nonneg _ (by linarith [hx.1])) (mzvPow_nonneg _ (by linarith [hx.2]))
        · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with x hx
          have h1 := mzvPow_le_neg_log_pow (wordToComp_valid (w.drop (k + 1))) (x := x) (by linarith [hx.1]) hx.2
          have h2 : wordPow (dualWord (w.take (k + 1))) (1 - x) ≤ C * (1 - x) := by
            unfold wordPow; rw [hc]
            exact hC (1 - x) (by linarith [hx.2]) (by linarith [hx.1])
          have h0_1x : 0 ≤ 1 - x := by linarith [hx.2]
          have h1_1x : 1 - x ≤ 1 := by linarith [hx.1]
          have hnn : 0 ≤ (-Real.log (1 - x)) ^ d :=
            pow_nonneg (by linarith [Real.log_nonpos h0_1x h1_1x]) d
          calc wordPow (w.drop (k + 1)) x * wordPow (dualWord (w.take (k + 1))) (1 - x)
              ≤ (-Real.log (1 - x)) ^ d * (C * (1 - x)) :=
                mul_le_mul h1 h2 (mzvPow_nonneg _ (by linarith [hx.2])) hnn
            _ = C * ((1 - x) * (-Real.log (1 - x)) ^ d) := by ring
    have hsum_tail : Tendsto (fun x => ∑ k ∈ Finset.range w.length,
        wordPow (w.drop (k + 1)) x * wordPow (dualWord (w.take (k + 1))) (1 - x)) (𝓝[<] 1) (𝓝 0) := by
      simpa using tendsto_finsetSum (Finset.range w.length) htail
    have hH_eq : H = fun x => wordPow (w.drop 0) x * wordPow (dualWord (w.take 0)) (1 - x) +
        ∑ k ∈ Finset.range w.length, wordPow (w.drop (k + 1)) x * wordPow (dualWord (w.take (k + 1))) (1 - x) := by
      ext x; simp only [H, Finset.sum_range_succ']; ring
    rw [hH_eq]
    simpa only [add_zero] using h0.add hsum_tail
  -- Step 4: Limit as `x → 0⁺` is `mzv (dualComp (s :: rest))`!
  have hlim0 : Tendsto H (𝓝[>] 0) (𝓝 (mzv (dualComp (s :: rest)))) := by
    have hlast : Tendsto (fun x => wordPow (w.drop w.length) x * wordPow (dualWord (w.take w.length)) (1 - x))
        (𝓝[>] 0) (𝓝 (mzv (dualComp (s :: rest)))) := by
      have heq : (fun x => wordPow (w.drop w.length) x * wordPow (dualWord (w.take w.length)) (1 - x)) =
          fun x => mzvPow (dualComp (s :: rest)) (1 - x) := by
        ext x
        rw [List.drop_length, List.take_length, wordPow_nil, one_mul]
        rfl
      rw [heq]
      exact (tendsto_mzvPow_one (dualComp_conv hs hrest)).comp tendsto_one_sub_nhdsGT
    have hinit : ∀ k ∈ Finset.range w.length,
        Tendsto (fun x => wordPow (w.drop k) x * wordPow (dualWord (w.take k)) (1 - x))
          (𝓝[>] 0) (𝓝 0) := by
      intro k hk
      have hlt : k < w.length := Finset.mem_range.mp hk
      have hne_drop : w.drop k ≠ [] := by
        intro h; have := congrArg List.length h; simp at this; omega
      have hne_c : wordToComp (w.drop k) ≠ [] := by
        have haux : ∀ (z : ℕ) (u : Word), ValidWord u → u ≠ [] → wordToCompAux z u ≠ [] := by
          intro z u hu hune
          induction u generalizing z with
          | nil => exact absurd rfl hune
          | cons b r ih =>
            cases b with
            | true => simp [wordToCompAux]
            | false =>
              cases r with
              | nil => exact False.elim hu
              | cons b' r' => exact ih (z + 1) (validWord_tail hu) (List.cons_ne_nil _ _)
        exact haux 0 _ (hdrop_valid k) hne_drop
      cases hc : wordToComp (w.drop k) with
      | nil => exact absurd hc hne_c
      | cons s0 rest0 =>
        have hrest0 : ValidComp rest0 := (hc ▸ wordToComp_valid _).2
        rcases mzvPow_le_mul_self (s := s0) hrest0 with ⟨C, hC0, hC⟩
        set d := (wordToComp (dualWord (w.take k))).length
        have hhi : Tendsto (fun x : ℝ => C * (x * (-Real.log x) ^ d)) (𝓝[>] 0) (𝓝 0) := by
          simpa only [mul_zero] using (tendsto_self_mul_neg_log_pow_zero d).const_mul C
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
        · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
          exact mul_nonneg (mzvPow_nonneg _ (le_of_lt hx.1)) (mzvPow_nonneg _ (by linarith [hx.2]))
        · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
          have h1 : wordPow (w.drop k) x ≤ C * x := by
            unfold wordPow; rw [hc]
            exact hC x (le_of_lt hx.1) (le_of_lt hx.2)
          have h2 : wordPow (dualWord (w.take k)) (1 - x) ≤ (-Real.log x) ^ d := by
            have := mzvPow_le_neg_log_pow (wordToComp_valid (dualWord (w.take k))) (x := 1 - x)
              (by linarith [hx.2]) (by linarith [hx.1])
            simpa only [wordPow, sub_sub_cancel] using this
          have hnn : 0 ≤ C * x := mul_nonneg hC0 (le_of_lt hx.1)
          calc wordPow (w.drop k) x * wordPow (dualWord (w.take k)) (1 - x)
              ≤ (C * x) * (-Real.log x) ^ d :=
                mul_le_mul h1 h2 (mzvPow_nonneg _ (by linarith [hx.2])) hnn
            _ = C * (x * (-Real.log x) ^ d) := by ring
    have hsum_init : Tendsto (fun x => ∑ k ∈ Finset.range w.length,
        wordPow (w.drop k) x * wordPow (dualWord (w.take k)) (1 - x)) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_finsetSum (Finset.range w.length) hinit
    have hH_eq : H = fun x => (∑ k ∈ Finset.range w.length,
        wordPow (w.drop k) x * wordPow (dualWord (w.take k)) (1 - x)) +
        wordPow (w.drop w.length) x * wordPow (dualWord (w.take w.length)) (1 - x) := by
      ext x; simp only [H, Finset.sum_range_succ]
    rw [hH_eq]
    simpa only [zero_add] using hsum_init.add hlast
  -- Step 5: Since `H = H(1/2)` on `(0, 1)`, both limits equal `H(1/2)`!
  have heq1 : H (1 / 2) = mzv (s :: rest) := by
    have hconst1 : Tendsto H (𝓝[<] 1) (𝓝 (H (1 / 2))) :=
      tendsto_const_nhds.congr' (by filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with x hx; exact (hconst x hx).symm)
    exact tendsto_nhds_unique hconst1 hlim1
  have heq0 : H (1 / 2) = mzv (dualComp (s :: rest)) := by
    have hconst0 : Tendsto H (𝓝[>] 0) (𝓝 (H (1 / 2))) :=
      tendsto_const_nhds.congr' (by filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with x hx; exact (hconst x hx).symm)
    exact tendsto_nhds_unique hconst0 hlim0
  exact heq1.symm.trans heq0



/-! ## Section 3: Kernel-Verified Sparse MZV Certificates (Weights 3-9) -/



/-! ### Bridges between `mzv` and `OMA.S_mo_508845` definitions (`ζ`, `π²`, `ζ53`) -/

lemma mzv_singleton_eq_zeta (n : ℕ) (hn : 2 ≤ n) :
    mzv [n] = OMA.S_mo_508845.ζ n := by
  have h1 : (1 : ℝ) < ((n : ℂ)).re := by
    simp only [Complex.natCast_re]
    exact_mod_cast (by omega : 1 < n)
  have hzeta := zeta_eq_tsum_one_div_nat_add_one_cpow h1
  have hterm : ∀ k : ℕ, (1 : ℂ) / ((k : ℂ) + 1) ^ (n : ℂ) =
      (((1 : ℝ) / ((k : ℝ) + 1) ^ n : ℝ) : ℂ) := by
    intro k
    rw [Complex.cpow_natCast]
    push_cast
    rfl
  unfold OMA.S_mo_508845.ζ mzv
  simp only [mzvTail, mul_one]
  rw [hzeta]
  have heq : (∑' k : ℕ, (1 : ℂ) / ((k : ℂ) + 1) ^ (n : ℂ)) =
      (((∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ n : ℝ) : ℂ)) := by
    rw [Complex.ofReal_tsum]
    congr 1; ext k; exact hterm k
  rw [heq, Complex.ofReal_re]

lemma pi_sq_eq_six_mul_mzv_two : Real.pi ^ 2 = 6 * mzv [2] := by
  rw [mzv_singleton_eq_zeta 2 (le_refl 2)]
  unfold OMA.S_mo_508845.ζ
  have h := riemannZeta_two
  simp only [Nat.cast_ofNat]
  rw [h]
  have hre : ((Real.pi : ℂ) ^ 2 / 6).re = Real.pi ^ 2 / 6 := by
    have : ((Real.pi : ℂ) ^ 2 / 6) = (((Real.pi ^ 2 / 6 : ℝ) : ℂ)) := by push_cast; rfl
    rw [this, Complex.ofReal_re]
  rw [hre]; ring

lemma mzv_53_eq_zeta53 : mzv [5, 3] = OMA.S_mo_508845.ζ53 := by
  unfold OMA.S_mo_508845.ζ53
  have hs_mzv := summable_mzv_term (s := 5) (rest := [3]) (by omega) ⟨by omega, trivial⟩
  have htail : ∀ n : ℕ, mzvTail [3] (n + 1) = ∑ m ∈ Finset.Ico 1 (n + 1), 1 / (m : ℝ) ^ 3 := by
    intro n
    rw [mzvTail_eq_sum_range]
    simp only [mzvTail, mul_one]
    rw [Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel_right]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast; ring
  have hs_z53 : Summable (fun n : ℕ => (1 / (n : ℝ) ^ 5) * ∑ m ∈ Finset.Ico 1 n, 1 / (m : ℝ) ^ 3) := by
    rw [← summable_nat_add_iff 1]
    refine hs_mzv.congr fun n => ?_
    rw [htail n]; push_cast; rfl
  rw [hs_z53.tsum_eq_zero_add]
  have hempty : Finset.Ico 1 0 = ∅ := Finset.Ico_eq_empty (by omega)
  rw [hempty, Finset.sum_empty, mul_zero, zero_add]
  unfold mzv
  refine tsum_congr fun n => ?_
  rw [htail n]; push_cast; rfl

/-! ### Balanced binary trees `BinTree` for `O(log N)` kernel recursion depth -/

inductive BinTree (α : Type)
  | empty : BinTree α
  | leaf : α → BinTree α
  | branch : BinTree α → BinTree α → BinTree α

def BinTree.map {α β : Type} (f : α → β) : BinTree α → BinTree β
  | .empty => .empty
  | .leaf a => .leaf (f a)
  | .branch l r => .branch (l.map f) (r.map f)

def BinTree.bind {α β : Type} (f : α → BinTree β) : BinTree α → BinTree β
  | .empty => .empty
  | .leaf a => f a
  | .branch l r => .branch (l.bind f) (r.bind f)

def BinTree.Forall {α : Type} (P : α → Prop) : BinTree α → Prop
  | .empty => True
  | .leaf a => P a
  | .branch l r => l.Forall P ∧ r.Forall P

noncomputable def BinTree.sumR {α : Type} (f : α → ℝ) : BinTree α → ℝ
  | .empty => 0
  | .leaf a => f a
  | .branch l r => l.sumR f + r.sumR f

lemma BinTree.sumR_map {α β : Type} (g : α → β) (f : β → ℝ) (t : BinTree α) :
    (t.map g).sumR f = t.sumR (fun a => f (g a)) := by
  induction t with
  | empty => rfl
  | leaf a => rfl
  | branch l r ihl ihr => simp only [BinTree.map, BinTree.sumR, ihl, ihr]

lemma BinTree.Forall_map {α β : Type} {P : β → Prop} {g : α → β} {t : BinTree α}
    (ht : t.Forall (fun a => P (g a))) : (t.map g).Forall P := by
  induction t with
  | empty => trivial
  | leaf a => exact ht
  | branch l r ihl ihr => exact ⟨ihl ht.1, ihr ht.2⟩

lemma BinTree.Forall_bind {α β : Type} {P : β → Prop} {f : α → BinTree β} {t : BinTree α}
    (ht : t.Forall (fun a => (f a).Forall P)) : (t.bind f).Forall P := by
  induction t with
  | empty => trivial
  | leaf a => exact ht
  | branch l r ihl ihr => exact ⟨ihl ht.1, ihr ht.2⟩

/-! ### Structurally recursive tree-valued `stuffleT` and `shuffleT` -/

def stuffleTAux (x : ℕ) (xs : Comp) (go : Comp → BinTree Comp) : Comp → BinTree Comp
  | [] => .leaf (x :: xs)
  | y :: ys =>
      .branch
        (.branch ((go (y :: ys)).map (x :: ·)) ((stuffleTAux x xs go ys).map (y :: ·)))
        ((go ys).map ((x + y) :: ·))

def stuffleT : Comp → Comp → BinTree Comp
  | [], b => .leaf b
  | x :: xs, b => stuffleTAux x xs (stuffleT xs) b

lemma sumR_stuffleT (f : Comp → ℝ) (a b : Comp) :
    (stuffleT a b).sumR f = ((stuffle a b).map f).sum := by
  match a, b with
  | [], b => simp [stuffleT, stuffle, BinTree.sumR]
  | x :: xs, [] => simp [stuffleT, stuffleTAux, stuffle, BinTree.sumR]
  | x :: xs, y :: ys =>
    have hL : stuffleT (x :: xs) (y :: ys) =
        .branch
          (.branch ((stuffleT xs (y :: ys)).map (x :: ·))
            ((stuffleT (x :: xs) ys).map (y :: ·)))
          ((stuffleT xs ys).map ((x + y) :: ·)) := rfl
    rw [hL, stuffle]
    simp only [BinTree.sumR, BinTree.sumR_map, List.map_append, List.sum_append, List.map_map, Function.comp_def]
    rw [sumR_stuffleT (fun c => f (x :: c)) xs (y :: ys),
        sumR_stuffleT (fun c => f (y :: c)) (x :: xs) ys,
        sumR_stuffleT (fun c => f ((x + y) :: c)) xs ys]

private lemma stuffleT_valid (p q : Comp) (hp : ValidComp p) (hq : ValidComp q) :
    (stuffleT p q).Forall ValidComp := by
  match p, q with
  | [], q => exact hq
  | p0 :: ps, [] => exact hp
  | p0 :: ps, q0 :: qs =>
    have hstep : stuffleT (p0 :: ps) (q0 :: qs) =
        .branch
          (.branch ((stuffleT ps (q0 :: qs)).map (p0 :: ·))
            ((stuffleT (p0 :: ps) qs).map (q0 :: ·)))
          ((stuffleT ps qs).map ((p0 + q0) :: ·)) := rfl
    rw [hstep]
    have hm : ∀ (s : ℕ) (hs : 1 ≤ s) (t : BinTree Comp), t.Forall ValidComp → (t.map (s :: ·)).Forall ValidComp := by
      intro s hs t ht
      induction t with
      | empty => trivial
      | leaf c => exact ⟨hs, ht⟩
      | branch l r ihl ihr => exact ⟨ihl ht.1, ihr ht.2⟩
    exact ⟨⟨hm p0 hp.1 _ (stuffleT_valid ps (q0 :: qs) hp.2 hq),
            hm q0 hq.1 _ (stuffleT_valid (p0 :: ps) qs hp hq.2)⟩,
           hm (p0 + q0) (by have := hp.1; have := hq.1; omega) _ (stuffleT_valid ps qs hp.2 hq.2)⟩

lemma stuffleT_conv {a b : Comp} (ha : ConvComp a) (hb : ConvComp b) :
    (stuffleT a b).Forall ConvComp := by
  match a, b with
  | [], b => exact hb
  | x :: xs, [] => exact ha
  | x :: xs, y :: ys =>
    have hL : stuffleT (x :: xs) (y :: ys) =
        .branch
          (.branch ((stuffleT xs (y :: ys)).map (x :: ·))
            ((stuffleT (x :: xs) ys).map (y :: ·)))
          ((stuffleT xs ys).map ((x + y) :: ·)) := rfl
    rw [hL]
    have hm2 : ∀ (s : ℕ) (hs : 2 ≤ s) (t : BinTree Comp), t.Forall ValidComp → (t.map (s :: ·)).Forall ConvComp := by
      intro s hs t ht
      induction t with
      | empty => trivial
      | leaf c => exact ⟨hs, ht⟩
      | branch l r ihl ihr => exact ⟨ihl ht.1, ihr ht.2⟩
    exact ⟨⟨hm2 x ha.1 _ (stuffleT_valid xs (y :: ys) ha.2 hb.valid),
            hm2 y hb.1 _ (stuffleT_valid (x :: xs) ys ha.valid hb.2)⟩,
           hm2 (x + y) (by have := ha.1; have := hb.1; omega) _ (stuffleT_valid xs ys ha.2 hb.2)⟩

def shuffleTAux (a : Bool) (u : Word) (go : Word → BinTree Word) : Word → BinTree Word
  | [] => .leaf (a :: u)
  | b :: v =>
      .branch ((go (b :: v)).map (a :: ·)) ((shuffleTAux a u go v).map (b :: ·))

def shuffleT : Word → Word → BinTree Word
  | [], v => .leaf v
  | a :: u, v => shuffleTAux a u (shuffleT u) v

lemma sumR_shuffleT (f : Word → ℝ) (u v : Word) :
    (shuffleT u v).sumR f = ((shuffle u v).map f).sum := by
  match u, v with
  | [], v => simp [shuffleT, shuffle, BinTree.sumR]
  | a :: u, [] => simp [shuffleT, shuffleTAux, shuffle, BinTree.sumR]
  | a :: u, b :: v =>
    have hL : shuffleT (a :: u) (b :: v) =
        .branch ((shuffleT u (b :: v)).map (a :: ·)) ((shuffleT (a :: u) v).map (b :: ·)) := rfl
    rw [hL, shuffle]
    simp only [BinTree.sumR, BinTree.sumR_map, List.map_append, List.sum_append, List.map_map, Function.comp_def]
    rw [sumR_shuffleT (fun w => f (a :: w)) u (b :: v),
        sumR_shuffleT (fun w => f (b :: w)) (a :: u) v]

def stuffleOneRestT : Comp → BinTree Comp
  | [] => .empty
  | x :: xs => .branch ((stuffleT xs [1]).map (x :: ·)) (.leaf ((x + 1) :: xs))

lemma sumR_stuffleOneRestT (f : Comp → ℝ) (a : Comp) :
    (stuffleOneRestT a).sumR f = ((stuffleOneRest a).map f).sum := by
  cases a with
  | nil => simp [stuffleOneRestT, stuffleOneRest, BinTree.sumR]
  | cons x xs =>
    simp only [stuffleOneRestT, stuffleOneRest, BinTree.sumR, BinTree.sumR_map,
      List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, List.map_map, Function.comp_def, sumR_stuffleT]

def shuffleOneRestT (a : Comp) : BinTree Comp :=
  match compToWord a with
  | [] => .empty
  | b :: rest => ((shuffleT rest [true]).map (b :: ·)).map wordToComp

lemma sumR_shuffleOneRestT (f : Comp → ℝ) (a : Comp) :
    (shuffleOneRestT a).sumR f = ((shuffleOneRest a).map f).sum := by
  unfold shuffleOneRestT shuffleOneRest
  cases compToWord a with
  | nil => simp [BinTree.sumR]
  | cons b rest =>
    simp only [BinTree.sumR_map, List.map_map, Function.comp_def, sumR_shuffleT]

/-! ### Tree-valued MZV linear combinations (`MZVBin`) -/

abbrev MZVBin := BinTree (Comp × ℤ)

noncomputable def evalBin (t : MZVBin) : ℝ :=
  t.sumR fun p => (p.2 : ℝ) * mzv p.1

def scaleBin (k : ℤ) (t : MZVBin) : MZVBin :=
  t.map fun p => (p.1, k * p.2)

def stuffleBin (A B : MZVBin) : MZVBin :=
  A.bind fun p => B.bind fun q => (stuffleT p.1 q.1).map fun c => (c, p.2 * q.2)

lemma evalBin_empty : evalBin .empty = 0 := rfl

lemma evalBin_leaf (c : Comp) (v : ℤ) : evalBin (.leaf (c, v)) = (v : ℝ) * mzv c := rfl

lemma evalBin_branch (A B : MZVBin) : evalBin (.branch A B) = evalBin A + evalBin B := rfl

lemma evalBin_scale (k : ℤ) (t : MZVBin) : evalBin (scaleBin k t) = (k : ℝ) * evalBin t := by
  induction t with
  | empty => simp [scaleBin, evalBin, BinTree.map, BinTree.sumR]
  | leaf p =>
    simp only [scaleBin, evalBin, BinTree.map, BinTree.sumR]
    push_cast; ring
  | branch l r ihl ihr =>
    simp only [scaleBin, evalBin, BinTree.map, BinTree.sumR] at ihl ihr ⊢
    rw [ihl, ihr]; ring

lemma evalBin_map_const (k : ℤ) (t : BinTree Comp) :
    evalBin (t.map fun c => (c, k)) = (k : ℝ) * t.sumR mzv := by
  induction t with
  | empty => simp [evalBin, BinTree.map, BinTree.sumR]
  | leaf c => simp [evalBin, BinTree.map, BinTree.sumR]
  | branch l r ihl ihr =>
    simp only [evalBin, BinTree.map, BinTree.sumR] at ihl ihr ⊢
    rw [ihl, ihr]; ring

lemma evalBin_stuffleBin {A B : MZVBin}
    (hA : A.Forall (fun p => ConvComp p.1)) (hB : B.Forall (fun q => ConvComp q.1)) :
    evalBin (stuffleBin A B) = evalBin A * evalBin B := by
  induction A with
  | empty => simp [stuffleBin, evalBin, BinTree.bind, BinTree.sumR]
  | leaf p =>
    rcases p with ⟨c1, v1⟩
    have hp : ConvComp c1 := hA
    clear hA
    change evalBin (B.bind fun q => (stuffleT c1 q.1).map fun c => (c, v1 * q.2)) =
      ((v1 : ℝ) * mzv c1) * evalBin B
    induction B with
    | empty => simp [evalBin, BinTree.bind, BinTree.sumR]
    | leaf q =>
      rcases q with ⟨c2, v2⟩
      have hq : ConvComp c2 := hB
      simp only [BinTree.bind, evalBin_map_const, sumR_stuffleT, evalBin_leaf]
      rw [← mzv_mul_eq_stuffle hp hq]
      push_cast; ring
    | branch l r ihl ihr =>
      simp only [BinTree.bind, evalBin_branch, ihl hB.1, ihr hB.2]
      ring
  | branch l r ihl ihr =>
    change evalBin (stuffleBin l B) + evalBin (stuffleBin r B) = (evalBin l + evalBin r) * evalBin B
    rw [ihl hA.1, ihr hA.2]; ring

lemma stuffleBin_conv {A B : MZVBin}
    (hA : A.Forall (fun p => ConvComp p.1)) (hB : B.Forall (fun q => ConvComp q.1)) :
    (stuffleBin A B).Forall (fun r => ConvComp r.1) := by
  refine BinTree.Forall_bind ?_
  induction A with
  | empty => trivial
  | leaf p =>
    refine BinTree.Forall_bind ?_
    induction B with
    | empty => trivial
    | leaf q => exact BinTree.Forall_map (stuffleT_conv hA hB)
    | branch l r ihl ihr => exact ⟨ihl hB.1, ihr hB.2⟩
  | branch l r ihl ihr => exact ⟨ihl hA.1, ihr hA.2⟩

/-! ### MZV Relations (`DUAL`, `FDS`, `RDS1`) and Binary-Trie Checker -/

inductive MZVRel
  | dual (c : Comp)
  | fds (a b : Comp)
  | rds1 (a : Comp)

def validCompB : Comp → Bool
  | [] => true
  | s :: rest => Nat.ble 1 s && validCompB rest

def convCompB : Comp → Bool
  | [] => true
  | s :: rest => Nat.ble 2 s && validCompB rest

def nonemptyConvB : Comp → Bool
  | [] => false
  | s :: rest => Nat.ble 2 s && validCompB rest

lemma validCompB_sound {c : Comp} (h : validCompB c = true) : ValidComp c := by
  induction c with
  | nil => trivial
  | cons s rest ih =>
    simp only [validCompB, Bool.and_eq_true, Nat.ble_eq] at h
    exact ⟨h.1, ih h.2⟩

lemma convCompB_sound {c : Comp} (h : convCompB c = true) : ConvComp c := by
  cases c with
  | nil => trivial
  | cons s rest =>
    simp only [convCompB, Bool.and_eq_true, Nat.ble_eq] at h
    exact ⟨h.1, validCompB_sound h.2⟩

def validRel : MZVRel → Bool
  | .dual c => nonemptyConvB c
  | .fds a b => convCompB a && convCompB b
  | .rds1 a => nonemptyConvB a

def relTerms : MZVRel → MZVBin
  | .dual c => .branch (.leaf (c, 1)) (.leaf (dualComp c, -1))
  | .fds a b =>
      .branch
        ((stuffleT a b).map fun c => (c, (1 : ℤ)))
        (((shuffleT (compToWord a) (compToWord b)).map wordToComp).map fun c => (c, (-1 : ℤ)))
  | .rds1 a =>
      .branch
        ((stuffleOneRestT a).map fun c => (c, (1 : ℤ)))
        ((shuffleOneRestT a).map fun c => (c, (-1 : ℤ)))

lemma evalBin_relTerms (r : MZVRel) (hr : validRel r = true) : evalBin (relTerms r) = 0 := by
  cases r with
  | dual c =>
    cases c with
    | nil => simp [validRel, nonemptyConvB] at hr
    | cons s rest =>
      simp only [validRel, nonemptyConvB, Bool.and_eq_true, Nat.ble_eq] at hr
      simp only [relTerms, evalBin_branch, evalBin_leaf, Int.cast_one, Int.cast_neg, one_mul, neg_mul]
      rw [dual_eq hr.1 (validCompB_sound hr.2)]
      ring
  | fds a b =>
    simp only [validRel, Bool.and_eq_true] at hr
    simp only [relTerms, evalBin_branch, evalBin_map_const, Int.cast_one, Int.cast_neg, one_mul, neg_mul,
      BinTree.sumR_map, sumR_stuffleT, sumR_shuffleT]
    have h := fds_eq (convCompB_sound hr.1) (convCompB_sound hr.2)
    linarith
  | rds1 a =>
    cases a with
    | nil => simp [validRel, nonemptyConvB] at hr
    | cons s rest =>
      simp only [validRel, nonemptyConvB, Bool.and_eq_true, Nat.ble_eq] at hr
      simp only [relTerms, evalBin_branch, evalBin_map_const, Int.cast_one, Int.cast_neg, one_mul, neg_mul,
        sumR_stuffleOneRestT, sumR_shuffleOneRestT]
      have h := rds1_eq hr.1 (validCompB_sound hr.2)
      linarith

def dropLastTrue? : Word → Option Word
  | [] => none
  | [true] => some []
  | [false] => none
  | b :: c :: rest => (dropLastTrue? (c :: rest)).map (b :: ·)

lemma dropLastTrue?_sound {w u : Word} (h : dropLastTrue? w = some u) : w = u ++ [true] := by
  induction w generalizing u with
  | nil => simp [dropLastTrue?] at h
  | cons b ws ih =>
    cases ws with
    | nil =>
      cases b with
      | true => simp [dropLastTrue?] at h; subst h; rfl
      | false => simp [dropLastTrue?] at h
    | cons c cs =>
      simp only [dropLastTrue?, Option.map_eq_some_iff] at h
      rcases h with ⟨u', hu', rfl⟩
      rw [ih hu']
      rfl

def innerBits? (c : Comp) : Option (List Bool) :=
  if nonemptyConvB c then
    match compToWord c with
    | false :: w => dropLastTrue? w
    | _ => none
  else none

lemma innerBits?_sound {c : Comp} {path : List Bool} (h : innerBits? c = some path) :
    wordToComp (false :: path ++ [true]) = c := by
  unfold innerBits? at h
  split at h
  · rename_i hconv
    have hvalid : ValidComp c := by
      cases c with
      | nil => simp [nonemptyConvB] at hconv
      | cons s rest =>
        simp only [nonemptyConvB, Bool.and_eq_true, Nat.ble_eq] at hconv
        exact ⟨by omega, validCompB_sound hconv.2⟩
    cases hw : compToWord c with
    | nil => rw [hw] at h; simp at h
    | cons b w =>
      rw [hw] at h
      cases b with
      | true => simp at h
      | false =>
        have hdrop := dropLastTrue?_sound h
        have hcomp : false :: path ++ [true] = compToWord c := by
          rw [hw, hdrop]; rfl
        rw [hcomp, wordToComp_compToWord hvalid]
  · simp at h

inductive BTree
  | zero : BTree
  | leaf : ℤ → BTree
  | node : BTree → BTree → BTree

def BTree.single : List Bool → ℤ → BTree
  | [], v => .leaf v
  | false :: ps, v => .node (BTree.single ps v) .zero
  | true :: ps, v => .node .zero (BTree.single ps v)

def BTree.merge? : BTree → BTree → Option BTree
  | .zero, t => some t
  | t, .zero => some t
  | .leaf u, .leaf v => some (.leaf (u + v))
  | .node l1 r1, .node l2 r2 =>
    match BTree.merge? l1 l2 with
    | none => none
    | some l =>
      match BTree.merge? r1 r2 with
      | none => none
      | some r => some (.node l r)
  | _, _ => none

def BTree.allZero : BTree → Bool
  | .zero => true
  | .leaf v => v == 0
  | .node l r => l.allZero && r.allZero

noncomputable def BTree.eval (p : Word) : BTree → ℝ
  | .zero => 0
  | .leaf v => (v : ℝ) * mzv (wordToComp (false :: p ++ [true]))
  | .node l r => BTree.eval (p ++ [false]) l + BTree.eval (p ++ [true]) r

lemma BTree.eval_allZero (p : Word) (t : BTree) (h : t.allZero = true) :
    BTree.eval p t = 0 := by
  induction t generalizing p with
  | zero => rfl
  | leaf v =>
    simp only [BTree.allZero, beq_iff_eq] at h
    subst h
    simp [BTree.eval]
  | node l r ihl ihr =>
    simp only [BTree.allZero, Bool.and_eq_true] at h
    simp only [BTree.eval, ihl _ h.1, ihr _ h.2, add_zero]

lemma BTree.eval_single (p path : List Bool) (v : ℤ) :
    BTree.eval p (BTree.single path v) = (v : ℝ) * mzv (wordToComp (false :: (p ++ path) ++ [true])) := by
  induction path generalizing p with
  | nil => simp [BTree.single, BTree.eval]
  | cons b ps ih =>
    cases b with
    | false =>
      simp only [BTree.single, BTree.eval, add_zero, ih (p ++ [false]),
        List.append_assoc, List.cons_append, List.nil_append]
    | true =>
      simp only [BTree.single, BTree.eval, zero_add, ih (p ++ [true]),
        List.append_assoc, List.cons_append, List.nil_append]

lemma BTree.eval_merge? (p : Word) (t1 t2 t : BTree) (h : BTree.merge? t1 t2 = some t) :
    BTree.eval p t = BTree.eval p t1 + BTree.eval p t2 := by
  induction t1 generalizing p t2 t with
  | zero =>
    simp only [BTree.merge?, Option.some.injEq] at h; subst h; simp [BTree.eval]
  | leaf u =>
    cases t2 with
    | zero => simp only [BTree.merge?, Option.some.injEq] at h; subst h; simp [BTree.eval]
    | leaf v =>
      simp only [BTree.merge?, Option.some.injEq] at h; subst h
      simp only [BTree.eval]; push_cast; ring
    | node _ _ => simp [BTree.merge?] at h
  | node l1 r1 ihl ihr =>
    cases t2 with
    | zero => simp only [BTree.merge?, Option.some.injEq] at h; subst h; simp [BTree.eval]
    | leaf _ => simp [BTree.merge?] at h
    | node l2 r2 =>
      simp only [BTree.merge?] at h
      cases hl : BTree.merge? l1 l2 with
      | none => simp only [hl] at h; simp at h
      | some l =>
        simp only [hl] at h
        cases hr : BTree.merge? r1 r2 with
        | none => simp only [hr] at h; simp at h
        | some r =>
          simp only [hr, Option.some.injEq] at h; subst h
          simp only [BTree.eval, ihl _ l2 l hl, ihr _ r2 r hr]
          ring

def BTree.ofScaledBin (k : ℤ) : MZVBin → Option BTree
  | .empty => some .zero
  | .leaf (c, v) =>
    match innerBits? c with
    | none => none
    | some path => some (BTree.single path (k * v))
  | .branch l r =>
    match BTree.ofScaledBin k l with
    | none => none
    | some tl =>
      match BTree.ofScaledBin k r with
      | none => none
      | some tr => BTree.merge? tl tr

lemma BTree.eval_ofScaledBin (k : ℤ) (E : MZVBin) (t : BTree)
    (h : BTree.ofScaledBin k E = some t) :
    BTree.eval [] t = (k : ℝ) * evalBin E := by
  induction E generalizing t with
  | empty =>
    simp only [BTree.ofScaledBin, Option.some.injEq] at h
    subst h; simp [BTree.eval, evalBin_empty]
  | leaf p =>
    rcases p with ⟨c, v⟩
    simp only [BTree.ofScaledBin] at h
    cases hb : innerBits? c with
    | none => simp only [hb] at h; simp at h
    | some path =>
      simp only [hb, Option.some.injEq] at h; subst h
      rw [BTree.eval_single, List.nil_append, innerBits?_sound hb, evalBin_leaf]
      push_cast; ring
  | branch l r ihl ihr =>
    simp only [BTree.ofScaledBin] at h
    cases h1 : BTree.ofScaledBin k l with
    | none => simp only [h1] at h; simp at h
    | some tl =>
      simp only [h1] at h
      cases h2 : BTree.ofScaledBin k r with
      | none => simp only [h2] at h; simp at h
      | some tr =>
        simp only [h2] at h
        rw [BTree.eval_merge? [] tl tr t h, ihl tl h1, ihr tr h2, evalBin_branch]
        ring

def BTree.ofCert : BinTree (MZVRel × ℤ) → Option BTree
  | .empty => some .zero
  | .leaf (r, k) =>
    if validRel r then BTree.ofScaledBin (-k) (relTerms r) else none
  | .branch l r =>
    match BTree.ofCert l with
    | none => none
    | some tl =>
      match BTree.ofCert r with
      | none => none
      | some tr => BTree.merge? tl tr

lemma BTree.eval_ofCert (cert : BinTree (MZVRel × ℤ)) (t : BTree)
    (h : BTree.ofCert cert = some t) :
    BTree.eval [] t = 0 := by
  induction cert generalizing t with
  | empty =>
    simp only [BTree.ofCert, Option.some.injEq] at h; subst h; rfl
  | leaf rk =>
    rcases rk with ⟨r, k⟩
    simp only [BTree.ofCert] at h
    split at h
    · rename_i hr
      rw [BTree.eval_ofScaledBin (-k) (relTerms r) t h, evalBin_relTerms r hr, mul_zero]
    · simp at h
  | branch l r ihl ihr =>
    simp only [BTree.ofCert] at h
    cases h1 : BTree.ofCert l with
    | none => simp only [h1] at h; simp at h
    | some tl =>
      simp only [h1] at h
      cases h2 : BTree.ofCert r with
      | none => simp only [h2] at h; simp at h
      | some tr =>
        simp only [h2] at h
        rw [BTree.eval_merge? [] tl tr t h, ihl tl h1, ihr tr h2, add_zero]

def checkCert (cert : BinTree (MZVRel × ℤ)) (target : MZVBin) : Bool :=
  match BTree.ofScaledBin 1 target with
  | none => false
  | some t1 =>
    match BTree.ofCert cert with
    | none => false
    | some t2 =>
      match BTree.merge? t1 t2 with
      | none => false
      | some t3 => t3.allZero

theorem evalBin_eq_zero_of_checkCert (cert : BinTree (MZVRel × ℤ)) (target : MZVBin)
    (h : checkCert cert target = true) : evalBin target = 0 := by
  unfold checkCert at h
  cases h1 : BTree.ofScaledBin 1 target with
  | none => simp only [h1] at h; simp at h
  | some t1 =>
    simp only [h1] at h
    cases h2 : BTree.ofCert cert with
    | none => simp only [h2] at h; simp at h
    | some t2 =>
      simp only [h2] at h
      cases h3 : BTree.merge? t1 t2 with
      | none => simp only [h3] at h; simp at h
      | some t3 =>
        simp only [h3] at h
        have he1 := BTree.eval_ofScaledBin 1 target t1 h1
        have he2 := BTree.eval_ofCert cert t2 h2
        have he3 := BTree.eval_merge? [] t1 t2 t3 h3
        have he4 := BTree.eval_allZero [] t3 h
        simp only [Int.cast_one, one_mul] at he1
        linarith

/-! ### Exact MZV Taylor expansions `P_comp`, `M_comp`, `C_val`, `CM_val` -/

/-- Taylor coefficients `[u^m] ((1 + 2u) / (1 + 3u)) ^ 2` for `m ≤ 7`. -/
def qCoeff : ℕ → ℤ
  | 0 => 1
  | 1 => -2
  | 2 => 7
  | 3 => -24
  | 4 => 81
  | 5 => -270
  | 6 => 891
  | 7 => -2916
  | _ => 0

/-- Taylor coefficients `[u^r] (1 + 3u) ^ (-2)` for `r ≤ 7`. -/
def pCoeff : ℕ → ℤ
  | 0 => 1
  | 1 => -6
  | 2 => 27
  | 3 => -108
  | 4 => 405
  | 5 => -1458
  | 6 => 5103
  | 7 => -17496
  | _ => 0

def consAllBin (m : ℕ) (t : MZVBin) : MZVBin :=
  t.map fun p => (m :: p.1, p.2)

def P_comp0 : MZVBin := .leaf ([], 1)
def P_comp1 : MZVBin := scaleBin (qCoeff 1) (consAllBin 1 P_comp0)
def P_comp2 : MZVBin :=
  .branch (scaleBin (qCoeff 1) (consAllBin 1 P_comp1))
          (scaleBin (qCoeff 2) (consAllBin 2 P_comp0))
def P_comp3 : MZVBin :=
  .branch (.branch (scaleBin (qCoeff 1) (consAllBin 1 P_comp2))
                   (scaleBin (qCoeff 2) (consAllBin 2 P_comp1)))
          (scaleBin (qCoeff 3) (consAllBin 3 P_comp0))
def P_comp4 : MZVBin :=
  .branch (.branch (scaleBin (qCoeff 1) (consAllBin 1 P_comp3))
                   (scaleBin (qCoeff 2) (consAllBin 2 P_comp2)))
          (.branch (scaleBin (qCoeff 3) (consAllBin 3 P_comp1))
                   (scaleBin (qCoeff 4) (consAllBin 4 P_comp0)))
def P_comp5 : MZVBin :=
  .branch (.branch (scaleBin (qCoeff 1) (consAllBin 1 P_comp4))
                   (.branch (scaleBin (qCoeff 2) (consAllBin 2 P_comp3))
                            (scaleBin (qCoeff 3) (consAllBin 3 P_comp2))))
          (.branch (scaleBin (qCoeff 4) (consAllBin 4 P_comp1))
                   (scaleBin (qCoeff 5) (consAllBin 5 P_comp0)))
def P_comp6 : MZVBin :=
  .branch (.branch (scaleBin (qCoeff 1) (consAllBin 1 P_comp5))
                   (.branch (scaleBin (qCoeff 2) (consAllBin 2 P_comp4))
                            (scaleBin (qCoeff 3) (consAllBin 3 P_comp3))))
          (.branch (scaleBin (qCoeff 4) (consAllBin 4 P_comp2))
                   (.branch (scaleBin (qCoeff 5) (consAllBin 5 P_comp1))
                            (scaleBin (qCoeff 6) (consAllBin 6 P_comp0))))
def P_comp7 : MZVBin :=
  .branch (.branch (.branch (scaleBin (qCoeff 1) (consAllBin 1 P_comp6))
                            (scaleBin (qCoeff 2) (consAllBin 2 P_comp5)))
                   (.branch (scaleBin (qCoeff 3) (consAllBin 3 P_comp4))
                            (scaleBin (qCoeff 4) (consAllBin 4 P_comp3))))
          (.branch (scaleBin (qCoeff 5) (consAllBin 5 P_comp2))
                   (.branch (scaleBin (qCoeff 6) (consAllBin 6 P_comp1))
                            (scaleBin (qCoeff 7) (consAllBin 7 P_comp0))))

def P_comp : ℕ → MZVBin
  | 0 => P_comp0
  | 1 => P_comp1
  | 2 => P_comp2
  | 3 => P_comp3
  | 4 => P_comp4
  | 5 => P_comp5
  | 6 => P_comp6
  | 7 => P_comp7
  | _ => .empty

def M_term (d r : ℕ) : MZVBin :=
  scaleBin (pCoeff r) (consAllBin (r + 2) (P_comp (d - r)))

def M_comp : ℕ → MZVBin
  | 0 => M_term 0 0
  | 1 => .branch (M_term 1 0) (M_term 1 1)
  | 2 => .branch (.branch (M_term 2 0) (M_term 2 1)) (M_term 2 2)
  | 3 => .branch (.branch (M_term 3 0) (M_term 3 1)) (.branch (M_term 3 2) (M_term 3 3))
  | 4 => .branch (.branch (M_term 4 0) (.branch (M_term 4 1) (M_term 4 2))) (.branch (M_term 4 3) (M_term 4 4))
  | 5 => .branch (.branch (M_term 5 0) (.branch (M_term 5 1) (M_term 5 2)))
                 (.branch (M_term 5 3) (.branch (M_term 5 4) (M_term 5 5)))
  | 6 => .branch (.branch (.branch (M_term 6 0) (M_term 6 1)) (.branch (M_term 6 2) (M_term 6 3)))
                 (.branch (M_term 6 4) (.branch (M_term 6 5) (M_term 6 6)))
  | 7 => .branch (.branch (.branch (M_term 7 0) (M_term 7 1)) (.branch (M_term 7 2) (M_term 7 3)))
                 (.branch (.branch (M_term 7 4) (M_term 7 5)) (.branch (M_term 7 6) (M_term 7 7)))
  | _ => .empty

private lemma forall_scale_cons {m : ℕ} (hm : 1 ≤ m) (k : ℤ) {t : MZVBin}
    (ht : t.Forall (fun p => ValidComp p.1)) :
    (scaleBin k (consAllBin m t)).Forall (fun p => ValidComp p.1) := by
  induction t with
  | empty => trivial
  | leaf p => exact ⟨hm, ht⟩
  | branch l r ihl ihr => exact ⟨ihl ht.1, ihr ht.2⟩

private lemma forall_scale_cons_conv {m : ℕ} (hm : 2 ≤ m) (k : ℤ) {t : MZVBin}
    (ht : t.Forall (fun p => ValidComp p.1)) :
    (scaleBin k (consAllBin m t)).Forall (fun p => ConvComp p.1) := by
  induction t with
  | empty => trivial
  | leaf p => exact ⟨hm, ht⟩
  | branch l r ihl ihr => exact ⟨ihl ht.1, ihr ht.2⟩

lemma P_comp_valid (d : ℕ) : (P_comp d).Forall (fun p => ValidComp p.1) := by
  have h0 : P_comp0.Forall (fun p => ValidComp p.1) := trivial
  have h1 : P_comp1.Forall (fun p => ValidComp p.1) := forall_scale_cons (by omega) _ h0
  have h2 : P_comp2.Forall (fun p => ValidComp p.1) :=
    ⟨forall_scale_cons (by omega) _ h1, forall_scale_cons (by omega) _ h0⟩
  have h3 : P_comp3.Forall (fun p => ValidComp p.1) :=
    ⟨⟨forall_scale_cons (by omega) _ h2, forall_scale_cons (by omega) _ h1⟩,
     forall_scale_cons (by omega) _ h0⟩
  have h4 : P_comp4.Forall (fun p => ValidComp p.1) :=
    ⟨⟨forall_scale_cons (by omega) _ h3, forall_scale_cons (by omega) _ h2⟩,
     ⟨forall_scale_cons (by omega) _ h1, forall_scale_cons (by omega) _ h0⟩⟩
  have h5 : P_comp5.Forall (fun p => ValidComp p.1) :=
    ⟨⟨forall_scale_cons (by omega) _ h4, ⟨forall_scale_cons (by omega) _ h3, forall_scale_cons (by omega) _ h2⟩⟩,
     ⟨forall_scale_cons (by omega) _ h1, forall_scale_cons (by omega) _ h0⟩⟩
  have h6 : P_comp6.Forall (fun p => ValidComp p.1) :=
    ⟨⟨forall_scale_cons (by omega) _ h5, ⟨forall_scale_cons (by omega) _ h4, forall_scale_cons (by omega) _ h3⟩⟩,
     ⟨forall_scale_cons (by omega) _ h2, ⟨forall_scale_cons (by omega) _ h1, forall_scale_cons (by omega) _ h0⟩⟩⟩
  have h7 : P_comp7.Forall (fun p => ValidComp p.1) :=
    ⟨⟨⟨forall_scale_cons (by omega) _ h6, forall_scale_cons (by omega) _ h5⟩,
      ⟨forall_scale_cons (by omega) _ h4, forall_scale_cons (by omega) _ h3⟩⟩,
     ⟨forall_scale_cons (by omega) _ h2, ⟨forall_scale_cons (by omega) _ h1, forall_scale_cons (by omega) _ h0⟩⟩⟩
  match d with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | 4 => exact h4
  | 5 => exact h5
  | 6 => exact h6
  | 7 => exact h7
  | _ + 8 => trivial

lemma M_term_conv (d r : ℕ) : (M_term d r).Forall (fun p => ConvComp p.1) :=
  forall_scale_cons_conv (by omega) _ (P_comp_valid (d - r))

lemma M_comp_conv (d : ℕ) : (M_comp d).Forall (fun p => ConvComp p.1) := by
  match d with
  | 0 => exact M_term_conv 0 0
  | 1 => exact ⟨M_term_conv 1 0, M_term_conv 1 1⟩
  | 2 => exact ⟨⟨M_term_conv 2 0, M_term_conv 2 1⟩, M_term_conv 2 2⟩
  | 3 => exact ⟨⟨M_term_conv 3 0, M_term_conv 3 1⟩, ⟨M_term_conv 3 2, M_term_conv 3 3⟩⟩
  | 4 => exact ⟨⟨M_term_conv 4 0, ⟨M_term_conv 4 1, M_term_conv 4 2⟩⟩, ⟨M_term_conv 4 3, M_term_conv 4 4⟩⟩
  | 5 => exact ⟨⟨M_term_conv 5 0, ⟨M_term_conv 5 1, M_term_conv 5 2⟩⟩, ⟨M_term_conv 5 3, ⟨M_term_conv 5 4, M_term_conv 5 5⟩⟩⟩
  | 6 => exact ⟨⟨⟨M_term_conv 6 0, M_term_conv 6 1⟩, ⟨M_term_conv 6 2, M_term_conv 6 3⟩⟩, ⟨M_term_conv 6 4, ⟨M_term_conv 6 5, M_term_conv 6 6⟩⟩⟩
  | 7 => exact ⟨⟨⟨M_term_conv 7 0, M_term_conv 7 1⟩, ⟨M_term_conv 7 2, M_term_conv 7 3⟩⟩, ⟨⟨M_term_conv 7 4, M_term_conv 7 5⟩, ⟨M_term_conv 7 6, M_term_conv 7 7⟩⟩⟩
  | _ + 8 => trivial

/-- Taylor coefficients `[x^r] log (prefactorC x / 2)` for `r ≥ 2`. -/
noncomputable def logCoeff (r : ℕ) : ℝ :=
  ((-1 : ℝ) ^ r * (4 + (2 : ℝ) ^ r - 2 * (3 : ℝ) ^ r) / (r : ℝ)) * mzv [r]

/-- Exact Taylor coefficients `[x^d] prefactorC x` for `d ≤ 7`. -/
noncomputable def C_val : ℕ → ℝ
  | 0 => 2
  | 1 => 0
  | 2 => 2 * logCoeff 2
  | 3 => 2 * logCoeff 3
  | 4 => 2 * logCoeff 4 + (logCoeff 2) ^ 2
  | 5 => 2 * logCoeff 5 + 2 * logCoeff 2 * logCoeff 3
  | 6 => 2 * logCoeff 6 + 2 * logCoeff 2 * logCoeff 4 + (logCoeff 3) ^ 2 + (logCoeff 2) ^ 3 / 3
  | 7 => 2 * logCoeff 7 + 2 * logCoeff 2 * logCoeff 5 + 2 * logCoeff 3 * logCoeff 4 +
         (logCoeff 2) ^ 2 * logCoeff 3
  | _ => 0

/-- Computable MZV tree representing `3 * C_val d`. -/
def C3_lin : ℕ → MZVBin
  | 0 => .leaf ([], 6)
  | 1 => .empty
  | 2 => .leaf ([2], -30)
  | 3 => .leaf ([3], 84)
  | 4 => .branch (.leaf ([4], -213)) (scaleBin 75 (stuffleBin (.leaf ([2], 1)) (.leaf ([2], 1))))
  | 5 => .branch (.leaf ([5], 540)) (scaleBin (-420) (stuffleBin (.leaf ([2], 1)) (.leaf ([3], 1))))
  | 6 => .branch
           (.branch (.leaf ([6], -1390)) (scaleBin 1065 (stuffleBin (.leaf ([2], 1)) (.leaf ([4], 1)))))
           (.branch (scaleBin 588 (stuffleBin (.leaf ([3], 1)) (.leaf ([3], 1))))
                    (scaleBin (-125) (stuffleBin (stuffleBin (.leaf ([2], 1)) (.leaf ([2], 1))) (.leaf ([2], 1)))))
  | 7 => .branch
           (.branch (.leaf ([7], 3636)) (scaleBin (-2700) (stuffleBin (.leaf ([2], 1)) (.leaf ([5], 1)))))
           (.branch (scaleBin (-2982) (stuffleBin (.leaf ([3], 1)) (.leaf ([4], 1))))
                    (scaleBin 1050 (stuffleBin (stuffleBin (.leaf ([2], 1)) (.leaf ([2], 1))) (.leaf ([3], 1)))))
  | _ => .empty

private lemma leaf_conv (n : ℕ) (hn : 2 ≤ n) :
    (BinTree.leaf ([n], (1 : ℤ))).Forall (fun p => ConvComp p.1) := ⟨hn, trivial⟩

private lemma scaleBin_conv (k : ℤ) {t : MZVBin} (ht : t.Forall (fun p => ConvComp p.1)) :
    (scaleBin k t).Forall (fun p => ConvComp p.1) := BinTree.Forall_map ht

lemma C3_lin_conv (d : ℕ) : (C3_lin d).Forall (fun p => ConvComp p.1) := by
  have h2 := leaf_conv 2 (by omega)
  have h3 := leaf_conv 3 (by omega)
  have h4 := leaf_conv 4 (by omega)
  have h5 := leaf_conv 5 (by omega)
  match d with
  | 0 => trivial
  | 1 => trivial
  | 2 => exact ⟨by omega, trivial⟩
  | 3 => exact ⟨by omega, trivial⟩
  | 4 => exact ⟨⟨by omega, trivial⟩, scaleBin_conv _ (stuffleBin_conv h2 h2)⟩
  | 5 => exact ⟨⟨by omega, trivial⟩, scaleBin_conv _ (stuffleBin_conv h2 h3)⟩
  | 6 =>
    exact ⟨⟨⟨by omega, trivial⟩, scaleBin_conv _ (stuffleBin_conv h2 h4)⟩,
           ⟨scaleBin_conv _ (stuffleBin_conv h3 h3), scaleBin_conv _ (stuffleBin_conv (stuffleBin_conv h2 h2) h2)⟩⟩
  | 7 =>
    exact ⟨⟨⟨by omega, trivial⟩, scaleBin_conv _ (stuffleBin_conv h2 h5)⟩,
           ⟨scaleBin_conv _ (stuffleBin_conv h3 h4), scaleBin_conv _ (stuffleBin_conv (stuffleBin_conv h2 h2) h3)⟩⟩
  | _ + 8 => trivial

lemma evalBin_C3_lin (d : ℕ) (hd : d ≤ 7) : evalBin (C3_lin d) = 3 * C_val d := by
  have h2 := leaf_conv 2 (by omega)
  have h3 := leaf_conv 3 (by omega)
  have h4 := leaf_conv 4 (by omega)
  have h5 := leaf_conv 5 (by omega)
  interval_cases d
  · simp [C3_lin, C_val, evalBin_leaf, mzv]; norm_num
  · simp [C3_lin, C_val, evalBin_empty]
  · simp [C3_lin, C_val, logCoeff, evalBin_leaf]; ring
  · simp [C3_lin, C_val, logCoeff, evalBin_leaf]; ring
  · simp only [C3_lin, C_val, logCoeff, evalBin_branch, evalBin_scale, evalBin_stuffleBin h2 h2, evalBin_leaf]
    norm_num; ring
  · simp only [C3_lin, C_val, logCoeff, evalBin_branch, evalBin_scale, evalBin_stuffleBin h2 h3, evalBin_leaf]
    norm_num; ring
  · have h22 := stuffleBin_conv h2 h2
    simp only [C3_lin, C_val, logCoeff, evalBin_branch, evalBin_scale,
      evalBin_stuffleBin h2 h4, evalBin_stuffleBin h3 h3, evalBin_stuffleBin h22 h2, evalBin_stuffleBin h2 h2,
      evalBin_leaf]
    norm_num; ring
  · have h22 := stuffleBin_conv h2 h2
    simp only [C3_lin, C_val, logCoeff, evalBin_branch, evalBin_scale,
      evalBin_stuffleBin h2 h5, evalBin_stuffleBin h3 h4, evalBin_stuffleBin h22 h3, evalBin_stuffleBin h2 h2,
      evalBin_leaf]
    norm_num; ring

/-- The `j`-th derivative value `j! * [x^j] (prefactorC x * M x)` expressed via `C_val` and `M_comp`. -/
noncomputable def CM_val (j : ℕ) : ℝ :=
  (j.factorial : ℝ) * ∑ i ∈ Finset.range (j + 1), C_val i * evalBin (M_comp (j - i))

def CM3_term (j i : ℕ) : MZVBin := stuffleBin (C3_lin i) (M_comp (j - i))

/-- Balanced MZV tree for `3 * [x^j] (prefactorC x * M x)`. -/
def CM3_lin : ℕ → MZVBin
  | 0 => CM3_term 0 0
  | 1 => .branch (CM3_term 1 0) (CM3_term 1 1)
  | 2 => .branch (.branch (CM3_term 2 0) (CM3_term 2 1)) (CM3_term 2 2)
  | 3 => .branch (.branch (CM3_term 3 0) (CM3_term 3 1)) (.branch (CM3_term 3 2) (CM3_term 3 3))
  | 4 => .branch (.branch (CM3_term 4 0) (.branch (CM3_term 4 1) (CM3_term 4 2))) (.branch (CM3_term 4 3) (CM3_term 4 4))
  | 5 => .branch (.branch (CM3_term 5 0) (.branch (CM3_term 5 1) (CM3_term 5 2)))
                 (.branch (CM3_term 5 3) (.branch (CM3_term 5 4) (CM3_term 5 5)))
  | 6 => .branch (.branch (.branch (CM3_term 6 0) (CM3_term 6 1)) (.branch (CM3_term 6 2) (CM3_term 6 3)))
                 (.branch (CM3_term 6 4) (.branch (CM3_term 6 5) (CM3_term 6 6)))
  | 7 => .branch (.branch (.branch (CM3_term 7 0) (CM3_term 7 1)) (.branch (CM3_term 7 2) (CM3_term 7 3)))
                 (.branch (.branch (CM3_term 7 4) (CM3_term 7 5)) (.branch (CM3_term 7 6) (CM3_term 7 7)))
  | _ => .empty

lemma evalBin_CM3_term (j i : ℕ) (hi : i ≤ 7) :
    evalBin (CM3_term j i) = 3 * (C_val i * evalBin (M_comp (j - i))) := by
  unfold CM3_term
  rw [evalBin_stuffleBin (C3_lin_conv i) (M_comp_conv (j - i)), evalBin_C3_lin i hi]
  ring

lemma evalBin_CM3_lin (j : ℕ) (hj : j ≤ 7) :
    evalBin (CM3_lin j) = 3 * ∑ i ∈ Finset.range (j + 1), C_val i * evalBin (M_comp (j - i)) := by
  interval_cases j <;>
    simp only [CM3_lin, evalBin_branch, Finset.sum_range_succ, Finset.sum_range_zero,
      evalBin_CM3_term _ 0 (by omega), evalBin_CM3_term _ 1 (by omega),
      evalBin_CM3_term _ 2 (by omega), evalBin_CM3_term _ 3 (by omega),
      evalBin_CM3_term _ 4 (by omega), evalBin_CM3_term _ 5 (by omega),
      evalBin_CM3_term _ 6 (by omega), evalBin_CM3_term _ 7 (by omega)] <;>
    ring

/-! ### Explicit RHS trees and verified sparse certificates for `j = 1..7` -/

private def target1 : MZVBin :=
  .branch (scaleBin 1 (CM3_lin 1)) (.leaf ([3], 48))

private def target2 : MZVBin :=
  .branch (scaleBin 2 (CM3_lin 2)) (.leaf ([4], -321))

private def target3 : MZVBin :=
  .branch (scaleBin 6 (CM3_lin 3))
    (.branch (scaleBin (-1440) (stuffleBin (.leaf ([2], 1)) (.leaf ([3], 1)))) (.leaf ([5], 4860)))

private def target4 : MZVBin :=
  .branch (scaleBin 24 (CM3_lin 4))
    (.branch (.leaf ([6], -26145)) (scaleBin 8064 (stuffleBin (.leaf ([3], 1)) (.leaf ([3], 1)))))

private def target5 : MZVBin :=
  .branch (scaleBin 120 (CM3_lin 5))
    (.branch
      (.branch (scaleBin (-486000) (stuffleBin (.leaf ([2], 1)) (.leaf ([5], 1))))
               (scaleBin (-24480) (stuffleBin (.leaf ([3], 1)) (.leaf ([4], 1)))))
      (.leaf ([7], 968490)))

private def target6 : MZVBin :=
  .branch (scaleBin (188 * 720) (CM3_lin 6))
    (.branch
      (.branch (.leaf ([8], -4230 * 90665))
               (scaleBin (4230 * 138240) (stuffleBin (.leaf ([3], 1)) (.leaf ([5], 1)))))
      (.branch (.leaf ([5, 3], -4230 * 44928))
               (scaleBin (-4230 * 53760) (stuffleBin (.leaf ([2], 1)) (stuffleBin (.leaf ([3], 1)) (.leaf ([3], 1)))))))

private def target7 : MZVBin :=
  .branch (scaleBin (65 * 5040) (CM3_lin 7))
    (.branch
      (.branch
        (.branch (scaleBin (-1260 * 65 * 161415) (stuffleBin (.leaf ([2], 1)) (.leaf ([7], 1))))
                 (scaleBin (-1260 * 65 * 2340) (stuffleBin (.leaf ([3], 1)) (.leaf ([6], 1)))))
        (scaleBin (-1260 * 65 * 13770) (stuffleBin (.leaf ([4], 1)) (.leaf ([5], 1)))))
      (.branch
        (scaleBin (1260 * 65 * 6272) (stuffleBin (.leaf ([3], 1)) (stuffleBin (.leaf ([3], 1)) (.leaf ([3], 1)))))
        (.leaf ([9], 1260 * 65 * 284755))))

private def cert1 : BinTree (MZVRel × ℤ) :=
  .leaf (.dual [2, 1], -12)

private def cert2 : BinTree (MZVRel × ℤ) :=
  .branch
  (.leaf (.dual [2, 1, 1], 12))
  (.branch (.leaf (.fds [2] [2], -45)) (.leaf (.rds1 [2, 1], -36)))

private def cert3 : BinTree (MZVRel × ℤ) :=
  .branch
  (.branch
    (.leaf (.dual [2, 1, 1, 1], -792))
    (.branch (.leaf (.dual [2, 1, 2], 360)) (.leaf (.dual [2, 2, 1], 720))))
  (.branch
    (.leaf (.dual [3, 1, 1], -360))
    (.branch (.leaf (.fds [2] [3], 324)) (.leaf (.rds1 [2, 1, 1], -504))))

private def cert4 : BinTree (MZVRel × ℤ) :=
  .branch
  (.branch
    (.branch
      (.leaf (.dual [2, 1, 1, 1, 1], -11412))
      (.branch (.leaf (.dual [2, 1, 1, 2], 14868)) (.leaf (.dual [2, 1, 2, 1], 17604))))
    (.branch
      (.leaf (.dual [2, 2, 1, 1], -6732))
      (.branch (.leaf (.dual [2, 3, 1], -18144)) (.leaf (.dual [3, 1, 1, 1], -828)))))
  (.branch
    (.branch
      (.leaf (.fds [3] [3], 6693))
      (.branch (.leaf (.fds [2] [3, 1], -3792)) (.leaf (.fds [2] [4], -12714))))
    (.branch
      (.branch (.leaf (.rds1 [2, 1, 1, 1], -13716)) (.leaf (.rds1 [2, 2, 1], 2736)))
      (.branch (.leaf (.rds1 [3, 1, 1], -21456)) (.leaf (.fds [2] [2, 2], -1692)))))

private def cert5 : BinTree (MZVRel × ℤ) :=
  .branch
  (.branch
    (.branch
      (.branch
        (.leaf (.dual [2, 1, 1, 1, 1, 1], -278100))
        (.branch (.leaf (.dual [2, 1, 1, 1, 2], 250740)) (.leaf (.dual [2, 1, 1, 2, 1], 129780))))
      (.branch
        (.branch (.leaf (.dual [2, 1, 1, 3], -7200)) (.leaf (.dual [2, 1, 2, 1, 1], 161550)))
        (.branch (.leaf (.dual [2, 1, 2, 2], 108000)) (.leaf (.dual [2, 1, 3, 1], 86670)))))
    (.branch
      (.branch
        (.leaf (.dual [2, 2, 1, 1, 1], 500760))
        (.branch (.leaf (.dual [2, 2, 1, 2], -37530)) (.leaf (.dual [2, 2, 2, 1], 20340))))
      (.branch
        (.branch (.leaf (.dual [2, 3, 1, 1], 13140)) (.leaf (.dual [2, 4, 1], 231210)))
        (.branch (.leaf (.dual [3, 1, 1, 1, 1], 375390)) (.leaf (.dual [3, 1, 2, 1], 4500))))))
  (.branch
    (.branch
      (.branch
        (.leaf (.dual [3, 2, 1, 1], 207540))
        (.branch (.leaf (.dual [4, 1, 1, 1], 974430)) (.leaf (.fds [3] [4], 75465))))
      (.branch
        (.branch (.leaf (.fds [2] [4, 1], -54180)) (.leaf (.fds [2] [5], -170595)))
        (.branch (.leaf (.rds1 [2, 1, 1, 1, 1], -255060)) (.leaf (.rds1 [2, 1, 1, 2], 7200)))))
    (.branch
      (.branch
        (.branch (.leaf (.rds1 [2, 1, 2, 1], -120960)) (.leaf (.rds1 [2, 2, 1, 1], 38970)))
        (.branch (.leaf (.rds1 [2, 3, 1], -34290)) (.leaf (.rds1 [3, 1, 1, 1], 189450))))
      (.branch
        (.branch (.leaf (.fds [2] [3, 1, 1], 107550)) (.leaf (.fds [2] [3, 2], 9270)))
        (.branch (.leaf (.fds [2] [2, 3], 5220)) (.leaf (.fds [3] [3, 1], -1800))))))

private def cert6 : BinTree (MZVRel × ℤ) :=
  .branch
  (.branch
    (.branch
      (.branch
        (.branch
          (.leaf (.dual [2, 1, 1, 1, 1, 1, 1], -494993700))
          (.branch (.leaf (.dual [2, 1, 1, 1, 1, 2], 533977380)) (.leaf (.dual [2, 1, 1, 1, 2, 1], 820097460))))
        (.branch
          (.branch (.leaf (.dual [2, 1, 1, 1, 3], 22740480)) (.leaf (.dual [2, 1, 1, 2, 1, 1], -1534087620)))
          (.branch (.leaf (.dual [2, 1, 1, 2, 2], -234141840)) (.leaf (.dual [2, 1, 1, 3, 1], -633494790)))))
      (.branch
        (.branch
          (.branch (.leaf (.dual [2, 1, 2, 1, 1, 1], -971505900)) (.leaf (.dual [2, 1, 2, 1, 2], 2792521710)))
          (.branch (.leaf (.dual [2, 1, 2, 2, 1], 1387122300)) (.leaf (.dual [2, 1, 3, 1, 1], 2532360780))))
        (.branch
          (.branch (.leaf (.dual [2, 1, 3, 2], 314888310)) (.leaf (.dual [2, 1, 4, 1], -1635552000)))
          (.branch (.leaf (.dual [2, 2, 1, 1, 1, 1], -2065730580)) (.leaf (.dual [2, 2, 1, 1, 2], -498078450))))))
    (.branch
      (.branch
        (.branch
          (.leaf (.dual [2, 2, 1, 2, 1], -378274050))
          (.branch (.leaf (.dual [2, 2, 2, 1, 1], 316569060)) (.leaf (.dual [2, 2, 3, 1], -58713930))))
        (.branch
          (.branch (.leaf (.dual [2, 3, 1, 1, 1], -5671587870)) (.leaf (.dual [2, 3, 2, 1], 4680414360)))
          (.branch (.leaf (.dual [2, 4, 1, 1], 14509606950)) (.leaf (.dual [2, 5, 1], -3539371680)))))
      (.branch
        (.branch
          (.branch (.leaf (.dual [3, 1, 1, 1, 1, 1], -2719513980)) (.leaf (.dual [3, 1, 1, 2, 1], 2457899910)))
          (.branch (.leaf (.dual [3, 1, 2, 1, 1], 2175966990)) (.leaf (.dual [3, 2, 1, 1, 1], -11976023880))))
        (.branch
          (.branch (.leaf (.dual [3, 3, 1, 1], 11886487290)) (.leaf (.dual [4, 1, 1, 1, 1], -25679622240)))
          (.branch (.leaf (.fds [4] [4], -674134812)) (.leaf (.fds [3] [5], 1082944611)))))))
  (.branch
    (.branch
      (.branch
        (.branch
          (.leaf (.fds [2] [5, 1], -593679996))
          (.branch (.leaf (.fds [2] [6], -241254369)) (.leaf (.rds1 [2, 1, 1, 1, 1, 1], -546971940))))
        (.branch
          (.branch (.leaf (.rds1 [2, 1, 1, 1, 2], -38983680)) (.leaf (.rds1 [2, 1, 1, 2, 1], 286120080)))
          (.branch (.leaf (.rds1 [2, 1, 1, 3], -16243200)) (.leaf (.rds1 [2, 1, 2, 1, 1], -2393168760)))))
      (.branch
        (.branch
          (.branch (.leaf (.rds1 [2, 1, 2, 2], 16243200)) (.leaf (.rds1 [2, 1, 3, 1], -331131510)))
          (.branch (.leaf (.rds1 [2, 2, 1, 1, 1], 848701800)) (.leaf (.rds1 [2, 2, 1, 2], 331131510))))
        (.branch
          (.branch (.leaf (.rds1 [2, 2, 2, 1], -418032630)) (.leaf (.rds1 [2, 3, 1, 1], 470323530)))
          (.branch (.leaf (.rds1 [2, 4, 1], -1950440310)) (.leaf (.rds1 [3, 1, 1, 1, 1], -3422420640))))))
    (.branch
      (.branch
        (.branch
          (.leaf (.rds1 [3, 1, 2, 1], 862940790))
          (.branch (.leaf (.rds1 [3, 2, 1, 1], -1341912960)) (.leaf (.rds1 [4, 1, 1, 1], -5098291200))))
        (.branch
          (.branch (.leaf (.fds [2] [3, 2, 1], -274363200)) (.leaf (.fds [2] [4, 1, 1], 157481280)))
          (.branch (.leaf (.fds [2] [4, 2], -253778832)) (.leaf (.fds [3] [4, 1], 1122549678)))))
      (.branch
        (.branch
          (.branch (.leaf (.fds [2] [2, 3, 1], 1922662710)) (.leaf (.fds [2] [3, 1, 1, 1], -1619308800)))
          (.branch (.leaf (.fds [2] [3, 1, 2], -2194537590)) (.leaf (.fds [2] [3, 3], -395813250))))
        (.branch
          (.branch (.leaf (.fds [3] [3, 2], 67430772)) (.leaf (.fds [2] [2, 2, 2], 224728560)))
          (.branch (.leaf (.fds [2] [2, 4], -378078300)) (.leaf (.fds [3, 1] [3, 1], -268142400)))))))

private def cert7 : BinTree (MZVRel × ℤ) :=
  .branch
  (.branch
    (.branch
      (.branch
        (.branch
          (.branch
            (.leaf (.dual [2, 1, 1, 1, 1, 1, 1, 1], -18264863682))
            (.branch (.leaf (.dual [2, 1, 1, 1, 1, 1, 2], 10656795672)) (.leaf (.dual [2, 1, 1, 1, 1, 2, 1], 21782270772))))
          (.branch
            (.branch (.leaf (.dual [2, 1, 1, 1, 1, 3], -110073600)) (.leaf (.dual [2, 1, 1, 1, 2, 1, 1], 42853579362)))
            (.branch (.leaf (.dual [2, 1, 1, 1, 2, 2], 3611054520)) (.leaf (.dual [2, 1, 1, 1, 3, 1], -9057571920)))))
        (.branch
          (.branch
            (.branch (.leaf (.dual [2, 1, 1, 1, 4], -110073600)) (.leaf (.dual [2, 1, 1, 2, 1, 1, 1], 53198549028)))
            (.branch (.leaf (.dual [2, 1, 1, 2, 1, 2], -1270289340)) (.leaf (.dual [2, 1, 1, 2, 2, 1], -2881892520))))
          (.branch
            (.branch (.leaf (.dual [2, 1, 1, 2, 3], -39312000)) (.leaf (.dual [2, 1, 1, 3, 1, 1], -6660999360)))
            (.branch (.leaf (.dual [2, 1, 1, 3, 2], 58968000)) (.leaf (.dual [2, 1, 1, 4, 1], -235872000))))))
      (.branch
        (.branch
          (.branch
            (.leaf (.dual [2, 1, 2, 1, 1, 1, 1], 59247007758))
            (.branch (.leaf (.dual [2, 1, 2, 1, 1, 2], -996772716)) (.leaf (.dual [2, 1, 2, 1, 2, 1], -7776665766))))
          (.branch
            (.branch (.leaf (.dual [2, 1, 2, 1, 3], 1788787980)) (.leaf (.dual [2, 1, 2, 2, 1, 1], -1980440586)))
            (.branch (.leaf (.dual [2, 1, 2, 2, 2], -1474200000)) (.leaf (.dual [2, 1, 2, 3, 1], -5537168190)))))
        (.branch
          (.branch
            (.branch (.leaf (.dual [2, 1, 3, 1, 1, 1], -6355780596)) (.leaf (.dual [2, 1, 3, 1, 2], -1534157280)))
            (.branch (.leaf (.dual [2, 1, 3, 2, 1], -4981413150)) (.leaf (.dual [2, 1, 4, 1, 1], -6437565180))))
          (.branch
            (.branch (.leaf (.dual [2, 1, 4, 2], -3314185560)) (.leaf (.dual [2, 1, 5, 1], 2558264040)))
            (.branch (.leaf (.dual [2, 2, 1, 1, 1, 1, 1], 69836548572)) (.leaf (.dual [2, 2, 1, 1, 1, 2], 2719311120)))))))
    (.branch
      (.branch
        (.branch
          (.branch
            (.leaf (.dual [2, 2, 1, 1, 2, 1], -10568625660))
            (.branch (.leaf (.dual [2, 2, 1, 2, 1, 1], -15075378180)) (.leaf (.dual [2, 2, 1, 2, 2], 1059166710))))
          (.branch
            (.branch (.leaf (.dual [2, 2, 1, 3, 1], 3071013660)) (.leaf (.dual [2, 2, 2, 1, 1, 1], -12729819096)))
            (.branch (.leaf (.dual [2, 2, 2, 1, 2], 1457237250)) (.leaf (.dual [2, 2, 2, 2, 1], -1615992120)))))
        (.branch
          (.branch
            (.branch (.leaf (.dual [2, 2, 3, 1, 1], -2634350040)) (.leaf (.dual [2, 2, 4, 1], 2392560990)))
            (.branch (.leaf (.dual [2, 3, 1, 1, 1, 1], -24236687880)) (.leaf (.dual [2, 3, 1, 1, 2], -2037541320))))
          (.branch
            (.branch (.leaf (.dual [2, 3, 1, 2, 1], 1597987080)) (.leaf (.dual [2, 3, 2, 1, 1], -2966318280)))
            (.branch (.leaf (.dual [2, 3, 3, 1], 2578377600)) (.leaf (.dual [2, 4, 1, 1, 1], 470473920))))))
      (.branch
        (.branch
          (.branch
            (.branch (.leaf (.dual [2, 4, 2, 1], 7754743170)) (.leaf (.dual [2, 5, 1, 1], 22860368100)))
            (.branch (.leaf (.dual [2, 6, 1], 2303879940)) (.leaf (.dual [3, 1, 1, 1, 1, 1, 1], 131827850172))))
          (.branch
            (.branch (.leaf (.dual [3, 1, 1, 1, 2, 1], -8407768410)) (.leaf (.dual [3, 1, 1, 2, 1, 1], -4386197070)))
            (.branch (.leaf (.dual [3, 1, 1, 3, 1], -6602021010)) (.leaf (.dual [3, 1, 2, 1, 1, 1], -11818064466)))))
        (.branch
          (.branch
            (.branch (.leaf (.dual [3, 1, 2, 2, 1], -16270532640)) (.leaf (.dual [3, 1, 3, 1, 1], -33146069400)))
            (.branch (.leaf (.dual [3, 2, 1, 1, 1, 1], -7250684130)) (.leaf (.dual [3, 2, 1, 2, 1], -24528917970))))
          (.branch
            (.branch (.leaf (.dual [3, 2, 2, 1, 1], -36587988450)) (.leaf (.dual [3, 3, 1, 1, 1], -52306490610)))
            (.branch (.leaf (.dual [3, 4, 1, 1], 68506988220)) (.leaf (.dual [4, 1, 1, 1, 1, 1], 46750288860))))))))
  (.branch
    (.branch
      (.branch
        (.branch
          (.branch
            (.leaf (.dual [4, 1, 2, 1, 1], -100128128490))
            (.branch (.leaf (.dual [4, 2, 1, 1, 1], -114612554430)) (.leaf (.dual [5, 1, 1, 1, 1], -171876276540))))
          (.branch
            (.branch (.leaf (.fds [4] [5], 1122912198)) (.leaf (.fds [3] [6], -506420532)))
            (.branch (.leaf (.fds [2] [6, 1], 4757414310)) (.leaf (.fds [2] [7], -13155071148)))))
        (.branch
          (.branch
            (.branch (.leaf (.rds1 [2, 1, 1, 1, 1, 1, 1], -18013266882)) (.leaf (.rds1 [2, 1, 1, 1, 1, 2], -7230672810)))
            (.branch (.leaf (.rds1 [2, 1, 1, 1, 2, 1], 3596031090)) (.leaf (.rds1 [2, 1, 1, 1, 3], 188697600))))
          (.branch
            (.branch (.leaf (.rds1 [2, 1, 1, 2, 1, 1], 6311191770)) (.leaf (.rds1 [2, 1, 1, 2, 2], -149385600)))
            (.branch (.leaf (.rds1 [2, 1, 1, 3, 1], 1879205580)) (.leaf (.rds1 [2, 1, 2, 1, 1, 1], 6411556746))))))
      (.branch
        (.branch
          (.branch
            (.branch (.leaf (.rds1 [2, 1, 2, 1, 2], -1977485580)) (.leaf (.rds1 [2, 1, 2, 2, 1], 5358409560)))
            (.branch (.leaf (.rds1 [2, 1, 3, 1, 1], 5300430840)) (.leaf (.rds1 [2, 1, 3, 2], 1788787980))))
          (.branch
            (.branch (.leaf (.rds1 [2, 1, 4, 1], 1564709580)) (.leaf (.rds1 [2, 2, 1, 1, 1, 1], 4830206490)))
            (.branch (.leaf (.rds1 [2, 2, 1, 1, 2], 224496000)) (.leaf (.rds1 [2, 2, 1, 2, 1], -1087102710)))))
        (.branch
          (.branch
            (.branch (.leaf (.rds1 [2, 2, 2, 1, 1], 146366730)) (.leaf (.rds1 [2, 2, 3, 1], 135737370)))
            (.branch (.leaf (.rds1 [2, 3, 1, 1, 1], 2284789320)) (.leaf (.rds1 [2, 3, 2, 1], 2323929690))))
          (.branch
            (.branch (.leaf (.rds1 [2, 4, 1, 1], -2780467920)) (.leaf (.rds1 [2, 5, 1], 4012900020)))
            (.branch (.leaf (.rds1 [3, 1, 1, 1, 1, 1], 9157157550)) (.leaf (.rds1 [3, 1, 1, 2, 1], 2353248990)))))))
    (.branch
      (.branch
        (.branch
          (.branch
            (.leaf (.rds1 [3, 1, 2, 1, 1], 4367165580))
            (.branch (.leaf (.rds1 [3, 2, 1, 1, 1], 7561696770)) (.leaf (.rds1 [3, 3, 1, 1], 2909158920))))
          (.branch
            (.branch (.leaf (.rds1 [4, 1, 1, 1, 1], 22168476900)) (.leaf (.fds [2] [4, 2, 1], 4472808750)))
            (.branch (.leaf (.fds [2] [5, 1, 1], 6967943460)) (.leaf (.fds [2] [5, 2], 5560321248)))))
        (.branch
          (.branch
            (.branch (.leaf (.fds [3] [4, 2], -1697561514)) (.leaf (.fds [3] [5, 1], -4285637892)))
            (.branch (.leaf (.fds [2] [3, 2, 1, 1], -3723491790)) (.leaf (.fds [2] [3, 3, 1], 4414236030))))
          (.branch
            (.branch (.leaf (.fds [2] [4, 1, 1, 1], -7266272940)) (.leaf (.fds [2] [4, 1, 2], -187126200)))
            (.branch (.leaf (.fds [2] [4, 3], 2593241118)) (.leaf (.fds [2] [2, 4, 1], 1120079880))))))
      (.branch
        (.branch
          (.branch
            (.branch (.leaf (.fds [2] [3, 1, 1, 1, 1], 2369566440)) (.leaf (.fds [2] [3, 1, 2, 1], -4003010910)))
            (.branch (.leaf (.fds [2] [3, 2, 2], 426862440)) (.leaf (.fds [2] [3, 4], 1996065828))))
          (.branch
            (.branch (.leaf (.fds [3] [3, 3], -1021394160)) (.leaf (.fds [2] [2, 2, 1, 1, 1], -3727379160)))
            (.branch (.leaf (.fds [2] [2, 3, 2], -274517100)) (.leaf (.fds [2] [2, 5], 2158818120)))))
        (.branch
          (.branch
            (.branch (.leaf (.fds [2] [3, 1, 3], -92078640)) (.leaf (.fds [4] [4, 1], 1185611598)))
            (.branch (.leaf (.fds [2] [2, 1, 1, 1, 1, 1], 7529444010)) (.leaf (.fds [2] [2, 2, 3], 383539320))))
          (.branch
            (.branch (.leaf (.fds [3] [4, 1, 1], 695356920)) (.leaf (.fds [4] [3, 2], 662561208)))
            (.branch (.leaf (.fds [3] [2, 4], -873266148)) (.leaf (.fds [3] [3, 2, 1], 207800640))))))))

private lemma check1 : checkCert cert1 target1 = true := rfl
private lemma check2 : checkCert cert2 target2 = true := rfl
private lemma check3 : checkCert cert3 target3 = true := rfl
private lemma check4 : checkCert cert4 target4 = true := rfl
private lemma check5 : checkCert cert5 target5 = true := rfl
private lemma check6 : checkCert cert6 target6 = true := rfl
private lemma check7 : checkCert cert7 target7 = true := rfl

theorem mzv_id1 : CM_val 1 = -16 * OMA.S_mo_508845.ζ 3 := by
  have h0 := evalBin_eq_zero_of_checkCert cert1 target1 check1
  simp only [target1, evalBin_branch, evalBin_scale, evalBin_CM3_lin 1 (by omega), evalBin_leaf] at h0
  rw [mzv_singleton_eq_zeta 3 (by omega)] at h0
  unfold CM_val; norm_num at h0 ⊢; linarith

theorem mzv_id2 : CM_val 2 = 107 * OMA.S_mo_508845.ζ 4 := by
  have h0 := evalBin_eq_zero_of_checkCert cert2 target2 check2
  simp only [target2, evalBin_branch, evalBin_scale, evalBin_CM3_lin 2 (by omega), evalBin_leaf] at h0
  rw [mzv_singleton_eq_zeta 4 (by omega)] at h0
  unfold CM_val; norm_num at h0 ⊢; linarith

theorem mzv_id3 : CM_val 3 = 20 * (4 * Real.pi ^ 2 * OMA.S_mo_508845.ζ 3 - 81 * OMA.S_mo_508845.ζ 5) := by
  have h0 := evalBin_eq_zero_of_checkCert cert3 target3 check3
  have h2 := leaf_conv 2 (by omega)
  have h3 := leaf_conv 3 (by omega)
  simp only [target3, evalBin_branch, evalBin_scale, evalBin_CM3_lin 3 (by omega),
    evalBin_stuffleBin h2 h3, evalBin_leaf] at h0
  rw [pi_sq_eq_six_mul_mzv_two, ← mzv_singleton_eq_zeta 3 (by omega), ← mzv_singleton_eq_zeta 5 (by omega)]
  unfold CM_val; norm_num at h0 ⊢; linarith

theorem mzv_id4 : CM_val 4 = 21 * (415 * OMA.S_mo_508845.ζ 6 - 128 * OMA.S_mo_508845.ζ 3 ^ 2) := by
  have h0 := evalBin_eq_zero_of_checkCert cert4 target4 check4
  have h3 := leaf_conv 3 (by omega)
  simp only [target4, evalBin_branch, evalBin_scale, evalBin_CM3_lin 4 (by omega),
    evalBin_stuffleBin h3 h3, evalBin_leaf] at h0
  rw [← mzv_singleton_eq_zeta 6 (by omega), ← mzv_singleton_eq_zeta 3 (by omega)]
  unfold CM_val; norm_num at h0 ⊢; linarith

theorem mzv_id5 : (1 / 30 : ℝ) * CM_val 5 =
    5400 * OMA.S_mo_508845.ζ 2 * OMA.S_mo_508845.ζ 5 +
    272 * OMA.S_mo_508845.ζ 3 * OMA.S_mo_508845.ζ 4 -
    10761 * OMA.S_mo_508845.ζ 7 := by
  have h0 := evalBin_eq_zero_of_checkCert cert5 target5 check5
  have h2 := leaf_conv 2 (by omega)
  have h3 := leaf_conv 3 (by omega)
  have h4 := leaf_conv 4 (by omega)
  have h5 := leaf_conv 5 (by omega)
  simp only [target5, evalBin_branch, evalBin_scale, evalBin_CM3_lin 5 (by omega),
    evalBin_stuffleBin h2 h5, evalBin_stuffleBin h3 h4, evalBin_leaf] at h0
  rw [← mzv_singleton_eq_zeta 2 (by omega), ← mzv_singleton_eq_zeta 5 (by omega),
      ← mzv_singleton_eq_zeta 3 (by omega), ← mzv_singleton_eq_zeta 4 (by omega),
      ← mzv_singleton_eq_zeta 7 (by omega)]
  unfold CM_val; norm_num at h0 ⊢; linarith

theorem mzv_id6 : (2 / 15 : ℝ) * CM_val 6 =
    90665 * OMA.S_mo_508845.ζ 8 -
    138240 * OMA.S_mo_508845.ζ 3 * OMA.S_mo_508845.ζ 5 +
    44928 * OMA.S_mo_508845.ζ53 +
    53760 * OMA.S_mo_508845.ζ 2 * OMA.S_mo_508845.ζ 3 ^ 2 := by
  have h0 := evalBin_eq_zero_of_checkCert cert6 target6 check6
  have h2 := leaf_conv 2 (by omega)
  have h3 := leaf_conv 3 (by omega)
  have h5 := leaf_conv 5 (by omega)
  have h33 := stuffleBin_conv h3 h3
  simp only [target6, evalBin_branch, evalBin_scale, evalBin_CM3_lin 6 (by omega),
    evalBin_stuffleBin h3 h5, evalBin_stuffleBin h2 h33, evalBin_stuffleBin h3 h3,
    evalBin_leaf] at h0
  rw [← mzv_singleton_eq_zeta 8 (by omega), ← mzv_singleton_eq_zeta 3 (by omega),
      ← mzv_singleton_eq_zeta 5 (by omega), ← mzv_53_eq_zeta53,
      ← mzv_singleton_eq_zeta 2 (by omega)]
  unfold CM_val; norm_num at h0 ⊢; linarith

theorem mzv_id7 : (1 / 420 : ℝ) * CM_val 7 =
    161415 * OMA.S_mo_508845.ζ 2 * OMA.S_mo_508845.ζ 7 +
    2340 * OMA.S_mo_508845.ζ 3 * OMA.S_mo_508845.ζ 6 +
    13770 * OMA.S_mo_508845.ζ 4 * OMA.S_mo_508845.ζ 5 -
    6272 * OMA.S_mo_508845.ζ 3 ^ 3 -
    284755 * OMA.S_mo_508845.ζ 9 := by
  have h0 := evalBin_eq_zero_of_checkCert cert7 target7 check7
  have h2 := leaf_conv 2 (by omega)
  have h3 := leaf_conv 3 (by omega)
  have h4 := leaf_conv 4 (by omega)
  have h5 := leaf_conv 5 (by omega)
  have h6 := leaf_conv 6 (by omega)
  have h7 := leaf_conv 7 (by omega)
  have h33 := stuffleBin_conv h3 h3
  simp only [target7, evalBin_branch, evalBin_scale, evalBin_CM3_lin 7 (by omega),
    evalBin_stuffleBin h2 h7, evalBin_stuffleBin h3 h6, evalBin_stuffleBin h4 h5,
    evalBin_stuffleBin h3 h33, evalBin_stuffleBin h3 h3, evalBin_leaf] at h0
  rw [← mzv_singleton_eq_zeta 2 (by omega), ← mzv_singleton_eq_zeta 7 (by omega),
      ← mzv_singleton_eq_zeta 3 (by omega), ← mzv_singleton_eq_zeta 6 (by omega),
      ← mzv_singleton_eq_zeta 4 (by omega), ← mzv_singleton_eq_zeta 5 (by omega),
      ← mzv_singleton_eq_zeta 9 (by omega)]
  unfold CM_val; norm_num at h0 ⊢; linarith


/-! ## Section 4: Holomorphic Term-by-Term Differentiation & 7-Jet Expansion -/



/-! ### Part 1: Master holomorphic term-by-term `iteratedDeriv` & real-complex bridge -/

lemma tendstoLocallyUniformlyOn_iteratedDeriv {U : Set ℂ} (hU : IsOpen U)
    {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hunif : TendstoLocallyUniformlyOn F f atTop U)
    (hdiff : ∀ N, DifferentiableOn ℂ (F N) U) (m : ℕ) :
    TendstoLocallyUniformlyOn (fun N => iteratedDeriv m (F N)) (iteratedDeriv m f) atTop U ∧
      ∀ N, DifferentiableOn ℂ (iteratedDeriv m (F N)) U := by
  induction m with
  | zero =>
    simpa only [iteratedDeriv_zero] using ⟨hunif, hdiff⟩
  | succ m ih =>
    rcases ih with ⟨hunif_m, hdiff_m⟩
    constructor
    · have h := hunif_m.deriv (Eventually.of_forall hdiff_m) hU
      simpa only [Function.comp_def, iteratedDeriv_succ] using h
    · intro N
      rw [iteratedDeriv_succ]
      exact (hdiff_m N).deriv hU

/-- Term-by-term `HasSum` of `iteratedDeriv m` at `0` for an M-dominated holomorphic series on `closedBall 0 R`. -/
lemma hasSum_iteratedDeriv_tsum_complex {f : ℕ → ℂ → ℂ} {u : ℕ → ℝ} {R : ℝ} (hR : 0 < R)
    (hu : Summable u)
    (hdiff : ∀ n, DifferentiableOn ℂ (f n) (Metric.ball 0 (2 * R)))
    (hbound : ∀ n, ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖f n z‖ ≤ u n) :
    DifferentiableOn ℂ (fun z => ∑' n, f n z) (Metric.ball 0 R) ∧
      ∀ m : ℕ, HasSum (fun n => iteratedDeriv m (f n) 0) (iteratedDeriv m (fun z => ∑' n, f n z) 0) := by
  have hsub1 : Metric.ball (0 : ℂ) R ⊆ Metric.closedBall (0 : ℂ) R := Metric.ball_subset_closedBall
  have hsub2 : Metric.closedBall (0 : ℂ) R ⊆ Metric.ball (0 : ℂ) (2 * R) :=
    Metric.closedBall_subset_ball (by linarith)
  have hunif : TendstoUniformlyOn (fun N z => ∑ n ∈ Finset.range N, f n z)
      (fun z => ∑' n, f n z) atTop (Metric.ball 0 R) :=
    tendstoUniformlyOn_tsum_nat hu fun n z hz => hbound n z (hsub1 hz)
  have hloc : TendstoLocallyUniformlyOn (fun N z => ∑ n ∈ Finset.range N, f n z)
      (fun z => ∑' n, f n z) atTop (Metric.ball 0 R) :=
    hunif.tendstoLocallyUniformlyOn
  have hFdiff : ∀ N, DifferentiableOn ℂ (fun z => ∑ n ∈ Finset.range N, f n z) (Metric.ball 0 R) := by
    intro N
    exact DifferentiableOn.fun_sum fun n _ => (hdiff n).mono (Set.Subset.trans hsub1 hsub2)
  refine ⟨hloc.differentiableOn (Eventually.of_forall hFdiff) Metric.isOpen_ball, fun m => ?_⟩
  have hm := (tendstoLocallyUniformlyOn_iteratedDeriv Metric.isOpen_ball hloc hFdiff m).1
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R := Metric.mem_ball_self hR
  have hlim_F : Tendsto (fun N => iteratedDeriv m (fun z => ∑ n ∈ Finset.range N, f n z) 0)
      atTop (𝓝 (iteratedDeriv m (fun z => ∑' n, f n z) 0)) :=
    hm.tendsto_at h0_mem
  have hsum_eq : ∀ N, iteratedDeriv m (fun z => ∑ n ∈ Finset.range N, f n z) 0 =
      ∑ n ∈ Finset.range N, iteratedDeriv m (f n) 0 := by
    intro N
    refine iteratedDeriv_fun_sum fun n _ => ?_
    have hc : ContDiffOn ℂ (m : WithTop ℕ∞) (f n) (Metric.ball 0 (2 * R)) :=
      (hdiff n).contDiffOn Metric.isOpen_ball
    exact hc.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by linarith)))
  have hlim_sum : Tendsto (fun N => ∑ n ∈ Finset.range N, iteratedDeriv m (f n) 0)
      atTop (𝓝 (iteratedDeriv m (fun z => ∑' n, f n z) 0)) := by
    simpa only [hsum_eq] using hlim_F
  have hs_der : Summable (fun n => iteratedDeriv m (f n) 0) := by
    refine Summable.of_norm_bounded (hu.mul_left ((m.factorial : ℝ) / R ^ m)) fun n => ?_
    have hdc : DiffContOnCl ℂ (f n) (Metric.ball 0 R) := by
      refine ⟨(hdiff n).mono (Set.Subset.trans hsub1 hsub2), ?_⟩
      rw [closure_ball (0 : ℂ) (ne_of_gt hR)]
      exact ((hdiff n).mono hsub2).continuousOn
    have hcb := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m hR hdc
      (fun z hz => hbound n z (Metric.sphere_subset_closedBall hz))
    calc ‖iteratedDeriv m (f n) 0‖ ≤ (m.factorial : ℝ) * u n / R ^ m := hcb
      _ = (m.factorial : ℝ) / R ^ m * u n := by ring
  have htsum_eq : (∑' n, iteratedDeriv m (f n) 0) = iteratedDeriv m (fun z => ∑' n, f n z) 0 :=
    tendsto_nhds_unique hs_der.hasSum.tendsto_sum_nat hlim_sum
  rw [← htsum_eq]
  exact hs_der.hasSum

/-- Real-complex bridge for `iteratedDeriv` and smoothness on `(-R, R)`. -/
lemma iteratedDeriv_real_eq_complex {fC : ℂ → ℂ} {fR : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hdiff : DifferentiableOn ℂ fC (Metric.ball 0 R))
    (hreal : ∀ x : ℝ, |x| < R → fC (x : ℂ) = (fR x : ℂ)) :
    ContDiffAt ℝ (7 : WithTop ℕ∞) fR 0 ∧
      ∀ m : ℕ, ∀ x : ℝ, |x| < R → iteratedDeriv m fC (x : ℂ) = ((iteratedDeriv m fR x : ℝ) : ℂ) := by
  have hiter_diff : ∀ m : ℕ, DifferentiableOn ℂ (iteratedDeriv m fC) (Metric.ball 0 R) := by
    intro m
    induction m with
    | zero => simpa only [iteratedDeriv_zero] using hdiff
    | succ m ih => rw [iteratedDeriv_succ]; exact ih.deriv Metric.isOpen_ball
  have hiter_eq : ∀ m : ℕ, ∀ x : ℝ, |x| < R → iteratedDeriv m fC (x : ℂ) = ((iteratedDeriv m fR x : ℝ) : ℂ) := by
    intro m
    induction m with
    | zero =>
      intro x hx
      simpa only [iteratedDeriv_zero] using hreal x hx
    | succ m ih =>
      intro x hx
      have hx_mem : (x : ℂ) ∈ Metric.ball (0 : ℂ) R := by
        simp only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
        exact hx
      have hdC : HasDerivAt (iteratedDeriv m fC) (iteratedDeriv (m + 1) fC (x : ℂ)) (x : ℂ) := by
        rw [iteratedDeriv_succ]
        exact ((hiter_diff m).differentiableAt (Metric.isOpen_ball.mem_nhds hx_mem)).hasDerivAt
      have hd_ofReal : HasDerivAt (fun t : ℝ => iteratedDeriv m fC (t : ℂ))
          (iteratedDeriv (m + 1) fC (x : ℂ)) x := hdC.comp_ofReal
      have hev : (fun t : ℝ => ((iteratedDeriv m fR t : ℝ) : ℂ)) =ᶠ[𝓝 x]
          (fun t : ℝ => iteratedDeriv m fC (t : ℂ)) := by
        filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp hx)] with t ht
        exact (ih t (abs_lt.mpr ht)).symm
      have hdR_C : HasDerivAt (fun t : ℝ => ((iteratedDeriv m fR t : ℝ) : ℂ))
          (iteratedDeriv (m + 1) fC (x : ℂ)) x := hd_ofReal.congr_of_eventuallyEq hev
      have hd_re : HasDerivAt (iteratedDeriv m fR) (iteratedDeriv (m + 1) fC (x : ℂ)).re x := by
        have h := (Complex.reCLM.hasFDerivAt.comp x hdR_C.hasFDerivAt).hasDerivAt
        simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.toSpanSingleton_apply, one_smul] using h
      have hd_im : HasDerivAt (fun _ : ℝ => (0 : ℝ)) (iteratedDeriv (m + 1) fC (x : ℂ)).im x := by
        have h := (Complex.imCLM.hasFDerivAt.comp x hdR_C.hasFDerivAt).hasDerivAt
        simpa only [Function.comp_def, Complex.imCLM_apply, Complex.ofReal_im,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.toSpanSingleton_apply, one_smul] using h
      have hre_eq : iteratedDeriv (m + 1) fR x = (iteratedDeriv (m + 1) fC (x : ℂ)).re := by
        rw [iteratedDeriv_succ]; exact hd_re.deriv
      have him_eq : (iteratedDeriv (m + 1) fC (x : ℂ)).im = 0 :=
        hd_im.unique (hasDerivAt_const x (0 : ℝ))
      exact Complex.ext (by simp [hre_eq]) (by simp [him_eq])
  have hsmooth : ContDiffAt ℝ (7 : WithTop ℕ∞) fR 0 := by
    have hcC : ContDiffAt ℂ (7 : WithTop ℕ∞) fC 0 :=
      (hdiff.contDiffOn Metric.isOpen_ball).contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR))
    have hcC0 : ContDiffAt ℝ (7 : WithTop ℕ∞) fC (Complex.ofRealCLM 0) := by
      simpa using hcC.restrict_scalars ℝ
    have hc_comp : ContDiffAt ℝ (7 : WithTop ℕ∞) (fun x : ℝ => fC (x : ℂ)) 0 :=
      hcC0.comp 0 Complex.ofRealCLM.contDiff.contDiffAt
    have hcR : ContDiffAt ℝ (7 : WithTop ℕ∞) (fun x : ℝ => (fC (x : ℂ)).re) 0 :=
      Complex.reCLM.contDiff.contDiffAt.comp 0 hc_comp
    have hev : (fun x : ℝ => (fC (x : ℂ)).re) =ᶠ[𝓝 (0 : ℝ)] fR := by
      filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Set.Ioo (-R) R from ⟨by linarith, hR⟩)] with x hx
      rw [hreal x (abs_lt.mpr hx), Complex.ofReal_re]
    exact hcR.congr_of_eventuallyEq hev.symm
  exact ⟨hsmooth, hiter_eq⟩

/-! ### Part 2: `HasJet7` truncated Taylor algebra -/

def HasJet7 (f : ℝ → ℝ) (a : ℕ → ℝ) : Prop :=
  ContDiffAt ℝ (7 : WithTop ℕ∞) f 0 ∧ ∀ j ≤ 7, iteratedDeriv j f 0 = (j.factorial : ℝ) * a j

lemma HasJet7.congr {f g : ℝ → ℝ} {a : ℕ → ℝ} (hf : HasJet7 f a) (hfg : f =ᶠ[𝓝 0] g) :
    HasJet7 g a := by
  refine ⟨hf.1.congr_of_eventuallyEq hfg.symm, fun j hj => ?_⟩
  rw [← hfg.iteratedDeriv_eq j, hf.2 j hj]

lemma HasJet7.congr_coeff {f : ℝ → ℝ} {a b : ℕ → ℝ} (hf : HasJet7 f a)
    (hab : ∀ j ≤ 7, a j = b j) : HasJet7 f b :=
  ⟨hf.1, fun j hj => by rw [hf.2 j hj, hab j hj]⟩

lemma HasJet7.const (c : ℝ) : HasJet7 (fun _ => c) (fun j => if j = 0 then c else 0) := by
  refine ⟨contDiffAt_const, fun j _ => ?_⟩
  cases j with
  | zero => simp [iteratedDeriv_zero]
  | succ j => simp [iteratedDeriv_const]

lemma HasJet7.mul {f g : ℝ → ℝ} {a b : ℕ → ℝ} (hf : HasJet7 f a) (hg : HasJet7 g b) :
    HasJet7 (fun x => f x * g x) (fun j => ∑ i ∈ Finset.range (j + 1), a i * b (j - i)) := by
  refine ⟨hf.1.mul hg.1, fun j hj => ?_⟩
  have hcf : ContDiffAt ℝ (j : WithTop ℕ∞) f 0 := hf.1.of_le (by exact_mod_cast hj)
  have hcg : ContDiffAt ℝ (j : WithTop ℕ∞) g 0 := hg.1.of_le (by exact_mod_cast hj)
  have hmul : iteratedDeriv j (f * g) 0 =
      ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * iteratedDeriv i f 0 * iteratedDeriv (j - i) g 0 :=
    iteratedDeriv_mul hcf hcg
  change iteratedDeriv j (f * g) 0 = _
  rw [hmul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [hf.2 i (by omega), hg.2 (j - i) (by omega)]
  have hch : (j.choose i : ℝ) * (i.factorial : ℝ) * ((j - i).factorial : ℝ) = (j.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hij
  calc (j.choose i : ℝ) * ((i.factorial : ℝ) * a i) * (((j - i).factorial : ℝ) * b (j - i))
      = ((j.choose i : ℝ) * (i.factorial : ℝ) * ((j - i).factorial : ℝ)) * (a i * b (j - i)) := by ring
    _ = (j.factorial : ℝ) * (a i * b (j - i)) := by rw [hch]

lemma HasJet7.const_mul {f : ℝ → ℝ} {a : ℕ → ℝ} (c : ℝ) (hf : HasJet7 f a) :
    HasJet7 (fun x => c * f x) (fun j => c * a j) := by
  have h := (HasJet7.const c).mul hf
  refine h.congr_coeff fun j _ => ?_
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi0; simp [hi0]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos j)) h0

private lemma contDiffAt_iteratedDeriv {m k : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ ((m + k : ℕ) : WithTop ℕ∞) f x) :
    ContDiffAt ℝ (m : WithTop ℕ∞) (iteratedDeriv k f) x := by
  induction k generalizing m with
  | zero => simpa only [iteratedDeriv_zero, add_zero] using hf
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have h1 : ContDiffAt ℝ ((m + 1 : ℕ) : WithTop ℕ∞) (iteratedDeriv k f) x := by
      have heq : (m + 1) + k = m + (k + 1) := by omega
      exact ih (heq ▸ hf)
    exact h1.derivWithin (by norm_cast)

lemma iteratedDeriv_comp_const_mul_at {n : ℕ} {f : ℝ → ℝ} {c x : ℝ}
    (hf : ContDiffAt ℝ (n : WithTop ℕ∞) f (c * x)) :
    iteratedDeriv n (fun t => f (c * t)) x = c ^ n * iteratedDeriv n f (c * x) := by
  induction n generalizing x with
  | zero => simp [iteratedDeriv_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hcont_ev : ∀ᶠ t in 𝓝 x, ContDiffAt ℝ (n : WithTop ℕ∞) f (c * t) := by
      have h1 : ∀ᶠ y in 𝓝 (c * x), ContDiffAt ℝ (n : WithTop ℕ∞) f y :=
        (hf.of_le (by exact_mod_cast Nat.le_succ n)).eventually (by simp)
      exact ((continuous_const.mul continuous_id).continuousAt).eventually h1
    have heq : (iteratedDeriv n fun t => f (c * t)) =ᶠ[𝓝 x]
        (fun t => c ^ n * iteratedDeriv n f (c * t)) := by
      filter_upwards [hcont_ev] with t ht
      exact ih ht
    rw [heq.deriv_eq]
    have hdiff_n : DifferentiableAt ℝ (iteratedDeriv n f) (c * x) := by
      have h1 : ContDiffAt ℝ ((1 + n : ℕ) : WithTop ℕ∞) f (c * x) := by
        simpa only [add_comm 1 n] using hf
      exact (contDiffAt_iteratedDeriv h1).differentiableAt (by norm_num)
    have hcomp : HasDerivAt (fun t => iteratedDeriv n f (c * t))
        (deriv (iteratedDeriv n f) (c * x) * c) x := by
      have h1 : HasDerivAt (fun t : ℝ => c * t) c x := by
        simpa using (hasDerivAt_id x).const_mul c
      exact hdiff_n.hasDerivAt.comp x h1
    have hmul := hcomp.const_mul (c ^ n)
    rw [hmul.deriv, pow_succ]
    ring

lemma HasJet7.comp_const_mul {f : ℝ → ℝ} {a : ℕ → ℝ} (c : ℝ) (hf : HasJet7 f a) :
    HasJet7 (fun x => f (c * x)) (fun j => c ^ j * a j) := by
  have hf0 : ContDiffAt ℝ (7 : WithTop ℕ∞) f (c * 0) := by simpa only [mul_zero] using hf.1
  refine ⟨hf0.comp 0 (contDiffAt_const.mul contDiffAt_id), fun j hj => ?_⟩
  have hcj : ContDiffAt ℝ (j : WithTop ℕ∞) f (c * 0) := by
    simpa only [mul_zero] using hf.1.of_le (by exact_mod_cast hj)
  rw [iteratedDeriv_comp_const_mul_at hcj, mul_zero, hf.2 j hj]
  ring

/-- Unique determination of a 7-jet by multiplying by a function with nonzero constant term. -/
lemma HasJet7.of_mul_eq {f g : ℝ → ℝ} {a b c : ℕ → ℝ}
    (hf_sm : ContDiffAt ℝ (7 : WithTop ℕ∞) f 0)
    (hg : HasJet7 g b) (hb0 : b 0 ≠ 0)
    (hfg : HasJet7 (fun x => f x * g x) c)
    (hconv : ∀ j ≤ 7, ∑ i ∈ Finset.range (j + 1), a i * b (j - i) = c j) :
    HasJet7 f a := by
  refine ⟨hf_sm, ?_⟩
  intro j hj
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have hcf : ContDiffAt ℝ (j : WithTop ℕ∞) f 0 := hf_sm.of_le (by exact_mod_cast hj)
    have hcg : ContDiffAt ℝ (j : WithTop ℕ∞) g 0 := hg.1.of_le (by exact_mod_cast hj)
    have hleib : iteratedDeriv j (fun x => f x * g x) 0 =
        ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * iteratedDeriv i f 0 * iteratedDeriv (j - i) g 0 :=
      iteratedDeriv_mul hcf hcg
    rw [hfg.2 j hj, ← hconv j hj, Finset.mul_sum, Finset.sum_range_succ, Finset.sum_range_succ] at hleib
    have hprefix : ∑ i ∈ Finset.range j, (j.choose i : ℝ) * iteratedDeriv i f 0 * iteratedDeriv (j - i) g 0 =
        ∑ i ∈ Finset.range j, (j.factorial : ℝ) * (a i * b (j - i)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hij : i < j := Finset.mem_range.mp hi
      rw [ih i hij (by omega), hg.2 (j - i) (by omega)]
      have hch : (j.choose i : ℝ) * (i.factorial : ℝ) * ((j - i).factorial : ℝ) = (j.factorial : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial (le_of_lt hij)
      calc (j.choose i : ℝ) * ((i.factorial : ℝ) * a i) * (((j - i).factorial : ℝ) * b (j - i))
          = ((j.choose i : ℝ) * (i.factorial : ℝ) * ((j - i).factorial : ℝ)) * (a i * b (j - i)) := by ring
        _ = (j.factorial : ℝ) * (a i * b (j - i)) := by rw [hch]
    rw [hprefix, Nat.choose_self, Nat.sub_self, hg.2 0 (by omega)] at hleib
    simp only [Nat.cast_one, one_mul, Nat.factorial_zero] at hleib
    have heq : iteratedDeriv j f 0 * b 0 = (j.factorial : ℝ) * a j * b 0 := by linarith
    exact mul_right_cancel₀ hb0 heq

/-! ### Part 3: Complexification & uniform M-tests for `S`, `prodTermM`, and `log(prefactorC/2)` -/

noncomputable def S_C (z : ℂ) : ℂ :=
  2 * (145 * z ^ 2 - 104 * z + 18) * Complex.Gamma (2 * z - 1) * Complex.Gamma z ^ 4 /
    (9 * Complex.Gamma (3 * z) ^ 2)

noncomputable def prodTermM_C (z : ℂ) (k : ℕ) : ℂ :=
  (1 / ((k : ℂ) + 1 + 3 * z) ^ 2) *
    ∏ j ∈ Finset.range k, (((1 + 2 * z / ((j : ℂ) + 1)) / (1 + 3 * z / ((j : ℂ) + 1))) ^ 2)

noncomputable def logTerm_C (z : ℂ) (j : ℕ) : ℂ :=
  2 * Complex.log (1 + 3 * z / ((j : ℂ) + 1)) -
    4 * Complex.log (1 + z / ((j : ℂ) + 1)) -
    Complex.log (1 + 2 * z / ((j : ℂ) + 1))

noncomputable def logTerm_R (x : ℝ) (j : ℕ) : ℝ :=
  2 * Real.log (1 + 3 * x / ((j : ℝ) + 1)) -
    4 * Real.log (1 + x / ((j : ℝ) + 1)) -
    Real.log (1 + 2 * x / ((j : ℝ) + 1))

private lemma re_ge_of_norm_le {z : ℂ} {r : ℝ} (hz : ‖z‖ ≤ r) : -r ≤ z.re := by
  have h := Complex.abs_re_le_norm z
  linarith [(abs_le.mp (le_trans h hz)).1]

private lemma S_C_ofReal (x : ℝ) : S_C (x : ℂ) = (OMA.S_mo_508845.S x : ℂ) := by
  unfold S_C OMA.S_mo_508845.S
  have h1 : (2 * (x : ℂ) - 1) = ((2 * x - 1 : ℝ) : ℂ) := by push_cast; rfl
  have h2 : (3 * (x : ℂ)) = ((3 * x : ℝ) : ℂ) := by push_cast; rfl
  rw [h1, h2, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
  push_cast; rfl

private lemma prodTermM_C_ofReal (x : ℝ) (k : ℕ) : prodTermM_C (x : ℂ) k = (prodTermM x k : ℂ) := by
  unfold prodTermM_C prodTermM
  rw [← Finset.prod_pow]
  push_cast; rfl

private lemma logTerm_C_ofReal {x : ℝ} (hx : |x| < 1 / 6) (j : ℕ) :
    logTerm_C (x : ℂ) j = (logTerm_R x j : ℂ) := by
  have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hx1 : -1 / 6 < x := by linarith [(abs_lt.mp hx).1]
  have hpos1 : 0 ≤ 1 + x / ((j : ℝ) + 1) := by
    have : -(1 / 6 : ℝ) ≤ x / ((j : ℝ) + 1) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith
    linarith
  have hpos2 : 0 ≤ 1 + 2 * x / ((j : ℝ) + 1) := by
    have : -(1 / 3 : ℝ) ≤ 2 * x / ((j : ℝ) + 1) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith
    linarith
  have hpos3 : 0 ≤ 1 + 3 * x / ((j : ℝ) + 1) := by
    have : -(1 / 2 : ℝ) ≤ 3 * x / ((j : ℝ) + 1) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith
    linarith
  unfold logTerm_C logTerm_R
  have e1 : (1 : ℂ) + (x : ℂ) / ((j : ℂ) + 1) = ((1 + x / ((j : ℝ) + 1) : ℝ) : ℂ) := by push_cast; rfl
  have e2 : (1 : ℂ) + 2 * (x : ℂ) / ((j : ℂ) + 1) = ((1 + 2 * x / ((j : ℝ) + 1) : ℝ) : ℂ) := by push_cast; rfl
  have e3 : (1 : ℂ) + 3 * (x : ℂ) / ((j : ℂ) + 1) = ((1 + 3 * x / ((j : ℝ) + 1) : ℝ) : ℂ) := by push_cast; rfl
  rw [e1, e2, e3, ← Complex.ofReal_log hpos1, ← Complex.ofReal_log hpos2, ← Complex.ofReal_log hpos3]
  push_cast; rfl

private lemma Gamma_diff_of_re_pos {w : ℂ} (hw : 0 < w.re) : DifferentiableAt ℂ Complex.Gamma w := by
  refine Complex.differentiableAt_Gamma w fun m hm => ?_
  have hre := congrArg Complex.re hm
  simp only [Complex.neg_re, Complex.natCast_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) m]

/-- Uniform geometric M-test and holomorphicity for `S_C (z + n + 1)` on `ball 0 (1/6)` / `closedBall 0 (1/12)`. -/
lemma S_C_holomorphic_and_bound :
    (∀ n : ℕ, DifferentiableOn ℂ (fun z => S_C (z + (n : ℂ) + 1)) (Metric.ball 0 (1 / 6))) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ z ∈ Metric.closedBall (0 : ℂ) (1 / 12),
      ‖S_C (z + (n : ℂ) + 1)‖ ≤ C * (1 / 2 : ℝ) ^ n := by
  have hdiff : ∀ n : ℕ, DifferentiableOn ℂ (fun z => S_C (z + (n : ℂ) + 1)) (Metric.ball 0 (1 / 6)) := by
    intro n z hz
    have hnorm : ‖z‖ < 1 / 6 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hre : -1 / 6 < z.re := by linarith [(abs_lt.mp (lt_of_le_of_lt (Complex.abs_re_le_norm z) hnorm)).1]
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hw_re : 0 < (z + (n : ℂ) + 1).re := by simp; linarith
    have h2w_re : 0 < (2 * (z + (n : ℂ) + 1) - 1).re := by simp; linarith
    have h3w_re : 0 < (3 * (z + (n : ℂ) + 1)).re := by simp; linarith
    have hw_diff : DifferentiableAt ℂ (fun u : ℂ => u + (n : ℂ) + 1) z :=
      (differentiableAt_id.add (differentiableAt_const _)).add (differentiableAt_const _)
    have hpoly : DifferentiableAt ℂ (fun u : ℂ => 2 * (145 * (u + (n : ℂ) + 1) ^ 2 - 104 * (u + (n : ℂ) + 1) + 18)) z :=
      ((((hw_diff.pow 2).const_mul 145).sub (hw_diff.const_mul 104)).add (differentiableAt_const _)).const_mul 2
    have hG1 : DifferentiableAt ℂ (fun u : ℂ => Complex.Gamma (2 * (u + (n : ℂ) + 1) - 1)) z :=
      (Gamma_diff_of_re_pos h2w_re).comp z ((hw_diff.const_mul 2).sub (differentiableAt_const _))
    have hG2 : DifferentiableAt ℂ (fun u : ℂ => Complex.Gamma (u + (n : ℂ) + 1) ^ 4) z :=
      ((Gamma_diff_of_re_pos hw_re).comp z hw_diff).pow 4
    have hG3 : DifferentiableAt ℂ (fun u : ℂ => 9 * Complex.Gamma (3 * (u + (n : ℂ) + 1)) ^ 2) z :=
      (((Gamma_diff_of_re_pos h3w_re).comp z (hw_diff.const_mul 3)).pow 2).const_mul 9
    have hden : 9 * Complex.Gamma (3 * (z + (n : ℂ) + 1)) ^ 2 ≠ 0 :=
      mul_ne_zero (by norm_num) (pow_ne_zero 2 (Complex.Gamma_ne_zero_of_re_pos h3w_re))
    exact (((hpoly.mul hG1).mul hG2).div hG3 hden).differentiableWithinAt
  -- Gamma ratio kernel `G(w) = Γ(2w-1) Γ(w)^4 / Γ(3w)^2`
  set G : ℂ → ℂ := fun w => Complex.Gamma (2 * w - 1) * Complex.Gamma w ^ 4 / Complex.Gamma (3 * w) ^ 2
  have hG_cont : ContinuousOn (fun z : ℂ => ‖G (z + 1)‖) (Metric.closedBall (0 : ℂ) (1 / 12)) := by
    have hGd : DifferentiableOn ℂ (fun z : ℂ => G (z + 1)) (Metric.ball 0 (1 / 6)) := by
      intro z hz
      have hnorm : ‖z‖ < 1 / 6 := by simpa [Metric.mem_ball, dist_zero_right] using hz
      have hre : -1 / 6 < z.re := by linarith [(abs_lt.mp (lt_of_le_of_lt (Complex.abs_re_le_norm z) hnorm)).1]
      have hw : DifferentiableAt ℂ (fun u : ℂ => u + 1) z := differentiableAt_id.add (differentiableAt_const _)
      have h1 : DifferentiableAt ℂ (fun u : ℂ => Complex.Gamma (2 * (u + 1) - 1)) z :=
        (Gamma_diff_of_re_pos (by simp; linarith)).comp z ((hw.const_mul 2).sub (differentiableAt_const _))
      have h2 : DifferentiableAt ℂ (fun u : ℂ => Complex.Gamma (u + 1) ^ 4) z :=
        ((Gamma_diff_of_re_pos (by simp; linarith)).comp z hw).pow 4
      have h3 : DifferentiableAt ℂ (fun u : ℂ => Complex.Gamma (3 * (u + 1)) ^ 2) z :=
        ((Gamma_diff_of_re_pos (by simp; linarith)).comp z (hw.const_mul 3)).pow 2
      have hden : Complex.Gamma (3 * (z + 1)) ^ 2 ≠ 0 :=
        pow_ne_zero 2 (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))
      exact ((h1.mul h2).div h3 hden).differentiableWithinAt
    exact (hGd.mono (Metric.closedBall_subset_ball (by norm_num))).continuousOn.norm
  obtain ⟨M0, hM0⟩ := (isCompact_closedBall (0 : ℂ) (1 / 12)).exists_bound_of_continuousOn hG_cont
  have hM0_nn : 0 ≤ max M0 0 := le_max_right _ _
  set M1 : ℝ := max M0 0
  have hG0 : ∀ z ∈ Metric.closedBall (0 : ℂ) (1 / 12), ‖G (z + 1)‖ ≤ M1 := by
    intro z hz
    have h := hM0 z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h
    exact le_trans h (le_max_left _ _)
  -- Ratio step: `‖G (w + 1)‖ ≤ (1 / 4) * ‖G w‖` for `w = z + n + 1`, `‖z‖ ≤ 1/12`
  have hG_step : ∀ (n : ℕ) (z : ℂ), z ∈ Metric.closedBall (0 : ℂ) (1 / 12) →
      ‖G (z + (n : ℂ) + 1 + 1)‖ ≤ (1 / 4 : ℝ) * ‖G (z + (n : ℂ) + 1)‖ := by
    intro n z hz
    have hzn : ‖z‖ ≤ 1 / 12 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hre : -1 / 12 ≤ z.re := by linarith [re_ge_of_norm_le hzn]
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    set w : ℂ := z + (n : ℂ) + 1
    have hw_re : 11 / 12 + (n : ℝ) ≤ w.re := by simp [w]; linarith
    have hw_ne : w ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
    have h2w1_ne : 2 * w - 1 ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat,
        Complex.im_ofNat, zero_mul, sub_zero, Complex.one_re, Complex.zero_re] at this; linarith
    have h2w_ne : 2 * w ≠ 0 := mul_ne_zero (by norm_num) hw_ne
    have h3w_ne : 3 * w ≠ 0 := mul_ne_zero (by norm_num) hw_ne
    have h3w1_ne : 3 * w + 1 ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat,
        Complex.im_ofNat, zero_mul, sub_zero, Complex.one_re, Complex.zero_re] at this; linarith
    have h3w2_ne : 3 * w + 2 ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat,
        Complex.im_ofNat, zero_mul, sub_zero, Complex.re_ofNat, Complex.zero_re] at this; linarith
    have hG3w_ne : Complex.Gamma (3 * w) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
    have hG_rel : G (w + 1) = (2 * w * (2 * w - 1) * w ^ 4 /
        ((3 * w + 2) * (3 * w + 1) * (3 * w)) ^ 2) * G w := by
      unfold G
      have e1 : 2 * (w + 1) - 1 = 2 * w + 1 := by ring
      have e2 : 2 * w = (2 * w - 1) + 1 := by ring
      have e3 : 3 * (w + 1) = (3 * w + 2) + 1 := by ring
      have e4 : 3 * w + 2 = (3 * w + 1) + 1 := by ring
      rw [e1, Complex.Gamma_add_one _ h2w_ne, e2, Complex.Gamma_add_one _ h2w1_ne,
          Complex.Gamma_add_one _ hw_ne,
          e3, Complex.Gamma_add_one _ h3w2_ne, e4, Complex.Gamma_add_one _ h3w1_ne,
          Complex.Gamma_add_one _ h3w_ne]
      have e2' : 2 * w - 1 + 1 = 2 * w := by ring
      have e4' : 3 * w + 1 + 1 = 3 * w + 2 := by ring
      rw [e2', e4']
      field_simp
    rw [hG_rel, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    set R : ℝ := (n : ℝ) + 13 / 12
    have hR_pos : 0 < R := by simp [R]; linarith
    have hw_ub : ‖w‖ ≤ R := by
      have h1 : ‖w‖ ≤ ‖z‖ + ‖((n : ℂ) + 1)‖ := by
        simpa only [w, add_assoc] using norm_add_le z ((n : ℂ) + 1)
      have h2 : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
        have : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      simp only [R]; linarith
    have h2w1_ub : ‖2 * w - 1‖ ≤ 2 * R := by
      have h1 : 2 * w - 1 = 2 * z + (2 * (n : ℂ) + 1) := by simp [w]; ring
      rw [h1]
      have h2 : ‖2 * z + (2 * (n : ℂ) + 1)‖ ≤ ‖2 * z‖ + ‖(2 * (n : ℂ) + 1)‖ := norm_add_le _ _
      have h3 : ‖(2 : ℂ) * z‖ = 2 * ‖z‖ := by rw [norm_mul, Complex.norm_ofNat]
      have h4 : ‖(2 * (n : ℂ) + 1)‖ = 2 * (n : ℝ) + 1 := by
        have : (2 * (n : ℂ) + 1) = (((2 * (n : ℝ) + 1 : ℝ) : ℂ)) := by push_cast; rfl
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      simp only [R] at *; linarith
    have h3w1_lb : 3 * R ≤ ‖3 * w + 1‖ := by
      have h1 : (3 * w + 1).re ≤ ‖3 * w + 1‖ := Complex.re_le_norm _
      have h2 : (3 * w + 1).re = 3 * w.re + 1 := by simp
      simp only [R] at *; linarith
    have h3w2_lb : 3 * R ≤ ‖3 * w + 2‖ := by
      have h1 : (3 * w + 2).re ≤ ‖3 * w + 2‖ := Complex.re_le_norm _
      have h2 : (3 * w + 2).re = 3 * w.re + 2 := by simp
      simp only [R] at *; linarith
    have h3w_norm : ‖(3 : ℂ) * w‖ = 3 * ‖w‖ := by rw [norm_mul, Complex.norm_ofNat]
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, norm_mul, norm_mul, norm_mul,
        Complex.norm_ofNat, h3w_norm]
    have hsimp : 2 * ‖w‖ * ‖2 * w - 1‖ * ‖w‖ ^ 4 / (‖3 * w + 2‖ * ‖3 * w + 1‖ * (3 * ‖w‖)) ^ 2 =
        (2 / 9 : ℝ) * (‖2 * w - 1‖ * ‖w‖ ^ 3 / (‖3 * w + 2‖ ^ 2 * ‖3 * w + 1‖ ^ 2)) := by
      have hne : ‖w‖ ≠ 0 := ne_of_gt hw_pos
      have h1 : ‖3 * w + 2‖ ≠ 0 := ne_of_gt (lt_of_lt_of_le (by positivity) h3w2_lb)
      have h2 : ‖3 * w + 1‖ ≠ 0 := ne_of_gt (lt_of_lt_of_le (by positivity) h3w1_lb)
      field_simp; norm_num
    rw [hsimp]
    have hnum : ‖2 * w - 1‖ * ‖w‖ ^ 3 ≤ 2 * R * R ^ 3 :=
      mul_le_mul h2w1_ub (pow_le_pow_left₀ (norm_nonneg _) hw_ub 3) (by positivity) (by positivity)
    have hden : (3 * R) ^ 2 * (3 * R) ^ 2 ≤ ‖3 * w + 2‖ ^ 2 * ‖3 * w + 1‖ ^ 2 :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) h3w2_lb 2)
        (pow_le_pow_left₀ (by positivity) h3w1_lb 2) (by positivity) (by positivity)
    have hfrac : ‖2 * w - 1‖ * ‖w‖ ^ 3 / (‖3 * w + 2‖ ^ 2 * ‖3 * w + 1‖ ^ 2) ≤
        (2 * R * R ^ 3) / ((3 * R) ^ 2 * (3 * R) ^ 2) :=
      div_le_div₀ (by positivity) hnum (by positivity) hden
    have hconst : (2 * R * R ^ 3) / ((3 * R) ^ 2 * (3 * R) ^ 2) = 2 / 81 := by
      have : R ≠ 0 := ne_of_gt hR_pos
      field_simp; ring
    linarith
  have hG_bound : ∀ (n : ℕ) (z : ℂ), z ∈ Metric.closedBall (0 : ℂ) (1 / 12) →
      ‖G (z + (n : ℂ) + 1)‖ ≤ M1 * (1 / 4 : ℝ) ^ n := by
    intro n
    induction n with
    | zero =>
      intro z hz
      simpa using hG0 z hz
    | succ n ih =>
      intro z hz
      have h1 : z + ((n + 1 : ℕ) : ℂ) + 1 = z + (n : ℂ) + 1 + 1 := by push_cast; ring
      rw [h1, pow_succ]
      calc ‖G (z + (n : ℂ) + 1 + 1)‖ ≤ (1 / 4 : ℝ) * ‖G (z + (n : ℂ) + 1)‖ := hG_step n z hz
        _ ≤ (1 / 4 : ℝ) * (M1 * (1 / 4 : ℝ) ^ n) := mul_le_mul_of_nonneg_left (ih z hz) (by norm_num)
        _ = M1 * ((1 / 4 : ℝ) ^ n * (1 / 4 : ℝ)) := by ring
  refine ⟨hdiff, 2000 * M1, by positivity, fun n z hz => ?_⟩
  have hzn : ‖z‖ ≤ 1 / 12 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  set w : ℂ := z + (n : ℂ) + 1
  have hw_ub : ‖w‖ ≤ (n : ℝ) + 2 := by
    have h1 : ‖w‖ ≤ ‖z‖ + ‖((n : ℂ) + 1)‖ := by simpa only [w, add_assoc] using norm_add_le z ((n : ℂ) + 1)
    have h2 : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
      have : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  have hS_eq : S_C w = (2 / 9 : ℂ) * (145 * w ^ 2 - 104 * w + 18) * G w := by
    unfold S_C G; ring
  have hpoly_ub : ‖145 * w ^ 2 - 104 * w + 18‖ ≤ 300 * ((n : ℝ) + 2) ^ 2 := by
    have h1 : ‖145 * w ^ 2 - 104 * w + 18‖ ≤ ‖(145 : ℂ) * w ^ 2‖ + ‖(104 : ℂ) * w‖ + ‖(18 : ℂ)‖ := by
      calc ‖145 * w ^ 2 - 104 * w + 18‖ ≤ ‖145 * w ^ 2 - 104 * w‖ + ‖(18 : ℂ)‖ := norm_add_le _ _
        _ ≤ ‖(145 : ℂ) * w ^ 2‖ + ‖(104 : ℂ) * w‖ + ‖(18 : ℂ)‖ := by linarith [norm_sub_le ((145 : ℂ) * w ^ 2) ((104 : ℂ) * w)]
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_ofNat, Complex.norm_ofNat] at h1
    have hsq : ‖w‖ ^ 2 ≤ ((n : ℝ) + 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw_ub 2
    nlinarith
  have hpow_n : ((n : ℝ) + 2) ^ 2 * (1 / 4 : ℝ) ^ n ≤ 20 * (1 / 2 : ℝ) ^ n := by
    have h2n : ((n : ℝ) + 2) ^ 2 ≤ 20 * (2 : ℝ) ^ n := by
      clear hG_bound hG_step hG0 hM0 hG_cont hdiff hpoly_ub hS_eq hw_ub hzn hz hn0 w
      induction n with
      | zero => norm_num
      | succ n ih =>
        push_cast
        have hn1 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hpos
        · norm_num
        · have hge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpos
          have h2 : ((n : ℝ) + 1 + 2) ^ 2 ≤ 2 * ((n : ℝ) + 2) ^ 2 := by nlinarith
          rw [pow_succ (2 : ℝ) n]
          linarith
    have hpos4 : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ n := by positivity
    calc ((n : ℝ) + 2) ^ 2 * (1 / 4 : ℝ) ^ n
        ≤ (20 * (2 : ℝ) ^ n) * (1 / 4 : ℝ) ^ n := mul_le_mul_of_nonneg_right h2n hpos4
      _ = 20 * ((2 : ℝ) * (1 / 4 : ℝ)) ^ n := by rw [mul_assoc, ← mul_pow]
      _ = 20 * (1 / 2 : ℝ) ^ n := by norm_num
  rw [hS_eq, norm_mul, norm_mul]
  have h29 : ‖(2 / 9 : ℂ)‖ = 2 / 9 := by
    rw [norm_div, Complex.norm_ofNat, Complex.norm_ofNat]
  rw [h29]
  calc (2 / 9 : ℝ) * ‖145 * w ^ 2 - 104 * w + 18‖ * ‖G w‖
      ≤ (2 / 9 : ℝ) * (300 * ((n : ℝ) + 2) ^ 2) * (M1 * (1 / 4 : ℝ) ^ n) := by
        gcongr
        exact hG_bound n z hz
    _ = (200 / 3 : ℝ) * M1 * (((n : ℝ) + 2) ^ 2 * (1 / 4 : ℝ) ^ n) := by ring
    _ ≤ (200 / 3 : ℝ) * M1 * (20 * (1 / 2 : ℝ) ^ n) := by gcongr
    _ ≤ 2000 * M1 * (1 / 2 : ℝ) ^ n := by
        have : (0 : ℝ) ≤ M1 * (1 / 2 : ℝ) ^ n := by positivity
        nlinarith

/-- Uniform `O((k+1)^(-3/2))` M-test and holomorphicity for `prodTermM_C z k` on `ball 0 (1/6)` / `closedBall 0 (1/12)`. -/
lemma prodTermM_C_holomorphic_and_bound :
    (∀ k : ℕ, DifferentiableOn ℂ (fun z => prodTermM_C z k) (Metric.ball 0 (1 / 6))) ∧
    ∀ k : ℕ, ∀ z ∈ Metric.closedBall (0 : ℂ) (1 / 12),
      ‖prodTermM_C z k‖ ≤ (16 / 9 : ℝ) * ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
  constructor
  · intro k z hz
    have hnorm : ‖z‖ < 1 / 6 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hre : -1 / 6 < z.re := by linarith [(abs_lt.mp (lt_of_le_of_lt (Complex.abs_re_le_norm z) hnorm)).1]
    have hden_k : ((k : ℂ) + 1 + 3 * z) ≠ 0 := by
      intro h; have := congrArg Complex.re h
      simp at this; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hfac1 : DifferentiableAt ℂ (fun u : ℂ => 1 / ((k : ℂ) + 1 + 3 * u) ^ 2) z :=
      (differentiableAt_const _).div
        (((differentiableAt_const _).add (differentiableAt_id.const_mul 3)).pow 2)
        (pow_ne_zero 2 hden_k)
    have hfac2 : DifferentiableAt ℂ
        (fun u : ℂ => ∏ j ∈ Finset.range k, (((1 + 2 * u / ((j : ℂ) + 1)) / (1 + 3 * u / ((j : ℂ) + 1))) ^ 2)) z := by
      refine DifferentiableAt.fun_finsetProd fun j _ => ?_
      have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
      have hden_j : (1 : ℂ) + 3 * z / ((j : ℂ) + 1) ≠ 0 := by
        intro h; have h1 := congrArg Complex.re h
        have hre_div : (3 * z / ((j : ℂ) + 1)).re = 3 * z.re / ((j : ℝ) + 1) := by
          have : ((j : ℂ) + 1) = (((j : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
          rw [this, Complex.div_ofReal_re]; simp
        rw [Complex.add_re, Complex.one_re, hre_div, Complex.zero_re] at h1
        have : -(1 / 2 : ℝ) < 3 * z.re / ((j : ℝ) + 1) := by
          rw [lt_div_iff₀ (by linarith)]; nlinarith
        linarith
      have hnum_d : DifferentiableAt ℂ (fun u : ℂ => (1 : ℂ) + 2 * u / ((j : ℂ) + 1)) z :=
        (differentiableAt_const _).add ((differentiableAt_id.const_mul 2).div_const _)
      have hden_d : DifferentiableAt ℂ (fun u : ℂ => (1 : ℂ) + 3 * u / ((j : ℂ) + 1)) z :=
        (differentiableAt_const _).add ((differentiableAt_id.const_mul 3).div_const _)
      exact (hnum_d.div hden_d hden_j).pow 2
    exact (hfac1.mul hfac2).differentiableWithinAt
  · intro k z hz
    have hzn : ‖z‖ ≤ 1 / 12 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hre : -1 / 12 ≤ z.re := by linarith [re_ge_of_norm_le hzn]
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    -- Bound each factor's 4th power by `(j + 2) / (j + 1)`
    have hfac4 : ∀ j : ℕ, ‖((1 + 2 * z / ((j : ℂ) + 1)) / (1 + 3 * z / ((j : ℂ) + 1))) ^ 2‖ ^ 2 ≤
        ((j : ℝ) + 2) / ((j : ℝ) + 1) := by
      intro j
      have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
      have hden_re : (3 / 4 : ℝ) * ((j : ℝ) + 1) ≤ ((j : ℂ) + 1 + 3 * z).re := by
        simp; linarith
      have hden_lb : (3 / 4 : ℝ) * ((j : ℝ) + 1) ≤ ‖(j : ℂ) + 1 + 3 * z‖ :=
        le_trans hden_re (Complex.re_le_norm _)
      have hj_ne : ((j : ℂ) + 1) ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp at this; linarith
      have hden_ne : (j : ℂ) + 1 + 3 * z ≠ 0 :=
        norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hden_lb)
      have hden_div_ne : (1 : ℂ) + 3 * z / ((j : ℂ) + 1) ≠ 0 := by
        intro h
        apply hden_ne
        have h1 : ((j : ℂ) + 1) * ((1 : ℂ) + 3 * z / ((j : ℂ) + 1)) = (j : ℂ) + 1 + 3 * z := by
          field_simp
        rw [← h1, h, mul_zero]
      have hrew : (1 + 2 * z / ((j : ℂ) + 1)) / (1 + 3 * z / ((j : ℂ) + 1)) =
          1 - z / ((j : ℂ) + 1 + 3 * z) := by
        have hnum : (1 : ℂ) + 2 * z / ((j : ℂ) + 1) = ((j : ℂ) + 1 + 2 * z) / ((j : ℂ) + 1) := by
          rw [eq_div_iff hj_ne, add_mul, one_mul, div_mul_cancel₀ _ hj_ne]
        have hden : (1 : ℂ) + 3 * z / ((j : ℂ) + 1) = ((j : ℂ) + 1 + 3 * z) / ((j : ℂ) + 1) := by
          rw [eq_div_iff hj_ne, add_mul, one_mul, div_mul_cancel₀ _ hj_ne]
        rw [hnum, hden, div_div_div_cancel_right₀ hj_ne, one_sub_div hden_ne]
        congr 1; ring
      rw [hrew, norm_pow]
      have hstep1 : ‖1 - z / ((j : ℂ) + 1 + 3 * z)‖ ≤ 1 + 1 / (9 * ((j : ℝ) + 1)) := by
        have htri := norm_sub_le (1 : ℂ) (z / ((j : ℂ) + 1 + 3 * z))
        rw [norm_one, norm_div] at htri
        have hdiv : ‖z‖ / ‖(j : ℂ) + 1 + 3 * z‖ ≤ (1 / 12) / ((3 / 4) * ((j : ℝ) + 1)) :=
          div_le_div₀ (by norm_num) hzn (by positivity) hden_lb
        have heq : (1 / 12 : ℝ) / ((3 / 4 : ℝ) * ((j : ℝ) + 1)) = 1 / (9 * ((j : ℝ) + 1)) := by
          field_simp; ring
        linarith
      set u : ℝ := 1 / (9 * ((j : ℝ) + 1))
      have hu0 : 0 ≤ u := by positivity
      have hu9 : u ≤ 1 / 9 := by
        simp only [u]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hu2 : u ^ 2 ≤ u / 9 := by nlinarith
      have hu3 : u ^ 3 ≤ u / 81 := by nlinarith [sq_nonneg u]
      have hu4 : u ^ 4 ≤ u / 729 := by nlinarith [sq_nonneg u]
      have h4 : (1 + u) ^ 4 ≤ 1 + 9 * u := by
        have hexp : (1 + u) ^ 4 = 1 + 4 * u + 6 * u ^ 2 + 4 * u ^ 3 + u ^ 4 := by ring
        linarith
      have h9u : 1 + 9 * u = ((j : ℝ) + 2) / ((j : ℝ) + 1) := by
        simp only [u]; field_simp; ring
      have hpow : (‖1 - z / ((j : ℂ) + 1 + 3 * z)‖ ^ 2) ^ 2 ≤ (1 + u) ^ 4 := by
        rw [← pow_mul]
        exact pow_le_pow_left₀ (norm_nonneg _) hstep1 4
      linarith
    have hprod_sq : ‖∏ j ∈ Finset.range k,
        (((1 + 2 * z / ((j : ℂ) + 1)) / (1 + 3 * z / ((j : ℂ) + 1))) ^ 2)‖ ^ 2 ≤ (k : ℝ) + 1 := by
      rw [norm_prod, ← Finset.prod_pow]
      calc ∏ j ∈ Finset.range k, ‖((1 + 2 * z / ((j : ℂ) + 1)) / (1 + 3 * z / ((j : ℂ) + 1))) ^ 2‖ ^ 2
          ≤ ∏ j ∈ Finset.range k, (((j : ℝ) + 2) / ((j : ℝ) + 1)) :=
            Finset.prod_le_prod (fun _ _ => by positivity) (fun j _ => hfac4 j)
        _ = (k : ℝ) + 1 := by
            clear hfac4 hk1 hre hzn hz
            induction k with
            | zero => simp
            | succ k ih =>
              rw [Finset.prod_range_succ, ih]
              push_cast
              have : (k : ℝ) + 1 ≠ 0 := by positivity
              field_simp; ring
    have hprod_ub : ‖∏ j ∈ Finset.range k,
        (((1 + 2 * z / ((j : ℂ) + 1)) / (1 + 3 * z / ((j : ℂ) + 1))) ^ 2)‖ ≤ ((k : ℝ) + 1) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le hprod_sq
    have hden_k_lb : (3 / 4 : ℝ) * ((k : ℝ) + 1) ≤ ‖(k : ℂ) + 1 + 3 * z‖ := by
      have : (3 / 4 : ℝ) * ((k : ℝ) + 1) ≤ ((k : ℂ) + 1 + 3 * z).re := by simp; linarith [Nat.cast_nonneg (α := ℝ) k]
      exact le_trans this (Complex.re_le_norm _)
    have h1_ub : ‖(1 : ℂ) / ((k : ℂ) + 1 + 3 * z) ^ 2‖ ≤ (16 / 9 : ℝ) / ((k : ℝ) + 1) ^ 2 := by
      rw [norm_div, norm_one, norm_pow]
      have hsq : ((3 / 4 : ℝ) * ((k : ℝ) + 1)) ^ 2 ≤ ‖(k : ℂ) + 1 + 3 * z‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hden_k_lb 2
      calc 1 / ‖(k : ℂ) + 1 + 3 * z‖ ^ 2 ≤ 1 / ((3 / 4 : ℝ) * ((k : ℝ) + 1)) ^ 2 :=
            one_div_le_one_div_of_le (by positivity) hsq
        _ = (16 / 9 : ℝ) / ((k : ℝ) + 1) ^ 2 := by field_simp; ring
    unfold prodTermM_C
    rw [norm_mul]
    calc ‖(1 : ℂ) / ((k : ℂ) + 1 + 3 * z) ^ 2‖ *
          ‖∏ j ∈ Finset.range k, (((1 + 2 * z / ((j : ℂ) + 1)) / (1 + 3 * z / ((j : ℂ) + 1))) ^ 2)‖
        ≤ ((16 / 9 : ℝ) / ((k : ℝ) + 1) ^ 2) * ((k : ℝ) + 1) ^ (1 / 2 : ℝ) :=
          mul_le_mul h1_ub hprod_ub (norm_nonneg _) (by positivity)
      _ = (16 / 9 : ℝ) * (((k : ℝ) + 1) ^ (1 / 2 : ℝ) * ((k : ℝ) + 1) ^ (-(2 : ℝ))) := by
          rw [Real.rpow_neg (le_of_lt hk1), Real.rpow_two]; ring
      _ = (16 / 9 : ℝ) * ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
          rw [← Real.rpow_add hk1]; norm_num

/-- Elementary complex log Taylor remainder bound: `‖Complex.log (1 + w) - w‖ ≤ ‖w‖ ^ 2` for `‖w‖ ≤ 1 / 2`. -/
private lemma norm_complex_log_one_add_sub_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖Complex.log (1 + w) - w‖ ≤ ‖w‖ ^ 2 := by
  have hlt : ‖-w‖ < 1 := by rw [norm_neg]; linarith
  have hs := Complex.hasSum_taylorSeries_neg_log hlt
  have h1 : Complex.log (1 + w) = -(∑' n : ℕ, (-w) ^ n / (n : ℂ)) := by
    have h := hs.tsum_eq
    have heq : 1 - (-w) = 1 + w := by ring
    rw [heq] at h
    rw [h]; ring
  have hsum : Summable (fun n : ℕ => (-w) ^ n / (n : ℂ)) := hs.summable
  have hsplit : (∑' n : ℕ, (-w) ^ n / (n : ℂ)) =
      (∑ n ∈ Finset.range 2, (-w) ^ n / (n : ℂ)) + ∑' n : ℕ, (-w) ^ (n + 2) / ((n + 2 : ℕ) : ℂ) :=
    (hsum.sum_add_tsum_nat_add 2).symm
  have hfin : (∑ n ∈ Finset.range 2, (-w) ^ n / (n : ℂ)) = -w := by
    simp [Finset.sum_range_succ]
  have hdiff : Complex.log (1 + w) - w = -(∑' n : ℕ, (-w) ^ (n + 2) / ((n + 2 : ℕ) : ℂ)) := by
    rw [h1, hsplit, hfin]; ring
  rw [hdiff, norm_neg]
  have hgeom : Summable (fun n : ℕ => ‖w‖ ^ 2 / 2 * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hterm : ∀ n : ℕ, ‖(-w) ^ (n + 2) / ((n + 2 : ℕ) : ℂ)‖ ≤ ‖w‖ ^ 2 / 2 * (1 / 2 : ℝ) ^ n := by
    intro n
    rw [norm_div, norm_pow, norm_neg, Complex.norm_natCast, pow_add]
    have h2n : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 2)
    have hwn : ‖w‖ ^ n ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ (norm_nonneg _) hw n
    calc ‖w‖ ^ n * ‖w‖ ^ 2 / ((n + 2 : ℕ) : ℝ)
        ≤ ‖w‖ ^ n * ‖w‖ ^ 2 / 2 := div_le_div_of_nonneg_left (by positivity) (by norm_num) h2n
      _ ≤ (1 / 2 : ℝ) ^ n * ‖w‖ ^ 2 / 2 := by gcongr
      _ = ‖w‖ ^ 2 / 2 * (1 / 2 : ℝ) ^ n := by ring
  calc ‖∑' n : ℕ, (-w) ^ (n + 2) / ((n + 2 : ℕ) : ℂ)‖
      ≤ ∑' n : ℕ, ‖(-w) ^ (n + 2) / ((n + 2 : ℕ) : ℂ)‖ := norm_tsum_le_tsum_norm ((summable_nat_add_iff 2).mpr hsum).norm
    _ ≤ ∑' n : ℕ, ‖w‖ ^ 2 / 2 * (1 / 2 : ℝ) ^ n :=
        (((summable_nat_add_iff 2).mpr hsum).norm).tsum_le_tsum hterm hgeom
    _ = ‖w‖ ^ 2 / 2 * ∑' n : ℕ, (1 / 2 : ℝ) ^ n := tsum_mul_left
    _ = ‖w‖ ^ 2 / 2 * 2 := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    _ = ‖w‖ ^ 2 := by ring

/-- Uniform `O((j+1)^(-2))` M-test and holomorphicity for `logTerm_C z j` on `ball 0 (1/6)` / `closedBall 0 (1/12)`. -/
lemma logTerm_C_holomorphic_and_bound :
    (∀ j : ℕ, DifferentiableOn ℂ (fun z => logTerm_C z j) (Metric.ball 0 (1 / 6))) ∧
    ∀ j : ℕ, ∀ z ∈ Metric.closedBall (0 : ℂ) (1 / 12),
      ‖logTerm_C z j‖ ≤ 1 / ((j : ℝ) + 1) ^ 2 := by
  constructor
  · intro j z hz
    have hnorm : ‖z‖ < 1 / 6 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hre : -1 / 6 < z.re := by linarith [(abs_lt.mp (lt_of_le_of_lt (Complex.abs_re_le_norm z) hnorm)).1]
    have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have hslit : ∀ c : ℝ, 0 ≤ c → c ≤ 3 → (1 : ℂ) + (c : ℂ) * z / ((j : ℂ) + 1) ∈ Complex.slitPlane := by
      intro c hc0 hc3
      refine Or.inl ?_
      have hre_div : ((c : ℂ) * z / ((j : ℂ) + 1)).re = c * z.re / ((j : ℝ) + 1) := by
        have : ((j : ℂ) + 1) = (((j : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
        rw [this, Complex.div_ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [Complex.add_re, Complex.one_re, hre_div]
      have hcz : -(1 / 2 : ℝ) < c * z.re := by
        by_cases hz0 : 0 ≤ z.re <;> nlinarith
      have : -(1 / 2 : ℝ) < c * z.re / ((j : ℝ) + 1) := by
        rw [lt_div_iff₀ (by linarith)]; nlinarith
      linarith
    have hd : ∀ c : ℝ, 0 ≤ c → c ≤ 3 →
        DifferentiableAt ℂ (fun u : ℂ => Complex.log ((1 : ℂ) + (c : ℂ) * u / ((j : ℂ) + 1))) z := by
      intro c hc0 hc3
      exact (Complex.differentiableAt_log (hslit c hc0 hc3)).comp z
        ((differentiableAt_const _).add ((differentiableAt_id.const_mul (c : ℂ)).div_const _))
    have h3 : DifferentiableAt ℂ (fun u : ℂ => 2 * Complex.log (1 + 3 * u / ((j : ℂ) + 1))) z := by
      simpa using (hd 3 (by norm_num) (by norm_num)).const_mul 2
    have h1 : DifferentiableAt ℂ (fun u : ℂ => 4 * Complex.log (1 + u / ((j : ℂ) + 1))) z := by
      simpa using (hd 1 (by norm_num) (by norm_num)).const_mul 4
    have h2 : DifferentiableAt ℂ (fun u : ℂ => Complex.log (1 + 2 * u / ((j : ℂ) + 1))) z := by
      simpa using hd 2 (by norm_num) (by norm_num)
    exact ((h3.sub h1).sub h2).differentiableWithinAt
  · intro j z hz
    have hzn : ‖z‖ ≤ 1 / 12 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have hj_norm : ‖((j : ℂ) + 1)‖ = (j : ℝ) + 1 := by
      have : ((j : ℂ) + 1) = (((j : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    set w1 : ℂ := z / ((j : ℂ) + 1)
    set w2 : ℂ := 2 * z / ((j : ℂ) + 1)
    set w3 : ℂ := 3 * z / ((j : ℂ) + 1)
    have hw1 : ‖w1‖ ≤ (1 / 12 : ℝ) / ((j : ℝ) + 1) := by
      rw [norm_div, hj_norm]; exact div_le_div_of_nonneg_right hzn (by linarith)
    have hw2 : ‖w2‖ ≤ (2 / 12 : ℝ) / ((j : ℝ) + 1) := by
      rw [norm_div, norm_mul, Complex.norm_ofNat, hj_norm]
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    have hw3 : ‖w3‖ ≤ (3 / 12 : ℝ) / ((j : ℝ) + 1) := by
      rw [norm_div, norm_mul, Complex.norm_ofNat, hj_norm]
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    have hw1_half : ‖w1‖ ≤ 1 / 2 := le_trans hw1 (by rw [div_le_iff₀ (by linarith)]; linarith)
    have hw2_half : ‖w2‖ ≤ 1 / 2 := le_trans hw2 (by rw [div_le_iff₀ (by linarith)]; linarith)
    have hw3_half : ‖w3‖ ≤ 1 / 2 := le_trans hw3 (by rw [div_le_iff₀ (by linarith)]; linarith)
    have hrew : logTerm_C z j =
        2 * (Complex.log (1 + w3) - w3) - 4 * (Complex.log (1 + w1) - w1) - (Complex.log (1 + w2) - w2) := by
      unfold logTerm_C; simp only [w1, w2, w3]; ring
    rw [hrew]
    have htri : ‖2 * (Complex.log (1 + w3) - w3) - 4 * (Complex.log (1 + w1) - w1) - (Complex.log (1 + w2) - w2)‖ ≤
        2 * ‖Complex.log (1 + w3) - w3‖ + 4 * ‖Complex.log (1 + w1) - w1‖ + ‖Complex.log (1 + w2) - w2‖ := by
      calc _ ≤ ‖2 * (Complex.log (1 + w3) - w3) - 4 * (Complex.log (1 + w1) - w1)‖ + ‖Complex.log (1 + w2) - w2‖ :=
            norm_sub_le _ _
        _ ≤ ‖(2 : ℂ) * (Complex.log (1 + w3) - w3)‖ + ‖(4 : ℂ) * (Complex.log (1 + w1) - w1)‖ +
              ‖Complex.log (1 + w2) - w2‖ := by linarith [norm_sub_le ((2 : ℂ) * (Complex.log (1 + w3) - w3)) ((4 : ℂ) * (Complex.log (1 + w1) - w1))]
        _ = 2 * ‖Complex.log (1 + w3) - w3‖ + 4 * ‖Complex.log (1 + w1) - w1‖ + ‖Complex.log (1 + w2) - w2‖ := by
            rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_ofNat]
    have b1 := le_trans (norm_complex_log_one_add_sub_le hw1_half) (pow_le_pow_left₀ (norm_nonneg _) hw1 2)
    have b2 := le_trans (norm_complex_log_one_add_sub_le hw2_half) (pow_le_pow_left₀ (norm_nonneg _) hw2 2)
    have b3 := le_trans (norm_complex_log_one_add_sub_le hw3_half) (pow_le_pow_left₀ (norm_nonneg _) hw3 2)
    calc ‖2 * (Complex.log (1 + w3) - w3) - 4 * (Complex.log (1 + w1) - w1) - (Complex.log (1 + w2) - w2)‖
        ≤ 2 * ((3 / 12 : ℝ) / ((j : ℝ) + 1)) ^ 2 + 4 * ((1 / 12 : ℝ) / ((j : ℝ) + 1)) ^ 2 +
          ((2 / 12 : ℝ) / ((j : ℝ) + 1)) ^ 2 := by linarith
      _ = (26 / 144 : ℝ) * (1 / ((j : ℝ) + 1) ^ 2) := by
          simp only [div_pow]; ring
      _ ≤ 1 / ((j : ℝ) + 1) ^ 2 := by
          have : (0 : ℝ) ≤ 1 / ((j : ℝ) + 1) ^ 2 := by positivity
          nlinarith

/-! ### Part 4: Gauss log formula and `HasJet7 prefactorC C_val` -/

lemma log_prefactorC_div_two_eq_tsum {x : ℝ} (hx : |x| < 1 / 12) :
    Real.log (prefactorC x / 2) = ∑' j : ℕ, logTerm_R x j := by
  have hx_lo : -1 / 12 < x := by linarith [(abs_lt.mp hx).1]
  have hx_hi : x < 1 / 12 := (abs_lt.mp hx).2
  have hG1 : 0 < Real.Gamma (x + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hG2 : 0 < Real.Gamma (2 * x + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hG3 : 0 < Real.Gamma (3 * x + 1) := Real.Gamma_pos_of_pos (by linarith)
  -- Finite partial sum identity via `Real.Gamma_add_one`
  have hpart : ∀ N : ℕ, ∑ j ∈ Finset.range N, logTerm_R x j =
      Real.log (prefactorC x / 2) -
        Real.log ((Real.Gamma (x + (N : ℝ) + 1) / (Real.Gamma ((N : ℝ) + 1) * ((N : ℝ) + 1) ^ x)) ^ 4 *
          (Real.Gamma (2 * x + (N : ℝ) + 1) / (Real.Gamma ((N : ℝ) + 1) * ((N : ℝ) + 1) ^ (2 * x))) /
          (Real.Gamma (3 * x + (N : ℝ) + 1) / (Real.Gamma ((N : ℝ) + 1) * ((N : ℝ) + 1) ^ (3 * x))) ^ 2) := by
    intro N
    have hpow_cancel :
        (Real.Gamma (x + (N : ℝ) + 1) / (Real.Gamma ((N : ℝ) + 1) * ((N : ℝ) + 1) ^ x)) ^ 4 *
          (Real.Gamma (2 * x + (N : ℝ) + 1) / (Real.Gamma ((N : ℝ) + 1) * ((N : ℝ) + 1) ^ (2 * x))) /
          (Real.Gamma (3 * x + (N : ℝ) + 1) / (Real.Gamma ((N : ℝ) + 1) * ((N : ℝ) + 1) ^ (3 * x))) ^ 2 =
        Real.Gamma (x + (N : ℝ) + 1) ^ 4 * Real.Gamma (2 * x + (N : ℝ) + 1) /
          (Real.Gamma ((N : ℝ) + 1) ^ 3 * Real.Gamma (3 * x + (N : ℝ) + 1) ^ 2) := by
      have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hGN : Real.Gamma ((N : ℝ) + 1) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hN1)
      have hG3N : Real.Gamma (3 * x + (N : ℝ) + 1) ≠ 0 :=
        ne_of_gt (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) N]))
      set a := ((N : ℝ) + 1) ^ x
      set b := ((N : ℝ) + 1) ^ (2 * x)
      set c := ((N : ℝ) + 1) ^ (3 * x)
      have ha_ne : a ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hN1 _)
      have hb_ne : b ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hN1 _)
      have hc_ne : c ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hN1 _)
      have habc : a ^ 4 * b = c ^ 2 := by
        have hp1 : a ^ 4 = ((N : ℝ) + 1) ^ (4 * x) := by
          simp only [a]; rw [← Real.rpow_natCast (((N : ℝ) + 1) ^ x) 4, ← Real.rpow_mul (le_of_lt hN1)]; ring_nf
        have hp2 : c ^ 2 = ((N : ℝ) + 1) ^ (6 * x) := by
          simp only [c]; rw [← Real.rpow_natCast (((N : ℝ) + 1) ^ (3 * x)) 2, ← Real.rpow_mul (le_of_lt hN1)]; ring_nf
        rw [hp1, hp2]; simp only [b]; rw [← Real.rpow_add hN1]; ring_nf
      field_simp
      rw [show Real.Gamma (x + (N : ℝ) + 1) ^ 4 * a ^ 4 * Real.Gamma (x * 2 + (N : ℝ) + 1) * b =
          Real.Gamma (x + (N : ℝ) + 1) ^ 4 * (Real.Gamma (x * 2 + (N : ℝ) + 1) * (a ^ 4 * b)) by ring, habc]
      ring
    rw [hpow_cancel]
    clear hpow_cancel
    induction N with
    | zero =>
      simp only [Finset.sum_range_zero, Nat.cast_zero, zero_add, add_zero, Real.Gamma_one, one_pow, one_mul]
      have hC : prefactorC x / 2 = Real.Gamma (x + 1) ^ 4 * Real.Gamma (2 * x + 1) / Real.Gamma (3 * x + 1) ^ 2 := by
        unfold prefactorC; ring
      rw [hC, sub_self]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by linarith
      have hxN : 0 < x + (N : ℝ) + 1 := by linarith
      have h2xN : 0 < 2 * x + (N : ℝ) + 1 := by linarith
      have h3xN : 0 < 3 * x + (N : ℝ) + 1 := by linarith
      have hpos_A : 0 < Real.Gamma (x + (N : ℝ) + 1) ^ 4 * Real.Gamma (2 * x + (N : ℝ) + 1) /
          (Real.Gamma ((N : ℝ) + 1) ^ 3 * Real.Gamma (3 * x + (N : ℝ) + 1) ^ 2) :=
        div_pos (mul_pos (pow_pos (Real.Gamma_pos_of_pos hxN) 4) (Real.Gamma_pos_of_pos h2xN))
          (mul_pos (pow_pos (Real.Gamma_pos_of_pos hN1) 3) (pow_pos (Real.Gamma_pos_of_pos h3xN) 2))
      have hratio : Real.Gamma (x + ((N + 1 : ℕ) : ℝ) + 1) ^ 4 * Real.Gamma (2 * x + ((N + 1 : ℕ) : ℝ) + 1) /
            (Real.Gamma (((N + 1 : ℕ) : ℝ) + 1) ^ 3 * Real.Gamma (3 * x + ((N + 1 : ℕ) : ℝ) + 1) ^ 2) =
          (Real.Gamma (x + (N : ℝ) + 1) ^ 4 * Real.Gamma (2 * x + (N : ℝ) + 1) /
            (Real.Gamma ((N : ℝ) + 1) ^ 3 * Real.Gamma (3 * x + (N : ℝ) + 1) ^ 2)) *
          ((1 + x / ((N : ℝ) + 1)) ^ 4 * (1 + 2 * x / ((N : ℝ) + 1)) / (1 + 3 * x / ((N : ℝ) + 1)) ^ 2) := by
        have e0 : ((N + 1 : ℕ) : ℝ) + 1 = ((N : ℝ) + 1) + 1 := by push_cast; ring
        have e1 : x + ((N + 1 : ℕ) : ℝ) + 1 = (x + (N : ℝ) + 1) + 1 := by push_cast; ring
        have e2 : 2 * x + ((N + 1 : ℕ) : ℝ) + 1 = (2 * x + (N : ℝ) + 1) + 1 := by push_cast; ring
        have e3 : 3 * x + ((N + 1 : ℕ) : ℝ) + 1 = (3 * x + (N : ℝ) + 1) + 1 := by push_cast; ring
        rw [e0, e1, e2, e3,
            Real.Gamma_add_one (ne_of_gt hN1), Real.Gamma_add_one (ne_of_gt hxN),
            Real.Gamma_add_one (ne_of_gt h2xN), Real.Gamma_add_one (ne_of_gt h3xN)]
        have hGN : Real.Gamma ((N : ℝ) + 1) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hN1)
        have hG3N : Real.Gamma (3 * x + (N : ℝ) + 1) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos h3xN)
        have hN1_ne : (N : ℝ) + 1 ≠ 0 := ne_of_gt hN1
        have h3_ne : 1 + 3 * x / ((N : ℝ) + 1) ≠ 0 := by
          have : 3 * x / ((N : ℝ) + 1) > -(1 / 2 : ℝ) := by rw [gt_iff_lt, lt_div_iff₀ hN1]; nlinarith
          linarith
        field_simp; ring
      have hpos1 : 0 < 1 + x / ((N : ℝ) + 1) := by
        have : -(1 / 12 : ℝ) < x / ((N : ℝ) + 1) := by rw [lt_div_iff₀ hN1]; nlinarith
        linarith
      have hpos2 : 0 < 1 + 2 * x / ((N : ℝ) + 1) := by
        have : -(1 / 6 : ℝ) < 2 * x / ((N : ℝ) + 1) := by rw [lt_div_iff₀ hN1]; nlinarith
        linarith
      have hpos3 : 0 < 1 + 3 * x / ((N : ℝ) + 1) := by
        have : -(1 / 4 : ℝ) < 3 * x / ((N : ℝ) + 1) := by rw [lt_div_iff₀ hN1]; nlinarith
        linarith
      rw [hratio, Real.log_mul (ne_of_gt hpos_A) (ne_of_gt (div_pos (mul_pos (pow_pos hpos1 4) hpos2) (pow_pos hpos3 2))),
          Real.log_div (ne_of_gt (mul_pos (pow_pos hpos1 4) hpos2)) (ne_of_gt (pow_pos hpos3 2)),
          Real.log_mul (ne_of_gt (pow_pos hpos1 4)) (ne_of_gt hpos2),
          Real.log_pow, Real.log_pow]
      unfold logTerm_R
      push_cast; ring
  have hlim_ratio : Tendsto (fun N : ℕ =>
      (Real.Gamma (x + (N : ℝ) + 1) / (Real.Gamma ((N : ℝ) + 1) * ((N : ℝ) + 1) ^ x)) ^ 4 *
        (Real.Gamma (2 * x + (N : ℝ) + 1) / (Real.Gamma ((N : ℝ) + 1) * ((N : ℝ) + 1) ^ (2 * x))) /
        (Real.Gamma (3 * x + (N : ℝ) + 1) / (Real.Gamma ((N : ℝ) + 1) * ((N : ℝ) + 1) ^ (3 * x))) ^ 2)
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun N : ℕ => Real.Gamma (x + (N : ℝ) + 1) / (Real.Gamma ((N : ℝ) + 1) * ((N : ℝ) + 1) ^ x))
        atTop (𝓝 1) := by
      refine (tendsto_Gamma_shift_div (c := x) (by linarith) (by linarith)).congr fun N => ?_
      have e : (N : ℝ) + 1 + x = x + (N : ℝ) + 1 := by ring
      rw [e]
    have h2 : Tendsto (fun N : ℕ => Real.Gamma (2 * x + (N : ℝ) + 1) / (Real.Gamma ((N : ℝ) + 1) * ((N : ℝ) + 1) ^ (2 * x)))
        atTop (𝓝 1) := by
      refine (tendsto_Gamma_shift_div (c := 2 * x) (by linarith) (by linarith)).congr fun N => ?_
      have e : (N : ℝ) + 1 + 2 * x = 2 * x + (N : ℝ) + 1 := by ring
      rw [e]
    have h3 : Tendsto (fun N : ℕ => Real.Gamma (3 * x + (N : ℝ) + 1) / (Real.Gamma ((N : ℝ) + 1) * ((N : ℝ) + 1) ^ (3 * x)))
        atTop (𝓝 1) := by
      refine (tendsto_Gamma_shift_div (c := 3 * x) (by linarith) (by linarith)).congr fun N => ?_
      have e : (N : ℝ) + 1 + 3 * x = 3 * x + (N : ℝ) + 1 := by ring
      rw [e]
    have hcomb : Tendsto (fun N : ℕ =>
        (Real.Gamma (x + (N : ℝ) + 1) / (Real.Gamma ((N : ℝ) + 1) * ((N : ℝ) + 1) ^ x)) ^ 4 *
          (Real.Gamma (2 * x + (N : ℝ) + 1) / (Real.Gamma ((N : ℝ) + 1) * ((N : ℝ) + 1) ^ (2 * x))) /
          (Real.Gamma (3 * x + (N : ℝ) + 1) / (Real.Gamma ((N : ℝ) + 1) * ((N : ℝ) + 1) ^ (3 * x))) ^ 2)
        atTop (𝓝 ((1 ^ 4 * 1) / 1 ^ 2)) :=
      ((h1.pow 4).mul h2).div (h3.pow 2) (by norm_num)
    simpa only [one_pow, mul_one, div_one] using hcomb
  have hlim_log : Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, logTerm_R x j)
      atTop (𝓝 (Real.log (prefactorC x / 2))) := by
    have h0 := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hlim_ratio
    simp only [Real.log_one] at h0
    have hsub := (tendsto_const_nhds (x := Real.log (prefactorC x / 2))).sub h0
    simp only [sub_zero] at hsub
    exact hsub.congr fun N => (hpart N).symm
  have hs_log : Summable (fun j : ℕ => logTerm_R x j) := by
    have hbase : Summable (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 1) ^ 2) := by
      have h1 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) := Real.summable_one_div_nat_pow.mpr (by norm_num)
      exact (h1.comp_injective Nat.succ_injective).congr fun j => by simp
    refine Summable.of_norm_bounded hbase fun j => ?_
    have hC := logTerm_C_holomorphic_and_bound.2 j (x : ℂ) (by
      simp only [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact le_of_lt hx)
    rw [logTerm_C_ofReal (lt_trans hx (by norm_num)) j, Complex.norm_real] at hC
    exact hC
  exact tendsto_nhds_unique hlim_log hs_log.hasSum.tendsto_sum_nat

/-- Elementary `k`-th derivative of `(1 + c * t) ^ (-a)` at `t = 0`. -/
private lemma iteratedDeriv_one_add_mul_zpow (c : ℝ) (k : ℕ) :
    ∀ (a : ℕ), 1 ≤ a → ∀ x : ℝ, 1 + c * x ≠ 0 →
      iteratedDeriv k (fun t : ℝ => (1 + c * t) ^ (-(a : ℤ))) x =
        (-1 : ℝ) ^ k * c ^ k * (∏ i ∈ Finset.range k, ((a + i : ℕ) : ℝ)) *
          (1 + c * x) ^ (-((a + k : ℕ) : ℤ)) := by
  induction k with
  | zero =>
    intro a _ x _
    simp [iteratedDeriv_zero]
  | succ k ih =>
    intro a ha x hx
    rw [iteratedDeriv_succ]
    have hopen : IsOpen {t : ℝ | 1 + c * t ≠ 0} :=
      isOpen_ne.preimage (continuous_const.add (continuous_const.mul continuous_id))
    have hev : iteratedDeriv k (fun t : ℝ => (1 + c * t) ^ (-(a : ℤ))) =ᶠ[𝓝 x]
        (fun t => (-1 : ℝ) ^ k * c ^ k * (∏ i ∈ Finset.range k, ((a + i : ℕ) : ℝ)) *
          (1 + c * t) ^ (-((a + k : ℕ) : ℤ))) := by
      filter_upwards [hopen.mem_nhds hx] with t ht
      exact ih a ha t ht
    rw [hev.deriv_eq]
    have hd1 : HasDerivAt (fun t : ℝ => 1 + c * t) c x := by
      have h := ((hasDerivAt_id' x).const_mul c).const_add (1 : ℝ)
      simpa only [mul_one] using h
    have hdp := (hasDerivAt_zpow (-((a + k : ℕ) : ℤ)) (1 + c * x) (Or.inl hx)).comp x hd1
    have hdm := hdp.const_mul ((-1 : ℝ) ^ k * c ^ k * (∏ i ∈ Finset.range k, ((a + i : ℕ) : ℝ)))
    change deriv (fun t : ℝ => (-1 : ℝ) ^ k * c ^ k * (∏ i ∈ Finset.range k, ((a + i : ℕ) : ℝ)) *
        ((fun y : ℝ => y ^ (-((a + k : ℕ) : ℤ))) ∘ (fun t : ℝ => 1 + c * t)) t) x = _
    rw [hdm.deriv, Finset.prod_range_succ, pow_succ, pow_succ]
    have hexp : (-((a + k : ℕ) : ℤ) - 1) = -((a + (k + 1) : ℕ) : ℤ) := by omega
    rw [hexp]
    push_cast; ring

private lemma iteratedDeriv_log_one_add_mul (c : ℝ) (k : ℕ) :
    iteratedDeriv (k + 1) (fun t : ℝ => Real.log (1 + c * t)) 0 =
      (-1 : ℝ) ^ k * (k.factorial : ℝ) * c ^ (k + 1) := by
  rw [iteratedDeriv_succ']
  have hopen : IsOpen {t : ℝ | 0 < 1 + c * t} :=
    isOpen_lt continuous_const (continuous_const.add (continuous_const.mul continuous_id))
  have hev : deriv (fun t : ℝ => Real.log (1 + c * t)) =ᶠ[𝓝 (0 : ℝ)]
      (fun t => c * (1 + c * t) ^ (-(1 : ℤ))) := by
    filter_upwards [hopen.mem_nhds (by simp : (0 : ℝ) < 1 + c * 0)] with t ht
    have hd1 : HasDerivAt (fun u : ℝ => 1 + c * u) c t := by
      have h := ((hasDerivAt_id' t).const_mul c).const_add (1 : ℝ)
      simpa only [mul_one] using h
    have hd := (Real.hasDerivAt_log (ne_of_gt ht)).comp t hd1
    change deriv (Real.log ∘ fun u : ℝ => 1 + c * u) t = _
    rw [hd.deriv, zpow_neg_one]; ring
  rw [hev.iteratedDeriv_eq k, iteratedDeriv_const_mul_field]
  have hval : iteratedDeriv k (fun t : ℝ => (1 + c * t) ^ (-(1 : ℤ))) 0 =
      (-1 : ℝ) ^ k * c ^ k * (∏ i ∈ Finset.range k, ((1 + i : ℕ) : ℝ)) *
        (1 + c * 0) ^ (-((1 + k : ℕ) : ℤ)) := by
    simpa using iteratedDeriv_one_add_mul_zpow c k 1 (le_refl 1) 0 (by simp)
  rw [hval]
  have hfac : ∀ m : ℕ, (∏ i ∈ Finset.range m, ((1 + i : ℕ) : ℝ)) = (m.factorial : ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
      push_cast; ring
  rw [hfac k]
  simp only [mul_zero, add_zero, one_zpow, mul_one, pow_succ]
  ring

lemma hasJet7_log_prefactorC :
    HasJet7 (fun x => Real.log (prefactorC x / 2)) (fun r => if r ≤ 1 then 0 else logCoeff r) := by
  have hbase : Summable (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 1) ^ 2) := by
    have h1 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) := Real.summable_one_div_nat_pow.mpr (by norm_num)
    exact (h1.comp_injective Nat.succ_injective).congr fun j => by simp
  have hR2 : (2 : ℝ) * (1 / 12) = 1 / 6 := by norm_num
  have hC_sum := hasSum_iteratedDeriv_tsum_complex (R := 1 / 12) (by norm_num) hbase
    (hR2.symm ▸ logTerm_C_holomorphic_and_bound.1)
    logTerm_C_holomorphic_and_bound.2
  have hreal_sum : ∀ x : ℝ, |x| < 1 / 12 →
      (∑' j : ℕ, logTerm_C (x : ℂ) j) = ((Real.log (prefactorC x / 2) : ℝ) : ℂ) := by
    intro x hx
    rw [log_prefactorC_div_two_eq_tsum hx, Complex.ofReal_tsum]
    congr 1; ext j
    exact logTerm_C_ofReal (lt_trans hx (by norm_num)) j
  have hbridge := iteratedDeriv_real_eq_complex (R := 1 / 12) (by norm_num) hC_sum.1 hreal_sum
  refine ⟨hbridge.1, fun r hr => ?_⟩
  cases r with
  | zero =>
    simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, one_mul, Nat.zero_le, ↓reduceIte]
    unfold prefactorC; simp
  | succ k =>
    have hterm_eq : ∀ j : ℕ, iteratedDeriv (k + 1) (fun z => logTerm_C z j) 0 =
        ((iteratedDeriv (k + 1) (fun x => logTerm_R x j) 0 : ℝ) : ℂ) := by
      intro j
      have hj_b := iteratedDeriv_real_eq_complex (R := 1 / 6) (by norm_num)
        (logTerm_C_holomorphic_and_bound.1 j) (fun x hx => logTerm_C_ofReal hx j)
      simpa using hj_b.2 (k + 1) 0 (by norm_num)
    have hterm_val : ∀ j : ℕ, iteratedDeriv (k + 1) (fun x => logTerm_R x j) 0 =
        (-1 : ℝ) ^ k * (k.factorial : ℝ) *
          (2 * (3 : ℝ) ^ (k + 1) - 4 - (2 : ℝ) ^ (k + 1)) * (1 / ((j : ℝ) + 1) ^ (k + 1)) := by
      intro j
      have hcd : ∀ c : ℝ, ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fun x : ℝ => Real.log (1 + c * x)) 0 := by
        intro c
        exact (Real.contDiffAt_log.mpr (by simp : (1 : ℝ) + c * 0 ≠ 0)).comp 0
          (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id))
      have h3 : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fun x => 2 * Real.log (1 + (3 / ((j : ℝ) + 1)) * x)) 0 :=
        contDiffAt_const.mul (hcd _)
      have h1 : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fun x => 4 * Real.log (1 + (1 / ((j : ℝ) + 1)) * x)) 0 :=
        contDiffAt_const.mul (hcd _)
      have h2 : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fun x => Real.log (1 + (2 / ((j : ℝ) + 1)) * x)) 0 :=
        hcd _
      have heq_f : (fun x => logTerm_R x j) =
          (fun x => (2 * Real.log (1 + (3 / ((j : ℝ) + 1)) * x) -
            4 * Real.log (1 + (1 / ((j : ℝ) + 1)) * x)) -
            Real.log (1 + (2 / ((j : ℝ) + 1)) * x)) := by
        ext x; unfold logTerm_R; ring_nf
      rw [heq_f, iteratedDeriv_fun_sub (h3.sub h1) h2, iteratedDeriv_fun_sub h3 h1,
          iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
          iteratedDeriv_log_one_add_mul, iteratedDeriv_log_one_add_mul, iteratedDeriv_log_one_add_mul]
      rw [div_pow, div_pow, div_pow, one_pow]
      ring
    have hhs_C := hC_sum.2 (k + 1)
    have hbr0 := hbridge.2 (k + 1) 0 (by norm_num)
    simp only [Complex.ofReal_zero] at hbr0
    rw [hbr0] at hhs_C
    have hhs_R : HasSum (fun j : ℕ => iteratedDeriv (k + 1) (fun x => logTerm_R x j) 0)
        (iteratedDeriv (k + 1) (fun x => Real.log (prefactorC x / 2)) 0) := by
      rw [← Complex.hasSum_ofReal]
      simpa only [hterm_eq] using hhs_C
    cases k with
    | zero =>
      simp only [zero_add, le_refl, ↓reduceIte, mul_zero]
      have h0 : ∀ j : ℕ, iteratedDeriv 1 (fun x => logTerm_R x j) 0 = 0 := by
        intro j; rw [hterm_val j]; norm_num
      simp only [h0] at hhs_R
      exact hhs_R.unique hasSum_zero
    | succ k' =>
      have hnotle : ¬ (k' + 1 + 1 ≤ 1) := by omega
      simp only [hnotle, ↓reduceIte]
      have hs_mzv : HasSum (fun j : ℕ => 1 / ((j : ℝ) + 1) ^ (k' + 2)) (mzv [k' + 2]) := by
        have hs := summable_mzv_term (s := k' + 2) (rest := []) (by omega) trivial
        simpa only [mzv, mzvTail, mul_one] using hs.hasSum
      have hhs_mul := hs_mzv.mul_left
        ((-1 : ℝ) ^ (k' + 1) * ((k' + 1).factorial : ℝ) *
          (2 * (3 : ℝ) ^ (k' + 2) - 4 - (2 : ℝ) ^ (k' + 2)))
      have hhs_eq : (fun j : ℕ => iteratedDeriv (k' + 2) (fun x => logTerm_R x j) 0) =
          (fun j : ℕ => ((-1 : ℝ) ^ (k' + 1) * ((k' + 1).factorial : ℝ) *
            (2 * (3 : ℝ) ^ (k' + 2) - 4 - (2 : ℝ) ^ (k' + 2))) * (1 / ((j : ℝ) + 1) ^ (k' + 2))) := by
        ext j; exact hterm_val j
      rw [hhs_eq] at hhs_R
      rw [hhs_R.unique hhs_mul]
      unfold logCoeff
      have hfac2 : (k' + 1 + 1).factorial = (k' + 2) * (k' + 1).factorial := Nat.factorial_succ (k' + 1)
      rw [hfac2]
      have hne : ((k' + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hpow : (-1 : ℝ) ^ (k' + 1 + 1) = -((-1 : ℝ) ^ (k' + 1)) := by rw [pow_succ]; ring
      rw [hpow]
      push_cast
      field_simp; ring

/-- Exact 7-jet of `prefactorC x = 2 * Real.exp (Real.log (prefactorC x / 2))` via the ODE `f' = f * L'`. -/
lemma hasJet7_prefactorC : HasJet7 prefactorC C_val := by
  set L : ℝ → ℝ := fun x => Real.log (prefactorC x / 2)
  have hL := hasJet7_log_prefactorC
  have hexp_eq : prefactorC =ᶠ[𝓝 (0 : ℝ)] (fun x => 2 * Real.exp (L x)) := by
    filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Set.Ioo (-1 / 12 : ℝ) (1 / 12) by norm_num)] with x hx
    have hpos : 0 < prefactorC x / 2 := by
      unfold prefactorC
      have h1 : 0 < Real.Gamma (x + 1) := Real.Gamma_pos_of_pos (by linarith [hx.1])
      have h2 : 0 < Real.Gamma (2 * x + 1) := Real.Gamma_pos_of_pos (by linarith [hx.1])
      have h3 : 0 < Real.Gamma (3 * x + 1) := Real.Gamma_pos_of_pos (by linarith [hx.1])
      have : 0 < 2 * Real.Gamma (x + 1) ^ 4 * Real.Gamma (2 * x + 1) / Real.Gamma (3 * x + 1) ^ 2 := by positivity
      linarith
    simp only [L, Real.exp_log hpos]; ring
  have hsm : ContDiffAt ℝ (7 : WithTop ℕ∞) prefactorC 0 :=
    (contDiffAt_const.mul (Real.contDiff_exp.contDiffAt.comp 0 hL.1)).congr_of_eventuallyEq hexp_eq
  -- ODE: near `0`, `deriv prefactorC = prefactorC * deriv L`
  have hode : deriv prefactorC =ᶠ[𝓝 (0 : ℝ)] (fun x => prefactorC x * deriv L x) := by
    have hL_ev : ∀ᶠ x in 𝓝 (0 : ℝ), DifferentiableAt ℝ L x :=
      (hL.1.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 7)).eventually (by simp) |>.mono fun x hx =>
        hx.differentiableAt (by norm_num)
    filter_upwards [hexp_eq.eventuallyEq_nhds, hL_ev] with x hx_eq hLx
    rw [hx_eq.deriv_eq]
    have hd : HasDerivAt (fun t => 2 * Real.exp (L t)) (2 * (Real.exp (L x) * deriv L x)) x :=
      (hLx.hasDerivAt.exp).const_mul 2
    rw [hd.deriv, hx_eq.eq_of_nhds]
    ring
  have hstep : ∀ d ≤ 6, iteratedDeriv (d + 1) prefactorC 0 =
      ∑ i ∈ Finset.range (d + 1),
        (d.choose i : ℝ) * iteratedDeriv i prefactorC 0 * iteratedDeriv (d - i + 1) L 0 := by
    intro d hd
    rw [iteratedDeriv_succ', hode.iteratedDeriv_eq d]
    have hcf : ContDiffAt ℝ (d : WithTop ℕ∞) prefactorC 0 := hsm.of_le (by exact_mod_cast (by omega : d ≤ 7))
    have hcg : ContDiffAt ℝ (d : WithTop ℕ∞) (deriv L) 0 :=
      hL.1.derivWithin (by exact_mod_cast (by omega : d + 1 ≤ 7))
    have hmul := iteratedDeriv_mul hcf hcg
    change iteratedDeriv d (prefactorC * deriv L) 0 = _
    rw [hmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← iteratedDeriv_succ']
  have h0 : iteratedDeriv 0 prefactorC 0 = 2 := by
    simp [iteratedDeriv_zero, prefactorC]
  have hL_val : ∀ r ≤ 7, iteratedDeriv r L 0 = (r.factorial : ℝ) * (if r ≤ 1 then 0 else logCoeff r) :=
    fun r hr => hL.2 r hr
  have h1 : iteratedDeriv 1 prefactorC 0 = 0 := by
    rw [hstep 0 (by omega)]; simp [hL_val 1 (by omega)]
  have h2 : iteratedDeriv 2 prefactorC 0 = 2 * C_val 2 := by
    rw [hstep 1 (by omega)]
    simp [Finset.sum_range_succ, h0, h1, hL_val 1 (by omega), hL_val 2 (by omega), C_val]
  have h3 : iteratedDeriv 3 prefactorC 0 = 6 * C_val 3 := by
    rw [hstep 2 (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2,
      hL_val 1 (by omega), hL_val 2 (by omega), hL_val 3 (by omega), C_val]
    norm_num; ring
  have h4 : iteratedDeriv 4 prefactorC 0 = 24 * C_val 4 := by
    rw [hstep 3 (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, h3,
      hL_val 1 (by omega), hL_val 2 (by omega), hL_val 3 (by omega), hL_val 4 (by omega), C_val]
    norm_num; ring
  have h5 : iteratedDeriv 5 prefactorC 0 = 120 * C_val 5 := by
    rw [hstep 4 (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, h3, h4,
      hL_val 1 (by omega), hL_val 2 (by omega), hL_val 3 (by omega), hL_val 4 (by omega),
      hL_val 5 (by omega), C_val]
    norm_num [Nat.choose]; ring
  have h6 : iteratedDeriv 6 prefactorC 0 = 720 * C_val 6 := by
    rw [hstep 5 (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, h3, h4, h5,
      hL_val 1 (by omega), hL_val 2 (by omega), hL_val 3 (by omega), hL_val 4 (by omega),
      hL_val 5 (by omega), hL_val 6 (by omega), C_val]
    norm_num [Nat.choose]; ring
  have h7 : iteratedDeriv 7 prefactorC 0 = 5040 * C_val 7 := by
    rw [hstep 6 (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, h3, h4, h5, h6,
      hL_val 1 (by omega), hL_val 2 (by omega), hL_val 3 (by omega), hL_val 4 (by omega),
      hL_val 5 (by omega), hL_val 6 (by omega), hL_val 7 (by omega), C_val]
    norm_num [Nat.choose]; ring
  refine ⟨hsm, fun j hj => ?_⟩
  interval_cases j
  · simp [h0, C_val]
  · simp [h1, C_val]
  · rw [h2]; norm_num
  · rw [h3]; norm_num
  · rw [h4]; norm_num
  · rw [h5]; norm_num
  · rw [h6]; norm_num
  · rw [h7]; norm_num

/-! ### Part 5: Exact 7-jet of `M(x) = ∑' k, prodTermM x k` via `P_comp` and `M_comp` -/

noncomputable def evalTail (t : MZVBin) (N : ℕ) : ℝ :=
  t.sumR fun p => (p.2 : ℝ) * mzvTail p.1 N

private lemma evalTail_branch (A B : MZVBin) (N : ℕ) :
    evalTail (.branch A B) N = evalTail A N + evalTail B N := rfl

private lemma evalTail_scale (k : ℤ) (t : MZVBin) (N : ℕ) :
    evalTail (scaleBin k t) N = (k : ℝ) * evalTail t N := by
  induction t with
  | empty => simp [scaleBin, evalTail, BinTree.map, BinTree.sumR]
  | leaf p => simp only [scaleBin, evalTail, BinTree.map, BinTree.sumR]; push_cast; ring
  | branch l r ihl ihr => simp only [scaleBin, evalTail, BinTree.map, BinTree.sumR] at ihl ihr ⊢; rw [ihl, ihr]; ring

private lemma evalTail_consAll_one (m : ℕ) (t : MZVBin) :
    evalTail (consAllBin m t) 1 = 0 := by
  induction t with
  | empty => rfl
  | leaf p => simp [consAllBin, evalTail, BinTree.map, BinTree.sumR, mzvTail_one]
  | branch l r ihl ihr => simp [consAllBin, evalTail, BinTree.map, BinTree.sumR] at ihl ihr ⊢; linarith

private lemma evalTail_consAll_succ (m : ℕ) (t : MZVBin) (k : ℕ) :
    evalTail (consAllBin m t) (k + 2) =
      evalTail (consAllBin m t) (k + 1) + (1 / ((k : ℝ) + 1) ^ m) * evalTail t (k + 1) := by
  induction t with
  | empty => simp [consAllBin, evalTail, BinTree.map, BinTree.sumR]
  | leaf p =>
    simp only [consAllBin, evalTail, BinTree.map, BinTree.sumR]
    rw [mzvTail_succ_pos m p.1 (k + 1) (Nat.succ_pos k)]
    push_cast; ring
  | branch l r ihl ihr =>
    simp only [consAllBin, evalTail, BinTree.map, BinTree.sumR] at ihl ihr ⊢
    linarith

private lemma evalTail_P_comp_one (d : ℕ) (hd : d ≤ 7) :
    evalTail (P_comp d) 1 = if d = 0 then 1 else 0 := by
  interval_cases d
  · simp [P_comp, P_comp0, evalTail, BinTree.sumR, mzvTail]
  · simp [P_comp, P_comp1, evalTail_scale, evalTail_consAll_one]
  · simp [P_comp, P_comp2, evalTail_branch, evalTail_scale, evalTail_consAll_one]
  · simp [P_comp, P_comp3, evalTail_branch, evalTail_scale, evalTail_consAll_one]
  · simp [P_comp, P_comp4, evalTail_branch, evalTail_scale, evalTail_consAll_one]
  · simp [P_comp, P_comp5, evalTail_branch, evalTail_scale, evalTail_consAll_one]
  · simp [P_comp, P_comp6, evalTail_branch, evalTail_scale, evalTail_consAll_one]
  · simp [P_comp, P_comp7, evalTail_branch, evalTail_scale, evalTail_consAll_one]

private lemma evalTail_P_comp_succ (d : ℕ) (hd : d ≤ 7) (k : ℕ) :
    evalTail (P_comp d) (k + 2) =
      ∑ i ∈ Finset.range (d + 1), evalTail (P_comp i) (k + 1) * ((qCoeff (d - i) : ℝ) / ((k : ℝ) + 1) ^ (d - i)) := by
  have h0 : evalTail P_comp0 (k + 2) = evalTail P_comp0 (k + 1) := by
    simp [P_comp0, evalTail, BinTree.sumR, mzvTail]
  interval_cases d
  · simp [P_comp, h0, qCoeff]
  · simp only [P_comp, P_comp1, evalTail_scale, evalTail_consAll_succ, Finset.sum_range_succ, Finset.sum_range_zero, qCoeff]
    push_cast; ring
  · simp only [P_comp, P_comp2, evalTail_branch, evalTail_scale, evalTail_consAll_succ, Finset.sum_range_succ, Finset.sum_range_zero, qCoeff]
    push_cast; ring
  · simp only [P_comp, P_comp3, evalTail_branch, evalTail_scale, evalTail_consAll_succ, Finset.sum_range_succ, Finset.sum_range_zero, qCoeff]
    push_cast; ring
  · simp only [P_comp, P_comp4, evalTail_branch, evalTail_scale, evalTail_consAll_succ, Finset.sum_range_succ, Finset.sum_range_zero, qCoeff]
    push_cast; ring
  · simp only [P_comp, P_comp5, evalTail_branch, evalTail_scale, evalTail_consAll_succ, Finset.sum_range_succ, Finset.sum_range_zero, qCoeff]
    push_cast; ring
  · simp only [P_comp, P_comp6, evalTail_branch, evalTail_scale, evalTail_consAll_succ, Finset.sum_range_succ, Finset.sum_range_zero, qCoeff]
    push_cast; ring
  · simp only [P_comp, P_comp7, evalTail_branch, evalTail_scale, evalTail_consAll_succ, Finset.sum_range_succ, Finset.sum_range_zero, qCoeff]
    push_cast; ring

private lemma hasJet7_quad_poly (a0 a1 a2 : ℝ) :
    HasJet7 (fun u : ℝ => a0 + a1 * u + a2 * u ^ 2)
      (fun j => match j with | 0 => a0 | 1 => a1 | 2 => a2 | _ => 0) := by
  have hsm : ContDiffAt ℝ (7 : WithTop ℕ∞) (fun u : ℝ => a0 + a1 * u + a2 * u ^ 2) 0 :=
    (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).add
      (contDiffAt_const.mul (contDiffAt_id.pow 2))
  have hd1 : deriv (fun u : ℝ => a0 + a1 * u + a2 * u ^ 2) = fun u => a1 + 2 * a2 * u := by
    ext u
    have h1 : HasDerivAt (fun t : ℝ => a0 + a1 * t) a1 u := by
      have h := ((hasDerivAt_id' u).const_mul a1).const_add a0
      simpa only [mul_one] using h
    have h2 : HasDerivAt (fun t : ℝ => a2 * t ^ 2) (a2 * (2 * u)) u := by
      have h := (hasDerivAt_pow 2 u).const_mul a2
      simpa using h
    have h : HasDerivAt (fun t : ℝ => (a0 + a1 * t) + a2 * t ^ 2) (a1 + a2 * (2 * u)) u :=
      h1.add h2
    rw [h.deriv]; ring
  have hd2 : deriv (fun u : ℝ => a1 + 2 * a2 * u) = fun _ => 2 * a2 := by
    ext u
    have h : HasDerivAt (fun t : ℝ => a1 + 2 * a2 * t) (2 * a2) u := by
      have h0 := ((hasDerivAt_id' u).const_mul (2 * a2)).const_add a1
      simpa only [mul_one] using h0
    rw [h.deriv]
  refine ⟨hsm, fun j hj => ?_⟩
  interval_cases j
  · simp [iteratedDeriv_zero]
  · simp [iteratedDeriv_one, hd1]
  · rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2]; norm_num
  · rw [iteratedDeriv_succ', iteratedDeriv_succ', hd1, hd2, iteratedDeriv_const]; norm_num
  · rw [iteratedDeriv_succ', iteratedDeriv_succ', hd1, hd2, iteratedDeriv_const]; norm_num
  · rw [iteratedDeriv_succ', iteratedDeriv_succ', hd1, hd2, iteratedDeriv_const]; norm_num
  · rw [iteratedDeriv_succ', iteratedDeriv_succ', hd1, hd2, iteratedDeriv_const]; norm_num
  · rw [iteratedDeriv_succ', iteratedDeriv_succ', hd1, hd2, iteratedDeriv_const]; norm_num

private lemma hasJet7_qFactor :
    HasJet7 (fun u : ℝ => ((1 + 2 * u) / (1 + 3 * u)) ^ 2) (fun m => (qCoeff m : ℝ)) := by
  have hsm : ContDiffAt ℝ (7 : WithTop ℕ∞) (fun u : ℝ => ((1 + 2 * u) / (1 + 3 * u)) ^ 2) 0 :=
    ((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).div
      (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)) (by norm_num)).pow 2
  have hg := hasJet7_quad_poly 1 6 9
  have hfg : HasJet7 (fun u : ℝ => ((1 + 2 * u) / (1 + 3 * u)) ^ 2 * (1 + 6 * u + 9 * u ^ 2))
      (fun j => match j with | 0 => 1 | 1 => 4 | 2 => 4 | _ => 0) := by
    refine (hasJet7_quad_poly 1 4 4).congr ?_
    filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Set.Ioo (-1 / 6 : ℝ) (1 / 6) by norm_num)] with u hu
    have hne : 1 + 3 * u ≠ 0 := by linarith [hu.1]
    have hsq : 1 + 6 * u + 9 * u ^ 2 = (1 + 3 * u) ^ 2 := by ring
    rw [hsq, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hne)]; ring
  refine HasJet7.of_mul_eq hsm hg (by norm_num) hfg fun j hj => ?_
  interval_cases j <;> simp [Finset.sum_range_succ, qCoeff] <;> norm_num

private lemma hasJet7_pFactor :
    HasJet7 (fun u : ℝ => 1 / (1 + 3 * u) ^ 2) (fun r => (pCoeff r : ℝ)) := by
  have hsm : ContDiffAt ℝ (7 : WithTop ℕ∞) (fun u : ℝ => 1 / (1 + 3 * u) ^ 2) 0 :=
    contDiffAt_const.div ((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).pow 2) (by norm_num)
  have hg := hasJet7_quad_poly 1 6 9
  have hfg : HasJet7 (fun u : ℝ => (1 / (1 + 3 * u) ^ 2) * (1 + 6 * u + 9 * u ^ 2))
      (fun j => match j with | 0 => 1 | 1 => 0 | 2 => 0 | _ => 0) := by
    refine (hasJet7_quad_poly 1 0 0).congr ?_
    filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Set.Ioo (-1 / 6 : ℝ) (1 / 6) by norm_num)] with u hu
    have hne : 1 + 3 * u ≠ 0 := by linarith [hu.1]
    have hsq : 1 + 6 * u + 9 * u ^ 2 = (1 + 3 * u) ^ 2 := by ring
    rw [hsq, one_div_mul_cancel (pow_ne_zero 2 hne)]; ring
  refine HasJet7.of_mul_eq hsm hg (by norm_num) hfg fun j hj => ?_
  interval_cases j <;> simp [Finset.sum_range_succ, pCoeff] <;> norm_num

private lemma hasJet7_prodPrefix (k : ℕ) :
    HasJet7 (fun x : ℝ => ∏ j ∈ Finset.range k, (((1 + 2 * x / ((j : ℝ) + 1)) / (1 + 3 * x / ((j : ℝ) + 1))) ^ 2))
      (fun d => evalTail (P_comp d) (k + 1)) := by
  induction k with
  | zero =>
    simpa only [Finset.range_zero, Finset.prod_empty] using
      (HasJet7.const 1).congr_coeff fun d hd => (evalTail_P_comp_one d hd).symm
  | succ k ih =>
    have hfac : HasJet7 (fun x : ℝ => ((1 + 2 * x / ((k : ℝ) + 1)) / (1 + 3 * x / ((k : ℝ) + 1))) ^ 2)
        (fun m => (qCoeff m : ℝ) / ((k : ℝ) + 1) ^ m) := by
      have h := hasJet7_qFactor.comp_const_mul (1 / ((k : ℝ) + 1))
      have heq : (fun x : ℝ => ((1 + 2 * (1 / ((k : ℝ) + 1) * x)) / (1 + 3 * (1 / ((k : ℝ) + 1) * x))) ^ 2) =
          (fun x : ℝ => ((1 + 2 * x / ((k : ℝ) + 1)) / (1 + 3 * x / ((k : ℝ) + 1))) ^ 2) := by
        ext x; ring_nf
      rw [heq] at h
      exact h.congr_coeff fun m _ => by rw [one_div_pow]; ring
    have hmul := ih.mul hfac
    have hprod_eq : (fun x : ℝ => ∏ j ∈ Finset.range (k + 1),
        (((1 + 2 * x / ((j : ℝ) + 1)) / (1 + 3 * x / ((j : ℝ) + 1))) ^ 2)) =
        (fun x : ℝ => (∏ j ∈ Finset.range k, (((1 + 2 * x / ((j : ℝ) + 1)) / (1 + 3 * x / ((j : ℝ) + 1))) ^ 2)) *
          (((1 + 2 * x / ((k : ℝ) + 1)) / (1 + 3 * x / ((k : ℝ) + 1))) ^ 2)) := by
      ext x; rw [Finset.prod_range_succ]
    rw [hprod_eq]
    exact hmul.congr_coeff fun d hd => (evalTail_P_comp_succ d hd k).symm

private lemma hasJet7_prodTermM (k : ℕ) :
    HasJet7 (fun x : ℝ => prodTermM x k)
      (fun d => ∑ r ∈ Finset.range (d + 1),
        ((pCoeff r : ℝ) / ((k : ℝ) + 1) ^ (r + 2)) * evalTail (P_comp (d - r)) (k + 1)) := by
  have hp : HasJet7 (fun x : ℝ => 1 / ((k : ℝ) + 1 + 3 * x) ^ 2)
      (fun r => (pCoeff r : ℝ) / ((k : ℝ) + 1) ^ (r + 2)) := by
    have h1 := (hasJet7_pFactor.comp_const_mul (1 / ((k : ℝ) + 1))).const_mul (1 / ((k : ℝ) + 1) ^ 2)
    have heq : (fun x : ℝ => 1 / ((k : ℝ) + 1) ^ 2 * (1 / (1 + 3 * (1 / ((k : ℝ) + 1) * x)) ^ 2)) =
        (fun x : ℝ => 1 / ((k : ℝ) + 1 + 3 * x) ^ 2) := by
      ext x
      have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
      have e : 1 + 3 * (1 / ((k : ℝ) + 1) * x) = ((k : ℝ) + 1 + 3 * x) / ((k : ℝ) + 1) := by
        field_simp
      rw [e]; field_simp
    rw [heq] at h1
    exact h1.congr_coeff fun r _ => by rw [one_div_pow, pow_add]; field_simp
  have hmul := hp.mul (hasJet7_prodPrefix k)
  have hprod_eq : (fun x : ℝ => 1 / ((k : ℝ) + 1 + 3 * x) ^ 2 *
      ∏ j ∈ Finset.range k, ((1 + 2 * x / ((j : ℝ) + 1)) / (1 + 3 * x / ((j : ℝ) + 1))) ^ 2) =
      (fun x : ℝ => prodTermM x k) := by
    ext x; unfold prodTermM; rw [← Finset.prod_pow]
  rwa [hprod_eq] at hmul

private lemma hasSum_evalTail_consAll (s : ℕ) (hs : 2 ≤ s) (t : MZVBin)
    (ht : t.Forall (fun p => ValidComp p.1)) :
    HasSum (fun k : ℕ => (1 / ((k : ℝ) + 1) ^ s) * evalTail t (k + 1))
      (evalBin (consAllBin s t)) := by
  induction t with
  | empty =>
    simp [consAllBin, evalTail, evalBin, BinTree.map, BinTree.sumR]
  | leaf p =>
    rcases p with ⟨c, v⟩
    have hc : ValidComp c := ht
    have hhs : HasSum (fun k : ℕ => (1 / ((k : ℝ) + 1) ^ s) * mzvTail c (k + 1)) (mzv (s :: c)) :=
      (summable_mzv_term hs hc).hasSum
    have hmul := hhs.mul_left (v : ℝ)
    simp only [consAllBin, evalTail, evalBin, BinTree.map, BinTree.sumR]
    refine hmul.congr_fun fun k => by ring
  | branch l r ihl ihr =>
    have h := (ihl ht.1).add (ihr ht.2)
    simp only [consAllBin, evalTail, evalBin, BinTree.map, BinTree.sumR] at h ⊢
    refine h.congr_fun fun k => by ring

private lemma hasSum_M_term (d r : ℕ) :
    HasSum (fun k : ℕ => ((pCoeff r : ℝ) / ((k : ℝ) + 1) ^ (r + 2)) * evalTail (P_comp (d - r)) (k + 1))
      (evalBin (M_term d r)) := by
  have h := (hasSum_evalTail_consAll (r + 2) (by omega) (P_comp (d - r)) (P_comp_valid (d - r))).mul_left (pCoeff r : ℝ)
  rw [← evalBin_scale] at h
  refine h.congr_fun fun k => by ring

lemma hasJet7_M : HasJet7 (fun x : ℝ => ∑' k : ℕ, prodTermM x k) (fun d => evalBin (M_comp d)) := by
  have hbase : Summable (fun k : ℕ => (16 / 9 : ℝ) * ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ))) := by
    have h1 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ (3 / 2 : ℝ)) :=
      Real.summable_one_div_nat_rpow.mpr (by norm_num)
    exact ((h1.comp_injective Nat.succ_injective).congr fun k => by
      simp only [Function.comp_apply, Nat.cast_succ, one_div,
        Real.rpow_neg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]).mul_left (16 / 9 : ℝ)
  have hR2 : (2 : ℝ) * (1 / 12) = 1 / 6 := by norm_num
  have hC_sum := hasSum_iteratedDeriv_tsum_complex (R := 1 / 12) (by norm_num) hbase
    (hR2.symm ▸ prodTermM_C_holomorphic_and_bound.1)
    prodTermM_C_holomorphic_and_bound.2
  have hreal_sum : ∀ x : ℝ, |x| < 1 / 12 →
      (∑' k : ℕ, prodTermM_C (x : ℂ) k) = ((∑' k : ℕ, prodTermM x k : ℝ) : ℂ) := by
    intro x _
    rw [Complex.ofReal_tsum]
    congr 1; ext k; exact prodTermM_C_ofReal x k
  have hbridge := iteratedDeriv_real_eq_complex (R := 1 / 12) (by norm_num) hC_sum.1 hreal_sum
  refine ⟨hbridge.1, fun d hd => ?_⟩
  have hterm_eq : ∀ k : ℕ, iteratedDeriv d (fun z => prodTermM_C z k) 0 =
      ((iteratedDeriv d (fun x => prodTermM x k) 0 : ℝ) : ℂ) := by
    intro k
    have hk_b := iteratedDeriv_real_eq_complex (R := 1 / 6) (by norm_num)
      (prodTermM_C_holomorphic_and_bound.1 k) (fun x _ => prodTermM_C_ofReal x k)
    simpa using hk_b.2 d 0 (by norm_num)
  have hhs_C := hC_sum.2 d
  have hbr0 := hbridge.2 d 0 (by norm_num)
  simp only [Complex.ofReal_zero] at hbr0
  rw [hbr0] at hhs_C
  have hhs_R : HasSum (fun k : ℕ => iteratedDeriv d (fun x => prodTermM x k) 0)
      (iteratedDeriv d (fun x => ∑' k, prodTermM x k) 0) := by
    rw [← Complex.hasSum_ofReal]
    simpa only [hterm_eq] using hhs_C
  have hhs_sum : HasSum (fun k : ℕ =>
      ∑ r ∈ Finset.range (d + 1), ((pCoeff r : ℝ) / ((k : ℝ) + 1) ^ (r + 2)) * evalTail (P_comp (d - r)) (k + 1))
      (∑ r ∈ Finset.range (d + 1), evalBin (M_term d r)) :=
    hasSum_sum fun r _ => hasSum_M_term d r
  have hhs_fac := hhs_sum.mul_left (d.factorial : ℝ)
  have hfun_eq : (fun k : ℕ => iteratedDeriv d (fun x => prodTermM x k) 0) =
      (fun k : ℕ => (d.factorial : ℝ) * ∑ r ∈ Finset.range (d + 1),
        ((pCoeff r : ℝ) / ((k : ℝ) + 1) ^ (r + 2)) * evalTail (P_comp (d - r)) (k + 1)) := by
    ext k; exact (hasJet7_prodTermM k).2 d hd
  rw [hfun_eq] at hhs_R
  have hM_eq : ∑ r ∈ Finset.range (d + 1), evalBin (M_term d r) = evalBin (M_comp d) := by
    interval_cases d <;> simp [M_comp, evalBin_branch, Finset.sum_range_succ] <;> ring
  rw [hM_eq] at hhs_fac
  exact hhs_R.unique hhs_fac

/-! ### Part 6: Master analytic theorem `hasSum_iteratedDeriv_S_eq_CM_val` -/

/-- Main analytic theorem: for every `j ≤ 7`,
`HasSum (fun k : ℕ => iteratedDeriv j OMA.S_mo_508845.S ((k : ℝ) + 1)) (CM_val j)`. -/
theorem hasSum_iteratedDeriv_S_eq_CM_val (j : ℕ) (hj : j ≤ 7) :
    HasSum (fun k : ℕ => iteratedDeriv j OMA.S_mo_508845.S ((k : ℝ) + 1)) (CM_val j) := by
  rcases S_C_holomorphic_and_bound with ⟨hS_diff, CS, _, hS_bound⟩
  have hgeom : Summable (fun n : ℕ => CS * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left CS
  have hR2 : (2 : ℝ) * (1 / 12) = 1 / 6 := by norm_num
  have hC_sum := hasSum_iteratedDeriv_tsum_complex (R := 1 / 12) (by norm_num) hgeom
    (hR2.symm ▸ hS_diff) hS_bound
  have hreal_sum : ∀ x : ℝ, |x| < 1 / 12 →
      (∑' n : ℕ, S_C ((x : ℂ) + (n : ℂ) + 1)) =
        ((∑' n : ℕ, OMA.S_mo_508845.S (x + (n : ℝ) + 1) : ℝ) : ℂ) := by
    intro x _
    rw [Complex.ofReal_tsum]
    congr 1; ext n
    have : (x : ℂ) + (n : ℂ) + 1 = ((x + (n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, S_C_ofReal]
  have hbridge := iteratedDeriv_real_eq_complex (R := 1 / 12) (by norm_num) hC_sum.1 hreal_sum
  have hterm_eq : ∀ n : ℕ, iteratedDeriv j (fun z => S_C (z + (n : ℂ) + 1)) 0 =
      ((iteratedDeriv j (fun x => OMA.S_mo_508845.S (x + (n : ℝ) + 1)) 0 : ℝ) : ℂ) := by
    intro n
    have hn_b := iteratedDeriv_real_eq_complex (R := 1 / 6) (by norm_num) (hS_diff n) fun x _ => by
      have : (x : ℂ) + (n : ℂ) + 1 = ((x + (n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, S_C_ofReal]
    simpa using hn_b.2 j 0 (by norm_num)
  have hhs_C := hC_sum.2 j
  have hbr0 := hbridge.2 j 0 (by norm_num)
  simp only [Complex.ofReal_zero] at hbr0
  rw [hbr0] at hhs_C
  have hhs_R : HasSum (fun n : ℕ => iteratedDeriv j (fun x => OMA.S_mo_508845.S (x + (n : ℝ) + 1)) 0)
      (iteratedDeriv j (fun x => ∑' n : ℕ, OMA.S_mo_508845.S (x + (n : ℝ) + 1)) 0) := by
    rw [← Complex.hasSum_ofReal]
    simpa only [hterm_eq] using hhs_C
  -- Shift `iteratedDeriv j (fun x => S (x + n + 1)) 0 = iteratedDeriv j S (n + 1)`
  have hshift : (fun n : ℕ => iteratedDeriv j (fun x => OMA.S_mo_508845.S (x + (n : ℝ) + 1)) 0) =
      (fun n : ℕ => iteratedDeriv j OMA.S_mo_508845.S ((n : ℝ) + 1)) := by
    ext n
    have h1 : (fun x : ℝ => OMA.S_mo_508845.S (x + (n : ℝ) + 1)) =
        (fun x : ℝ => OMA.S_mo_508845.S (x + ((n : ℝ) + 1))) := by ext x; ring_nf
    rw [h1, iteratedDeriv_comp_add_const]; simp
  rw [hshift] at hhs_R
  -- On `(-1/12, 1/12)`, `∑' n, S (x + n + 1) = prefactorC x * ∑' k, prodTermM x k` by WZ!
  have hwz_ev : (fun x : ℝ => ∑' n : ℕ, OMA.S_mo_508845.S (x + (n : ℝ) + 1)) =ᶠ[𝓝 (0 : ℝ)]
      (fun x : ℝ => prefactorC x * ∑' k : ℕ, prodTermM x k) := by
    filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Set.Ioo (-1 / 12 : ℝ) (1 / 12) by norm_num)] with x hx
    exact (hasSum_S_eq_prefactorC_mul_tsum x (by linarith [hx.1])).tsum_eq
  rw [hwz_ev.iteratedDeriv_eq j] at hhs_R
  have hprod_jet := hasJet7_prefactorC.mul hasJet7_M
  rw [hprod_jet.2 j hj] at hhs_R
  exact hhs_R


/-! ## Section 5: Main Theorem Assembly -/


theorem mo_508845_main :
    HasSum (fun k : ℕ => iteratedDeriv 1 OMA.S_mo_508845.S ((k : ℝ) + 1)) (-16 * OMA.S_mo_508845.ζ 3) ∧
    HasSum (fun k : ℕ => iteratedDeriv 2 OMA.S_mo_508845.S ((k : ℝ) + 1)) (107 * OMA.S_mo_508845.ζ 4) ∧
    HasSum (fun k : ℕ => iteratedDeriv 3 OMA.S_mo_508845.S ((k : ℝ) + 1))
      (20 * (4 * Real.pi ^ 2 * OMA.S_mo_508845.ζ 3 - 81 * OMA.S_mo_508845.ζ 5)) ∧
    HasSum (fun k : ℕ => iteratedDeriv 4 OMA.S_mo_508845.S ((k : ℝ) + 1))
      (21 * (415 * OMA.S_mo_508845.ζ 6 - 128 * OMA.S_mo_508845.ζ 3 ^ 2)) ∧
    HasSum (fun k : ℕ => (1 / 30 : ℝ) * iteratedDeriv 5 OMA.S_mo_508845.S ((k : ℝ) + 1))
      (5400 * OMA.S_mo_508845.ζ 2 * OMA.S_mo_508845.ζ 5 + 272 * OMA.S_mo_508845.ζ 3 * OMA.S_mo_508845.ζ 4 -
        10761 * OMA.S_mo_508845.ζ 7) ∧
    HasSum (fun k : ℕ => (2 / 15 : ℝ) * iteratedDeriv 6 OMA.S_mo_508845.S ((k : ℝ) + 1))
      (90665 * OMA.S_mo_508845.ζ 8 - 138240 * OMA.S_mo_508845.ζ 3 * OMA.S_mo_508845.ζ 5 +
        44928 * OMA.S_mo_508845.ζ53 + 53760 * OMA.S_mo_508845.ζ 2 * OMA.S_mo_508845.ζ 3 ^ 2) ∧
    HasSum (fun k : ℕ => (1 / 420 : ℝ) * iteratedDeriv 7 OMA.S_mo_508845.S ((k : ℝ) + 1))
      (161415 * OMA.S_mo_508845.ζ 2 * OMA.S_mo_508845.ζ 7 + 2340 * OMA.S_mo_508845.ζ 3 * OMA.S_mo_508845.ζ 6 +
        13770 * OMA.S_mo_508845.ζ 4 * OMA.S_mo_508845.ζ 5 - 6272 * OMA.S_mo_508845.ζ 3 ^ 3 -
        284755 * OMA.S_mo_508845.ζ 9) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [mzv_id1] using hasSum_iteratedDeriv_S_eq_CM_val 1 (by omega)
  · simpa only [mzv_id2] using hasSum_iteratedDeriv_S_eq_CM_val 2 (by omega)
  · simpa only [mzv_id3] using hasSum_iteratedDeriv_S_eq_CM_val 3 (by omega)
  · simpa only [mzv_id4] using hasSum_iteratedDeriv_S_eq_CM_val 4 (by omega)
  · simpa only [mzv_id5] using (hasSum_iteratedDeriv_S_eq_CM_val 5 (by omega)).mul_left (1 / 30 : ℝ)
  · simpa only [mzv_id6] using (hasSum_iteratedDeriv_S_eq_CM_val 6 (by omega)).mul_left (2 / 15 : ℝ)
  · simpa only [mzv_id7] using (hasSum_iteratedDeriv_S_eq_CM_val 7 (by omega)).mul_left (1 / 420 : ℝ)


end MO508845

theorem OMA.solution : type_of% @OMA.S_mo_508845.main :=
  MO508845.mo_508845_main
