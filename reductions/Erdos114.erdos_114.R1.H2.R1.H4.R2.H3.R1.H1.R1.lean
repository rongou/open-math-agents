import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1
import Mathlib

/-!
# Reduction of Small-Degree Circle-to-Line Transfer (`5 ≤ n ≤ 7`)

Splits `OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1.H1` following Zhang (arXiv:2611.12830,
Proposition `prop:small-circle-transfer`) into four self-contained leaves:

* `H1`: Existence of a centered global maximizer with all critical values on the unit circle.
* `H2`: Short-arc curvature transfer (`0 < δ ≤ δ₀(n)` with `δ₀ = 1/72, 1/107, 1/151`).
* `H3`: Stationary two-coefficient circle-to-line mass bound for a centered global maximizer
  with `δ₀(n) < δ ≤ 1`.
* `H4`: Finiteness of `lemniscateLength (X^n - 1)` and explicit Gamma/Beta gap bounds
  `U_n - L_0(n) < 7101/10000, 7187/10000, 7239/10000` for `n = 5, 6, 7`.

The `main` theorem dispatches the 5 / 10 / 10 closed diameter intervals covering `[δ₀(n), 1]`.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1

open Polynomial MeasureTheory Set Finset
open scoped ENNReal

private lemma rpow_inv_ge_of_pow_le {n : ℕ} (hn : 0 < n) {r δ : ℝ}
    (hr : 0 ≤ r) (hδ : 0 ≤ δ) (hpow : r ^ n ≤ δ) : r ≤ δ ^ (1 / (n : ℝ)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  apply le_of_pow_le_pow_left₀ hn.ne' (Real.rpow_nonneg hδ _)
  rw [← Real.rpow_natCast (δ ^ (1 / (n : ℝ))) n, ← Real.rpow_mul hδ,
    one_div_mul_cancel hn0, Real.rpow_one]
  exact hpow

private lemma gain_cell_lower {n : ℕ} (hn : 0 < n)
    {b κ W H LJ G lo hi r c_lo c_hi g_hi δ : ℝ}
    (hb : 0 < b) (hκ : 0 ≤ κ) (hW : 0 ≤ W) (hLJ : 0 ≤ LJ)
    (hlo0 : 0 ≤ lo) (hδlo : lo ≤ δ) (hδhi : δ ≤ hi) (hhi_edge : hi ≤ 173 / 200)
    (hr0 : 0 ≤ r) (hrpow : r ^ n ≤ lo)
    (hcl0 : 0 ≤ c_lo) (hcl : c_lo ^ 2 ≤ 1 - hi ^ 2)
    (hch0 : 0 ≤ c_hi) (hch : 1 - lo ^ 2 ≤ c_hi ^ 2)
    (hg0 : 0 < g_hi) (hg : 1 ≤ g_hi ^ 2 * (2 * (1 + c_lo)))
    (hneg_tb : 0 ≤ -(b ^ 2 * (b - 1) * (b + 3) / 4))
    (hKH : 0 ≤ b * ((n - 1 : ℝ) / (2 * n) + 8 * κ / 3) + b * (b + 1) / 2 * H)
    (hnum : G ≤ 2 * (314159 / 100000 : ℝ) *
      (W * (max 0 (b * c_lo - κ * g_hi * hi)) ^ 2 +
        (max 0 (-(b ^ 2 * (b - 1) * (b + 3) / 4) * (c_lo ^ 2 - 2 * κ * g_hi * hi * c_hi / b) -
          hi ^ 2 * (b * ((n - 1 : ℝ) / (2 * n) + 8 * κ / 3) + b * (b + 1) / 2 * H))) ^ 2) +
      LJ * r) :
    G ≤ (if δ ≤ 173 / 200 then
      let c : ℝ := Real.sqrt (1 - δ ^ 2)
      let g : ℝ := 1 / Real.sqrt (2 * (1 + c))
      2 * Real.pi * (W * (max 0 (b * c - κ * g * δ)) ^ 2 +
        (max 0 (-(b ^ 2 * (b - 1) * (b + 3) / 4) * (c ^ 2 - 2 * κ * g * δ * c / b) -
          δ ^ 2 * (b * ((n - 1 : ℝ) / (2 * n) + 8 * κ / 3) + b * (b + 1) / 2 * H))) ^ 2)
    else 0) + LJ * δ ^ (1 / (n : ℝ)) := by
  have hδ0 : 0 ≤ δ := hlo0.trans hδlo
  have hδedge : δ ≤ 173 / 200 := hδhi.trans hhi_edge
  rw [if_pos hδedge]
  dsimp only
  set c : ℝ := Real.sqrt (1 - δ ^ 2)
  set g : ℝ := 1 / Real.sqrt (2 * (1 + c))
  have hc_ge : c_lo ≤ c := by
    apply Real.le_sqrt_of_sq_le
    have hsq : δ ^ 2 ≤ hi ^ 2 := pow_le_pow_left₀ hδ0 hδhi 2
    linarith
  have hc_le : c ≤ c_hi := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨hch0, ?_⟩
    have hsq : lo ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ hlo0 hδlo 2
    linarith
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have h2c : 0 < 2 * (1 + c) := by linarith
  have hsqrt_pos : 0 < Real.sqrt (2 * (1 + c)) := Real.sqrt_pos.mpr h2c
  have hg_pos : 0 < g := div_pos one_pos hsqrt_pos
  have hg_le : g ≤ g_hi := by
    rw [show g = 1 / Real.sqrt (2 * (1 + c)) from rfl, div_le_iff₀ hsqrt_pos]
    have h1 : 1 ≤ g_hi * Real.sqrt (2 * (1 + c)) := by
      apply le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity)
      rw [one_pow, mul_pow, Real.sq_sqrt h2c.le]
      have : 2 * (1 + c_lo) ≤ 2 * (1 + c) := by linarith
      nlinarith [sq_nonneg g_hi]
    linarith
  have hgd : g * δ ≤ g_hi * hi := mul_le_mul hg_le hδhi hδ0 hg0.le
  have hd1_le : max 0 (b * c_lo - κ * g_hi * hi) ≤ max 0 (b * c - κ * g * δ) := by
    apply max_le_max_left
    have h1 : b * c_lo ≤ b * c := mul_le_mul_of_nonneg_left hc_ge hb.le
    have h2 : κ * g * δ ≤ κ * g_hi * hi := by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left hgd hκ
    linarith
  have hc2_ge : c_lo ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ hcl0 hc_ge 2
  have hgdc_le : g * δ * c ≤ g_hi * hi * c_hi :=
    mul_le_mul hgd hc_le hc0 (mul_nonneg hg0.le (hlo0.trans (hδlo.trans hδhi)))
  have hfrac_le : 2 * κ * g * δ * c / b ≤ 2 * κ * g_hi * hi * c_hi / b := by
    apply div_le_div_of_nonneg_right _ hb.le
    have : 2 * κ * (g * δ * c) ≤ 2 * κ * (g_hi * hi * c_hi) :=
      mul_le_mul_of_nonneg_left hgdc_le (by linarith)
    linarith
  have hterm1 : -(b ^ 2 * (b - 1) * (b + 3) / 4) * (c_lo ^ 2 - 2 * κ * g_hi * hi * c_hi / b) ≤
      -(b ^ 2 * (b - 1) * (b + 3) / 4) * (c ^ 2 - 2 * κ * g * δ * c / b) :=
    mul_le_mul_of_nonneg_left (by linarith) hneg_tb
  have hterm2 : δ ^ 2 * (b * ((n - 1 : ℝ) / (2 * n) + 8 * κ / 3) + b * (b + 1) / 2 * H) ≤
      hi ^ 2 * (b * ((n - 1 : ℝ) / (2 * n) + 8 * κ / 3) + b * (b + 1) / 2 * H) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ0 hδhi 2) hKH
  have hd2_le :
      max 0 (-(b ^ 2 * (b - 1) * (b + 3) / 4) * (c_lo ^ 2 - 2 * κ * g_hi * hi * c_hi / b) -
        hi ^ 2 * (b * ((n - 1 : ℝ) / (2 * n) + 8 * κ / 3) + b * (b + 1) / 2 * H)) ≤
      max 0 (-(b ^ 2 * (b - 1) * (b + 3) / 4) * (c ^ 2 - 2 * κ * g * δ * c / b) -
        δ ^ 2 * (b * ((n - 1 : ℝ) / (2 * n) + 8 * κ / 3) + b * (b + 1) / 2 * H)) := by
    apply max_le_max_left; linarith
  have hsq1 : (max 0 (b * c_lo - κ * g_hi * hi)) ^ 2 ≤ (max 0 (b * c - κ * g * δ)) ^ 2 :=
    pow_le_pow_left₀ (le_max_left _ _) hd1_le 2
  have hsq2 :
      (max 0 (-(b ^ 2 * (b - 1) * (b + 3) / 4) * (c_lo ^ 2 - 2 * κ * g_hi * hi * c_hi / b) -
        hi ^ 2 * (b * ((n - 1 : ℝ) / (2 * n) + 8 * κ / 3) + b * (b + 1) / 2 * H))) ^ 2 ≤
      (max 0 (-(b ^ 2 * (b - 1) * (b + 3) / 4) * (c ^ 2 - 2 * κ * g * δ * c / b) -
        δ ^ 2 * (b * ((n - 1 : ℝ) / (2 * n) + 8 * κ / 3) + b * (b + 1) / 2 * H))) ^ 2 :=
    pow_le_pow_left₀ (le_max_left _ _) hd2_le 2
  have hpi : (314159 / 100000 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d6]
  have hbr_nonneg : 0 ≤ W * (max 0 (b * c_lo - κ * g_hi * hi)) ^ 2 +
      (max 0 (-(b ^ 2 * (b - 1) * (b + 3) / 4) * (c_lo ^ 2 - 2 * κ * g_hi * hi * c_hi / b) -
        hi ^ 2 * (b * ((n - 1 : ℝ) / (2 * n) + 8 * κ / 3) + b * (b + 1) / 2 * H))) ^ 2 := by
    positivity
  have hbr_le :
      W * (max 0 (b * c_lo - κ * g_hi * hi)) ^ 2 +
        (max 0 (-(b ^ 2 * (b - 1) * (b + 3) / 4) * (c_lo ^ 2 - 2 * κ * g_hi * hi * c_hi / b) -
          hi ^ 2 * (b * ((n - 1 : ℝ) / (2 * n) + 8 * κ / 3) + b * (b + 1) / 2 * H))) ^ 2 ≤
      W * (max 0 (b * c - κ * g * δ)) ^ 2 +
        (max 0 (-(b ^ 2 * (b - 1) * (b + 3) / 4) * (c ^ 2 - 2 * κ * g * δ * c / b) -
          δ ^ 2 * (b * ((n - 1 : ℝ) / (2 * n) + 8 * κ / 3) + b * (b + 1) / 2 * H))) ^ 2 :=
    add_le_add (mul_le_mul_of_nonneg_left hsq1 hW) hsq2
  have hgain_le :
      2 * (314159 / 100000 : ℝ) * (W * (max 0 (b * c_lo - κ * g_hi * hi)) ^ 2 +
        (max 0 (-(b ^ 2 * (b - 1) * (b + 3) / 4) * (c_lo ^ 2 - 2 * κ * g_hi * hi * c_hi / b) -
          hi ^ 2 * (b * ((n - 1 : ℝ) / (2 * n) + 8 * κ / 3) + b * (b + 1) / 2 * H))) ^ 2) ≤
      2 * Real.pi * (W * (max 0 (b * c - κ * g * δ)) ^ 2 +
        (max 0 (-(b ^ 2 * (b - 1) * (b + 3) / 4) * (c ^ 2 - 2 * κ * g * δ * c / b) -
          δ ^ 2 * (b * ((n - 1 : ℝ) / (2 * n) + 8 * κ / 3) + b * (b + 1) / 2 * H))) ^ 2) :=
    mul_le_mul (by linarith) hbr_le hbr_nonneg (by positivity)
  have hr_le : r ≤ δ ^ (1 / (n : ℝ)) := rpow_inv_ge_of_pow_le hn hr0 hδ0 (hrpow.trans hδlo)
  have hline_le : LJ * r ≤ LJ * δ ^ (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left hr_le hLJ
  linarith

private lemma tail_cell_lower {n : ℕ} (hn : 0 < n) {LJ G r δ : ℝ}
    (hLJ : 0 ≤ LJ) (hr0 : 0 ≤ r) (hδ : (173 / 200 : ℝ) ≤ δ) (hrpow : r ^ n ≤ 173 / 200)
    (hnum : G ≤ LJ * r) (extra : ℝ) (hextra : 0 ≤ extra) :
    G ≤ extra + LJ * δ ^ (1 / (n : ℝ)) := by
  have hδ0 : 0 ≤ δ := by linarith
  have hr_le : r ≤ δ ^ (1 / (n : ℝ)) := rpow_inv_ge_of_pow_le hn hr0 hδ0 (hrpow.trans hδ)
  have hline_le : LJ * r ≤ LJ * δ ^ (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left hr_le hLJ
  linarith

private lemma cover_n5 {δ : ℝ} (hlo : (1 / 72 : ℝ) < δ) (hhi : δ ≤ 1) :
    (7101 / 10000 : ℝ) ≤
      (if δ ≤ 173 / 200 then
        let b : ℝ := (1 - 1 / (5 : ℝ)) / 2
        let κ : ℝ := 9 / 50
        let W : ℝ := 318 / 1000
        let H : ℝ := 1088 / 1000
        let c : ℝ := Real.sqrt (1 - δ ^ 2)
        let g : ℝ := 1 / Real.sqrt (2 * (1 + c))
        2 * Real.pi * (W * (max 0 (b * c - κ * g * δ)) ^ 2 +
          (max 0 (-(b ^ 2 * (b - 1) * (b + 3) / 4) * (c ^ 2 - 2 * κ * g * δ * c / b) -
            δ ^ 2 * (b * ((5 - 1 : ℝ) / (2 * 5) + 8 * κ / 3) + b * (b + 1) / 2 * H))) ^ 2)
      else 0) + (9171 / 10000 : ℝ) * δ ^ (1 / (5 : ℝ)) := by
  have check := fun (lo hi r cl ch gh : ℝ) (h1 : lo ≤ δ) (h2 : δ ≤ hi) hhb hκ hW hLJ hlo0 =>
    @gain_cell_lower 5 (by decide) ((1 - 1 / (5 : ℝ)) / 2) (9 / 50) (318 / 1000) (1088 / 1000)
      (9171 / 10000) (7101 / 10000) lo hi r cl ch gh δ hhb hκ hW hLJ hlo0 h1 h2
  by_cases h1 : δ ≤ 433 / 3600
  · exact check (1/72) (433/3600) (4251/10000) (9927/10000) 1 (10000/19963) hlo.le h1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h2 : δ ≤ 17 / 75
  · exact check (433/3600) (17/75) (3273/5000) (9739/10000) (1241/1250) (10000/19869) (le_of_not_ge h1) h2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h3 : δ ≤ 791 / 1800
  · exact check (17/75) (791/1800) (7431/10000) (4491/5000) (487/500) (2500/4871) (le_of_not_ge h2) h3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h4 : δ ≤ 173 / 200
  · exact check (791/1800) (173/200) (8483/10000) (5017/10000) (8983/10000) (1000/1733) (le_of_not_ge h3) h4
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact tail_cell_lower (n := 5) (r := 9 / 10) (by decide) (by norm_num) (by norm_num) (le_of_not_ge h4)
      (by norm_num) (by norm_num) _ (by split_ifs <;> positivity)

private lemma cover_n6 {δ : ℝ} (hlo : (1 / 107 : ℝ) < δ) (hhi : δ ≤ 1) :
    (7187 / 10000 : ℝ) ≤
      (if δ ≤ 173 / 200 then
        let b : ℝ := (1 - 1 / (6 : ℝ)) / 2
        let κ : ℝ := 27 / 100
        let W : ℝ := 313 / 1000
        let H : ℝ := 1224 / 1000
        let c : ℝ := Real.sqrt (1 - δ ^ 2)
        let g : ℝ := 1 / Real.sqrt (2 * (1 + c))
        2 * Real.pi * (W * (max 0 (b * c - κ * g * δ)) ^ 2 +
          (max 0 (-(b ^ 2 * (b - 1) * (b + 3) / 4) * (c ^ 2 - 2 * κ * g * δ * c / b) -
            δ ^ 2 * (b * ((6 - 1 : ℝ) / (2 * 6) + 8 * κ / 3) + b * (b + 1) / 2 * H))) ^ 2)
      else 0) + (73949 / 100000 : ℝ) * δ ^ (1 / (6 : ℝ)) := by
  have check := fun (lo hi r cl ch gh : ℝ) (h1 : lo ≤ δ) (h2 : δ ≤ hi) hhb hκ hW hLJ hlo0 =>
    @gain_cell_lower 6 (by decide) ((1 - 1 / (6 : ℝ)) / 2) (27 / 100) (313 / 1000) (1224 / 1000)
      (73949 / 100000) (7187 / 10000) lo hi r cl ch gh δ hhb hκ hW hLJ hlo0 h1 h2
  by_cases h0 : δ ≤ 1 / 101
  · exact check (1/107) (1/101) (9179/20000) (19999/20000) (24999/25000) (50001/100000) hlo.le h0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h1 : δ ≤ 23673 / 646400
  · exact check (1/101) (23673/646400) (4633/10000) (9993/10000) 1 (2500/4999) (le_of_not_ge h0) h1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h2 : δ ≤ 20473 / 323200
  · exact check (23673/646400) (20473/323200) (2881/5000) (9979/10000) (4997/5000) (10000/19989) (le_of_not_ge h1) h2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h3 : δ ≤ 18873 / 161600
  · exact check (20473/323200) (18873/161600) (6313/10000) (9931/10000) (499/500) (2000/3993) (le_of_not_ge h2) h3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h4 : δ ≤ 18073 / 80800
  · exact check (18873/161600) (18073/80800) (6991/10000) (4873/5000) (2483/2500) (625/1242) (le_of_not_ge h3) h4
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h5 : δ ≤ 17673 / 40400
  · exact check (18073/80800) (17673/40400) (7791/10000) (562/625) (9747/10000) (10000/19489) (le_of_not_ge h4) h5
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h6 : δ ≤ 52619 / 80800
  · exact check (17673/40400) (52619/80800) (1089/1250) (1897/2500) (8993/10000) (2000/3751) (le_of_not_ge h5) h6
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h7 : δ ≤ 122511 / 161600
  · exact check (52619/80800) (122511/161600) (931/1000) (6521/10000) (7589/10000) (10000/18177) (le_of_not_ge h6) h7
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h8 : δ ≤ 52459 / 64640
  · exact check (122511/161600) (52459/64640) (2387/2500) (2921/5000) (3261/5000) (50/89) (le_of_not_ge h7) h8
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h9 : δ ≤ 173 / 200
  · exact check (52459/64640) (173/200) (9657/10000) (5017/10000) (5843/10000) (1000/1733) (le_of_not_ge h8) h9
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact tail_cell_lower (n := 6) (r := 973 / 1000) (by decide) (by norm_num) (by norm_num) (le_of_not_ge h9)
      (by norm_num) (by norm_num) _ (by split_ifs <;> positivity)

private lemma cover_n7 {δ : ℝ} (hlo : (1 / 151 : ℝ) < δ) (hhi : δ ≤ 1) :
    (7239 / 10000 : ℝ) ≤
      (if δ ≤ 173 / 200 then
        let b : ℝ := (1 - 1 / (7 : ℝ)) / 2
        let κ : ℝ := 9 / 25
        let W : ℝ := 308 / 1000
        let H : ℝ := 1346 / 1000
        let c : ℝ := Real.sqrt (1 - δ ^ 2)
        let g : ℝ := 1 / Real.sqrt (2 * (1 + c))
        2 * Real.pi * (W * (max 0 (b * c - κ * g * δ)) ^ 2 +
          (max 0 (-(b ^ 2 * (b - 1) * (b + 3) / 4) * (c ^ 2 - 2 * κ * g * δ * c / b) -
            δ ^ 2 * (b * ((7 - 1 : ℝ) / (2 * 7) + 8 * κ / 3) + b * (b + 1) / 2 * H))) ^ 2)
      else 0) + (370303 / 500000 : ℝ) * δ ^ (1 / (7 : ℝ)) := by
  have check := fun (lo hi r cl ch gh : ℝ) (h1 : lo ≤ δ) (h2 : δ ≤ hi) hhb hκ hW hLJ hlo0 =>
    @gain_cell_lower 7 (by decide) ((1 - 1 / (7 : ℝ)) / 2) (9 / 25) (308 / 1000) (1346 / 1000)
      (370303 / 500000) (7239 / 10000) lo hi r cl ch gh δ hhb hκ hW hLJ hlo0 h1 h2
  by_cases h1 : δ ≤ 29123 / 483200
  · exact check (1/151) (29123/483200) (4883/10000) (9981/10000) 1 (1000/1999) hlo.le h1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h2 : δ ≤ 27523 / 241600
  · exact check (29123/483200) (27523/241600) (3347/5000) (4967/5000) (4991/5000) (5000/9983) (le_of_not_ge h1) h2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h3 : δ ≤ 26723 / 120800
  · exact check (27523/241600) (26723/120800) (1833/2500) (1219/1250) (1987/2000) (80/159) (le_of_not_ge h2) h3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h4 : δ ≤ 26323 / 60400
  · exact check (26723/120800) (26323/60400) (8061/10000) (9/10) (9753/10000) (10000/19493) (le_of_not_ge h3) h4
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h5 : δ ≤ 78569 / 120800
  · exact check (26323/60400) (78569/120800) (8881/10000) (1519/2000) (9001/10000) (5000/9379) (le_of_not_ge h4) h5
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h6 : δ ≤ 183061 / 241600
  · exact check (78569/120800) (183061/241600) (9403/10000) (261/400) (1899/2500) (10000/18179) (le_of_not_ge h5) h6
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h7 : δ ≤ 78409 / 96640
  · exact check (183061/241600) (78409/96640) (9611/10000) (1169/2000) (3263/5000) (10000/17801) (le_of_not_ge h6) h7
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h8 : δ ≤ 810013 / 966400
  · exact check (78409/96640) (810013/966400) (1941/2000) (2727/5000) (2923/5000) (500/879) (le_of_not_ge h7) h8
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h9 : δ ≤ 173 / 200
  · exact check (810013/966400) (173/200) (39/40) (5017/10000) (1091/2000) (1000/1733) (le_of_not_ge h8) h9
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact tail_cell_lower (n := 7) (r := 978 / 1000) (by decide) (by norm_num) (by norm_num) (le_of_not_ge h9)
      (by norm_num) (by norm_num) _ (by split_ifs <;> positivity)

private lemma exists_max_crit_dist {n : ℕ} (hn : 2 ≤ n) {p : ℂ[X]}
    (hp : p.Monic) (hd : p.natDegree = n)
    (hunit : ∀ x : ℂ, p.derivative.IsRoot x → ‖p.eval x‖ = 1)
    (htwo : ∃ x y : ℂ, p.derivative.IsRoot x ∧ p.derivative.IsRoot y ∧ p.eval x ≠ p.eval y) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      (∃ x y : ℂ, p.derivative.IsRoot x ∧ p.derivative.IsRoot y ∧ ‖p.eval x - p.eval y‖ = 2 * δ) ∧
      (∀ x y : ℂ, p.derivative.IsRoot x → p.derivative.IsRoot y → ‖p.eval x - p.eval y‖ ≤ 2 * δ) := by
  classical
  have hdp : p.derivative ≠ 0 := by
    intro h0
    have hlc : p.derivative.coeff (n - 1) = (n : ℂ) := by
      rw [coeff_derivative, show n - 1 + 1 = n by omega, ← hd, hp.coeff_natDegree, one_mul]
      exact_mod_cast (Nat.sub_add_cancel (hd ▸ by omega : 0 < p.natDegree))
    rw [h0, coeff_zero] at hlc
    exact (Nat.cast_ne_zero.mpr (by omega : n ≠ 0)) hlc.symm
  let R := p.derivative.roots.toFinset
  obtain ⟨x₁, y₁, hx₁, hy₁, hne₁⟩ := htwo
  have hx₁R : x₁ ∈ R := Multiset.mem_toFinset.mpr ((mem_roots hdp).mpr hx₁)
  have hy₁R : y₁ ∈ R := Multiset.mem_toFinset.mpr ((mem_roots hdp).mpr hy₁)
  have hneS : (R ×ˢ R).Nonempty := ⟨(x₁, y₁), Finset.mem_product.mpr ⟨hx₁R, hy₁R⟩⟩
  obtain ⟨⟨x₀, y₀⟩, hxy₀, hmax⟩ := Finset.exists_max_image (R ×ˢ R)
    (fun ab : ℂ × ℂ => ‖p.eval ab.1 - p.eval ab.2‖) hneS
  have hx₀ : p.derivative.IsRoot x₀ :=
    (mem_roots hdp).mp (Multiset.mem_toFinset.mp (Finset.mem_product.mp hxy₀).1)
  have hy₀ : p.derivative.IsRoot y₀ :=
    (mem_roots hdp).mp (Multiset.mem_toFinset.mp (Finset.mem_product.mp hxy₀).2)
  refine ⟨‖p.eval x₀ - p.eval y₀‖ / 2, ?_, ?_, ⟨x₀, y₀, hx₀, hy₀, by ring⟩, ?_⟩
  · have hpos : 0 < ‖p.eval x₁ - p.eval y₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne₁)
    have hle := hmax (x₁, y₁) (Finset.mem_product.mpr ⟨hx₁R, hy₁R⟩)
    linarith
  · have htri : ‖p.eval x₀ - p.eval y₀‖ ≤ ‖p.eval x₀‖ + ‖p.eval y₀‖ := norm_sub_le _ _
    rw [hunit x₀ hx₀, hunit y₀ hy₀] at htri
    linarith
  · intro x y hx hy
    have hmem : (x, y) ∈ R ×ˢ R :=
      Finset.mem_product.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots hdp).mpr hx),
        Multiset.mem_toFinset.mpr ((mem_roots hdp).mpr hy)⟩
    have := hmax (x, y) hmem
    linarith

/-- Existence of a centered global maximizer with all critical values on the unit circle. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → n ≤ 7 →
    ∃ p : ℂ[X], p.Monic ∧ p.natDegree = n ∧ p.coeff (n - 1) = 0 ∧
      (∀ x : ℂ, p.derivative.IsRoot x → ‖p.eval x‖ = 1) ∧
      (∀ q : ℂ[X], q.Monic → q.natDegree = n →
        Erdos114.lemniscateLength q ≤ Erdos114.lemniscateLength p)

/-- Short-arc curvature transfer for `0 < δ ≤ δ₀(n)` (`n ∈ {5, 6, 7}`). -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → n ≤ 7 →
    (∀ Q : ℂ[X], Q.Monic → Q.natDegree = n →
      Erdos114.lemniscateLength Q ≤ ENNReal.ofReal (2*Real.pi - 2*Real.pi*Real.Gamma (-(1/(n:ℝ))) / Real.Gamma ((1 - 1/(n:ℝ))/2)^2)) →
    (∀ F : ℂ[X], F.Monic → F.natDegree = n → F.coeff (n - 1) = 0 →
      (∀ x, F.derivative.IsRoot x → (F.eval x).im = 0 ∧ |(F.eval x).re| ≤ 1) →
      (∃ x, F.derivative.IsRoot x ∧ F.eval x = 1) → (∃ y, F.derivative.IsRoot y ∧ F.eval y = -1) →
      (if n = 5 then (9/10:ℝ) else if n = 6 then 73/100 else 367/500) <
        (1/2:ℝ) * ∫ θ in Ioo (0:ℝ) Real.pi, ∫ h : ℝ, ((n:ℝ) -
          (({x : ℝ | (F.eval (Complex.exp ((θ:ℂ)*Complex.I)*((x:ℂ)+(h:ℂ)*Complex.I))).im = 0}).ncard:ℝ))) →
    ∀ p : ℂ[X], p.Monic → p.natDegree = n → p.coeff (n - 1) = 0 →
      (∀ x, p.derivative.IsRoot x → ‖p.eval x‖ = 1) →
      (∃ x y, p.derivative.IsRoot x ∧ p.derivative.IsRoot y ∧ p.eval x ≠ p.eval y) →
      (∀ x y, p.derivative.IsRoot x → p.derivative.IsRoot y →
        ‖p.eval x - p.eval y‖ ≤ if n = 5 then (1/36:ℝ) else if n = 6 then 2/107 else 2/151) →
      Erdos114.lemniscateLength p < Erdos114.lemniscateLength (X^n - 1)

/-- Universal length bound and stationary two-coefficient circle-to-line mass bound (`n ∈ {5, 6, 7}`). -/
def H3 : Prop :=
  ∀ n : ℕ, 5 ≤ n → n ≤ 7 →
    let U : ℝ := 2*Real.pi - 2*Real.pi*Real.Gamma (-(1/(n:ℝ)))/Real.Gamma ((1-1/(n:ℝ))/2)^2
    (∀ q : ℂ[X], q.Monic → q.natDegree = n → (∀ x, q.derivative.IsRoot x → ‖q.eval x‖ = 1) →
      Erdos114.lemniscateLength q ≤ ENNReal.ofReal U) ∧
    ((∀ F : ℂ[X], F.Monic → F.natDegree = n → F.coeff (n-1) = 0 →
      (∀ x, F.derivative.IsRoot x → (F.eval x).im = 0 ∧ |(F.eval x).re| ≤ 1) →
      (∃ x, F.derivative.IsRoot x ∧ F.eval x = 1) → (∃ y, F.derivative.IsRoot y ∧ F.eval y = -1) →
      (if n = 5 then (9/10:ℝ) else if n = 6 then 73/100 else 367/500) <
        (1/2:ℝ)*∫ θ in Ioo (0:ℝ) Real.pi, ∫ h : ℝ, ((n:ℝ) -
          (({x:ℝ | (F.eval (Complex.exp ((θ:ℂ)*Complex.I)*((x:ℂ)+(h:ℂ)*Complex.I))).im = 0}).ncard:ℝ))) →
    ∀ p : ℂ[X], p.Monic → p.natDegree = n → p.coeff (n-1) = 0 →
      (∀ x, p.derivative.IsRoot x → ‖p.eval x‖ = 1) →
      (∀ q : ℂ[X], q.Monic → q.natDegree = n → Erdos114.lemniscateLength q ≤ Erdos114.lemniscateLength p) →
      ∀ δ : ℝ, (if n = 5 then (1/72:ℝ) else if n = 6 then 1/107 else 1/151) < δ →
      (∃ x y, p.derivative.IsRoot x ∧ p.derivative.IsRoot y ∧ ‖p.eval x - p.eval y‖ = 2*δ) →
      (∀ x y, p.derivative.IsRoot x → p.derivative.IsRoot y → ‖p.eval x - p.eval y‖ ≤ 2*δ) →
      Erdos114.lemniscateLength p ≠ ⊤ ∧ (Erdos114.lemniscateLength p).toReal +
        (if δ ≤ 173/200 then
          let b : ℝ := (1-1/(n:ℝ))/2; let κ : ℝ := if n = 5 then 9/50 else if n = 6 then 27/100 else 9/25
          let W : ℝ := if n = 5 then 318/1000 else if n = 6 then 313/1000 else 308/1000
          let H : ℝ := if n = 5 then 1088/1000 else if n = 6 then 1224/1000 else 1346/1000
          let c : ℝ := Real.sqrt (1-δ^2); let g : ℝ := 1/Real.sqrt (2*(1+c))
          2*Real.pi*(W*(max 0 (b*c-κ*g*δ))^2 +
            (max 0 (-(b^2*(b-1)*(b+3)/4)*(c^2-2*κ*g*δ*c/b) - δ^2*(b*((n-1:ℝ)/(2*n)+8*κ/3)+b*(b+1)/2*H)))^2)
        else 0) +
        (if n = 5 then (9171/10000:ℝ) else if n = 6 then 73949/100000 else 370303/500000)*δ^(1/(n:ℝ)) ≤ U)

/-- Model length finiteness and Gamma/Beta gap upper bounds for `n = 5, 6, 7`. -/
def H4 : Prop :=
  ∀ n : ℕ, 5 ≤ n → n ≤ 7 →
    Erdos114.lemniscateLength (X ^ n - 1) ≠ ⊤ ∧
    (2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (n : ℝ))) /
      Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2) -
      (Erdos114.lemniscateLength (X ^ n - 1)).toReal <
        if n = 5 then (7101 / 10000 : ℝ) else if n = 6 then 7187 / 10000 else 7239 / 10000

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1.H1 := by
  intro hmax hshort hmass hgap n hn5 hn7 hline q hq hdq _ _
  obtain ⟨p, hp, hdp, hcp, hunitp, hmaxp⟩ := hmax n hn5 hn7
  apply (hmaxp q hq hdq).trans
  by_cases htwo : ∃ x y : ℂ, p.derivative.IsRoot x ∧ p.derivative.IsRoot y ∧ p.eval x ≠ p.eval y
  · obtain ⟨δ, hδ0, hδ1, hach, hbound⟩ := exists_max_crit_dist (by omega) hp hdp hunitp htwo
    have hmod_le : Erdos114.lemniscateLength (X ^ n - 1) ≤ Erdos114.lemniscateLength p :=
      hmaxp (X ^ n - 1) (monic_X_pow_sub_C 1 (by omega : n ≠ 0)) natDegree_X_pow_sub_C
    obtain ⟨hU_unit, hmass_stat⟩ := hmass n hn5 hn7
    have hU_all : ∀ Q : ℂ[X], Q.Monic → Q.natDegree = n →
        Erdos114.lemniscateLength Q ≤ ENNReal.ofReal
          (2*Real.pi - 2*Real.pi*Real.Gamma (-(1/(n:ℝ))) / Real.Gamma ((1 - 1/(n:ℝ))/2)^2) :=
      fun Q hQ hdQ => (hmaxp Q hQ hdQ).trans (hU_unit p hp hdp hunitp)
    by_cases hsm : δ ≤ if n = 5 then (1 / 72 : ℝ) else if n = 6 then 1 / 107 else 1 / 151
    · exfalso
      have hlt : Erdos114.lemniscateLength p < Erdos114.lemniscateLength (X ^ n - 1) := by
        apply hshort n hn5 hn7 hU_all hline p hp hdp hcp hunitp htwo
        intro x y hx hy
        have hb := hbound x y hx hy
        interval_cases n <;> norm_num at hsm ⊢ <;> linarith
      exact hlt.not_ge hmod_le
    · exfalso
      have hgt : (if n = 5 then (1 / 72 : ℝ) else if n = 6 then 1 / 107 else 1 / 151) < δ :=
        lt_of_not_ge hsm
      obtain ⟨hp_fin, hmass_le⟩ := hmass_stat hline p hp hdp hcp hunitp hmaxp δ hgt hach hbound
      obtain ⟨hmod_fin, hgap_lt⟩ := hgap n hn5 hn7
      have htoReal : (Erdos114.lemniscateLength (X ^ n - 1)).toReal ≤
          (Erdos114.lemniscateLength p).toReal := ENNReal.toReal_mono hp_fin hmod_le
      interval_cases n
      · have hc := cover_n5 (by simpa using hgt) hδ1
        simp only [ite_true, Nat.cast_ofNat] at hmass_le hgap_lt
        dsimp only at hc
        linarith
      · have hc := cover_n6 (by simpa using hgt) hδ1
        simp only [show (6 : ℕ) ≠ 5 by decide, ite_false, ite_true, Nat.cast_ofNat] at hmass_le hgap_lt
        dsimp only at hc
        linarith
      · have hc := cover_n7 (by simpa using hgt) hδ1
        simp only [show (7 : ℕ) ≠ 5 by decide, show (7 : ℕ) ≠ 6 by decide, ite_false, Nat.cast_ofNat] at hmass_le hgap_lt
        dsimp only at hc
        linarith
  · have hv : ∃ v : ℂ, ‖v‖ = 1 ∧ ∀ x, p.derivative.IsRoot x → p.eval x = v := by
      by_cases he : ∃ y, p.derivative.IsRoot y
      · obtain ⟨y, hy⟩ := he
        exact ⟨p.eval y, hunitp y hy, fun x hx => by
          by_contra hne
          exact htwo ⟨x, y, hx, hy, hne⟩⟩
      · exact ⟨1, norm_one, fun x hx => (he ⟨x, hx⟩).elim⟩
    obtain ⟨v, hv1, hv⟩ := hv
    simpa [hdp] using
      (OMA.R_Erdos114_erdos_114_R1.length_eq_of_one_unit_critical_value p hp (by omega) v hv1 hv).le

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1
