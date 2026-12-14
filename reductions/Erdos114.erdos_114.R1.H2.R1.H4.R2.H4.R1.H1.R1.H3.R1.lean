import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1
import Mathlib

/-!
Reduction of Erdos 114 step R1.H2.R1.H4.R2.H4.R1.H1.R1.H3 (upper half-diameter regime in
degrees 8 and 9).

Follows Zhang (arXiv:2611.12830), Sections 10 and 11, in the form of the Lean development
`EHP.octic_large_diameter_strict_from_seven_twelfths` (`OcticChordDiameter`) and
`EHP.nonic_large_diameter_strict` (`NonicCircleDiameter`): beyond half-diameter `7/12` (octic) or
`(89/100)^9 ≤ 9/25` (nonic) the mean line deficit of the Möbius deformation alone exceeds the gap
between the universal bound and the model length.

Notation: `δ` is half the diameter of the critical values, `x = 1/n`, `b = (1 - x)/2`, the
universal constant is `U_n = 2π - 2π Γ(-x)/Γ(b)²` (eq:universal-constant), the model length bound
is `J_n = 2^x √π Γ(x/2)/Γ((1+x)/2)`, the line constants are `L_8 = 77/100`, `L_9 = 41/50`, and
`F_n(δ) = L_n δ^x (1 + x² (1 - δ²))`.

* `H1` (analytic core: Möbius deformation `lem:mobius-deformation`, mass bound
  `prop:new-mass`, and the collinear line bound with the first-coefficient chord mean; Zhang
  `length_add_chord_mean_le`, `collinear_line_bound_eight`, `collinear_line_bound_nine`): for a
  monic `p` of degree `n ∈ {8, 9}` with all critical values on the unit circle and positive
  half-diameter `δ`, `length(p) + F_n(δ) ≤ U_n`.
* `H2` (model length; the statement of step `R1.H2.R1.H1.R1.H1.R1.H2`): `J_n` is at most the
  length of the lemniscate of `zⁿ - 1`.
* `H3` (Gamma numerics, Zhang `octic_universal_gap` and `nonic_universal_gap`): `U_8 - J_8 <
  72713/100000` and `U_9 - J_9 < 7295/10000`.

The main theorem proves the remaining finite arithmetic: `δ ≥ 7/12` gives `F_8(δ) ≥ 72713/100000`
(Zhang's monotonicity of `δ^x (1 + x² (1 - δ²))` on `[0, 1]` and `(7/12)^(1/8) ≥ 0.93484`), and
`δ ≥ 9/25 ≥ (89/100)^9` gives `F_9(δ) ≥ 7295/10000` (since `1 + x²(1 - δ²) ≥ 1`). Then
`length(p) ≤ U_n - F_n(δ) < J_n ≤ length(zⁿ - 1)`.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H3_R1

open Polynomial

/-- Zhang `chord_mean_contribution_mono`: with `x = 1/n`, `δ ↦ δ^x (1 + x² (1 - δ²))` is
monotone on `[0, 1]`. Writing `δ = tⁿ` it becomes `(1 + x²) t - x² t^(2n+1)`. -/
private theorem chord_mean_mono (n : ℕ) (hn : 2 ≤ n) :
    MonotoneOn (fun δ : ℝ => δ ^ (n : ℝ)⁻¹ * (1 + ((n : ℝ)⁻¹) ^ 2 * (1 - δ ^ 2)))
      (Set.Icc 0 1) := by
  intro δ hδ ε hε hle
  let a := δ ^ (n : ℝ)⁻¹
  let b := ε ^ (n : ℝ)⁻¹
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hN : 0 < (n : ℝ) := by linarith only [hnR]
  have ha : 0 ≤ a := Real.rpow_nonneg hδ.1 _
  have hab : a ≤ b := Real.rpow_le_rpow hδ.1 hle (inv_nonneg.mpr hN.le)
  have hb : b ≤ 1 := Real.rpow_le_one hε.1 hε.2 (inv_nonneg.mpr hN.le)
  have han : a ^ n = δ := Real.rpow_inv_natCast_pow hδ.1 (by omega)
  have hbn : b ^ n = ε := Real.rpow_inv_natCast_pow hε.1 (by omega)
  let k := 2 * n + 1
  have hpow : b ^ k - a ^ k ≤ (b - a) * (k : ℝ) := by
    have h := abs_pow_sub_pow_le b a k
    rw [abs_of_nonneg ha, abs_of_nonneg (ha.trans hab), max_eq_left hab,
      abs_of_nonneg (sub_nonneg.mpr hab),
      abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ ha hab k))] at h
    exact h.trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (ha.trans hab) hb))
  have hscalar : (b - a) * (2 * (n : ℝ) + 1) ≤ ((n : ℝ) ^ 2 + 1) * (b - a) := by
    have h₂ := mul_nonneg hN.le (sub_nonneg.mpr hnR)
    nlinarith only [mul_nonneg (sub_nonneg.mpr hab) h₂]
  have hdiff : b ^ k - a ^ k ≤ ((n : ℝ) ^ 2 + 1) * (b - a) := hpow.trans (by simpa [k] using hscalar)
  have hrewrite (t : ℝ) : t ^ k = t * (t ^ n) ^ 2 := by
    dsimp [k]; rw [pow_succ, Nat.mul_comm 2 n, pow_mul]; ring
  rw [hrewrite a, hrewrite b, han, hbn] at hdiff
  change a * (1 + ((n : ℝ)⁻¹) ^ 2 * (1 - δ ^ 2)) ≤ b * (1 + ((n : ℝ)⁻¹) ^ 2 * (1 - ε ^ 2))
  field_simp [hN.ne']
  nlinarith only [hdiff]

private theorem root_ge (n : ℕ) (hn : 0 < n) (r δ : ℝ) (hδ : 0 ≤ δ) (hp : r ^ n ≤ δ) :
    r ≤ δ ^ (n : ℝ)⁻¹ := by
  apply le_of_pow_le_pow_left₀ (n := n) hn.ne' (Real.rpow_nonneg hδ _)
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rwa [← Real.rpow_natCast (δ ^ (n : ℝ)⁻¹) n, ← Real.rpow_mul hδ, inv_mul_cancel₀ hn',
    Real.rpow_one]

/-- Octic arithmetic: `δ ≥ 7/12` gives `F_8(δ) ≥ 72713/100000` (Zhang
`octic_large_diameter_strict_from_seven_twelfths`). -/
private theorem octic_mass (δ : ℝ) (hl : (7 / 12 : ℝ) ≤ δ) (hh : δ ≤ 1) :
    (72713 / 100000 : ℝ) ≤
      (77 / 100 : ℝ) * δ ^ ((8 : ℕ) : ℝ)⁻¹ *
        (1 + (((8 : ℕ) : ℝ)⁻¹) ^ 2 * (1 - δ ^ 2)) := by
  have hmono := chord_mean_mono 8 (by norm_num) (show (7 / 12 : ℝ) ∈ Set.Icc 0 1 by
    constructor <;> norm_num) (show δ ∈ Set.Icc 0 1 from ⟨by linarith, hh⟩) hl
  have hroot : (93484 / 100000 : ℝ) ≤ (7 / 12 : ℝ) ^ ((8 : ℕ) : ℝ)⁻¹ :=
    root_ge 8 (by norm_num) _ _ (by norm_num) (by norm_num)
  have hcm : (0 : ℝ) ≤ 1 + (((8 : ℕ) : ℝ)⁻¹) ^ 2 * (1 - (7 / 12 : ℝ) ^ 2) := by norm_num
  have h1 := mul_le_mul_of_nonneg_right hroot hcm
  have h2 : (72713 / 100000 : ℝ) ≤ (77 / 100 : ℝ) * ((93484 / 100000 : ℝ) *
      (1 + (((8 : ℕ) : ℝ)⁻¹) ^ 2 * (1 - (7 / 12 : ℝ) ^ 2))) := by norm_num
  rw [mul_assoc]
  calc (72713 / 100000 : ℝ) ≤ (77 / 100 : ℝ) * ((7 / 12 : ℝ) ^ ((8 : ℕ) : ℝ)⁻¹ *
        (1 + (((8 : ℕ) : ℝ)⁻¹) ^ 2 * (1 - (7 / 12 : ℝ) ^ 2))) :=
      h2.trans (mul_le_mul_of_nonneg_left h1 (by norm_num))
    _ ≤ _ := mul_le_mul_of_nonneg_left hmono (by norm_num)

/-- Nonic arithmetic: `δ ≥ 9/25` gives `F_9(δ) ≥ 7295/10000` (Zhang
`nonic_large_diameter_strict`, using `(89/100)^9 ≤ 9/25`). -/
private theorem nonic_mass (δ : ℝ) (hl : (9 / 25 : ℝ) ≤ δ) (hh : δ ≤ 1) :
    (7295 / 10000 : ℝ) ≤
      (41 / 50 : ℝ) * δ ^ ((9 : ℕ) : ℝ)⁻¹ *
        (1 + (((9 : ℕ) : ℝ)⁻¹) ^ 2 * (1 - δ ^ 2)) := by
  have hroot : (89 / 100 : ℝ) ≤ δ ^ ((9 : ℕ) : ℝ)⁻¹ :=
    root_ge 9 (by norm_num) _ _ (by linarith) (by
      have : (89 / 100 : ℝ) ^ 9 ≤ 9 / 25 := by norm_num
      linarith)
  have hcm : (1 : ℝ) ≤ 1 + (((9 : ℕ) : ℝ)⁻¹) ^ 2 * (1 - δ ^ 2) := by
    have : δ ^ 2 ≤ 1 := pow_le_one₀ (by linarith) hh
    have : 0 ≤ (((9 : ℕ) : ℝ)⁻¹) ^ 2 * (1 - δ ^ 2) := mul_nonneg (by positivity) (by linarith)
    linarith
  have hr0 : (0 : ℝ) ≤ δ ^ ((9 : ℕ) : ℝ)⁻¹ := Real.rpow_nonneg (by linarith) _
  have h1 : (89 / 100 : ℝ) ≤ δ ^ ((9 : ℕ) : ℝ)⁻¹ *
      (1 + (((9 : ℕ) : ℝ)⁻¹) ^ 2 * (1 - δ ^ 2)) := by
    nlinarith only [hroot, hcm, hr0]
  rw [mul_assoc]
  nlinarith only [h1]

/-- Analytic core (Möbius deformation, `prop:new-mass`, collinear line bound with the first
coefficient chord mean): for `n ∈ {8, 9}` and a monic `p` of degree `n` with all critical values
on the unit circle and positive half-diameter `δ` of the critical values,
`length p + L_n δ^(1/n) (1 + n⁻² (1 - δ²)) ≤ 2π - 2π Γ(-1/n)/Γ((1 - 1/n)/2)²`
with `L_8 = 77/100`, `L_9 = 41/50`. -/
def H1 : Prop :=
  ∀ n : ℕ, 8 ≤ n → n ≤ 9 → ∀ p : ℂ[X], p.Monic → p.natDegree = n →
    (∀ z : ℂ, p.derivative.IsRoot z → ‖p.eval z‖ = 1) →
    0 < Metric.diam (p.eval '' {z | p.derivative.IsRoot z}) / 2 →
    Erdos114.lemniscateLength p + ENNReal.ofReal
      ((if n = 8 then (77 / 100 : ℝ) else 41 / 50) *
        (Metric.diam (p.eval '' {z | p.derivative.IsRoot z}) / 2) ^ (n : ℝ)⁻¹ *
        (1 + ((n : ℝ)⁻¹) ^ 2 *
          (1 - (Metric.diam (p.eval '' {z | p.derivative.IsRoot z}) / 2) ^ 2))) ≤
      ENNReal.ofReal (2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (n : ℝ))) /
        Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2)

/-- The lemniscate of z^n - 1 has length at least 2^(1/n) B(1/2, 1/(2n)). -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ENNReal.ofReal (2 ^ (1 / (n : ℝ)) * Real.sqrt Real.pi * Real.Gamma (1 / (2 * (n : ℝ))) /
      Real.Gamma ((1 + 1 / (n : ℝ)) / 2)) ≤ Erdos114.lemniscateLength (X ^ n - 1)

/-- Gamma numerics (Zhang `octic_universal_gap`, `nonic_universal_gap`): `U_n - J_n` is below
`72713/100000` for `n = 8` and below `7295/10000` for `n = 9`. -/
def H3 : Prop :=
  ∀ n : ℕ, 8 ≤ n → n ≤ 9 →
    2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (n : ℝ))) /
        Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2 -
      2 ^ (1 / (n : ℝ)) * Real.sqrt Real.pi * Real.Gamma (1 / (2 * (n : ℝ))) /
        Real.Gamma ((1 + 1 / (n : ℝ)) / 2) <
      (if n = 8 then (72713 / 100000 : ℝ) else 7295 / 10000)

theorem main : H1 → H2 → H3 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1.H3 := by
  intro h1 h2 h3 n hn8 hn9 p hp hd _hmax hunit hδ
  set δ := Metric.diam (p.eval '' {z | p.derivative.IsRoot z}) / 2 with hδdef
  have hδ1 : δ ≤ 1 := by
    have hd2 : Metric.diam (p.eval '' {z | p.derivative.IsRoot z}) ≤ 2 := by
      apply Metric.diam_le_of_forall_dist_le (by norm_num)
      rintro _ ⟨ζ, hζ, rfl⟩ _ ⟨η, hη, rfl⟩
      rw [dist_eq_norm]
      calc ‖p.eval ζ - p.eval η‖ ≤ ‖p.eval ζ‖ + ‖p.eval η‖ := norm_sub_le _ _
        _ = 2 := by rw [hunit ζ hζ, hunit η hη]; norm_num
    linarith only [hd2, hδdef]
  have hδpos : 0 < δ := by
    have : (0 : ℝ) < if n = 8 then (7 / 12 : ℝ) else 9 / 25 := by split_ifs <;> norm_num
    linarith only [this, hδ]
  have hlen := h1 n hn8 hn9 p hp hd hunit hδpos
  have hgap := h3 n hn8 hn9
  have hJ := h2 n (by omega)
  -- the arithmetic lower bound `G ≤ F_n(δ)`
  have hA : (if n = 8 then (72713 / 100000 : ℝ) else 7295 / 10000) ≤
      (if n = 8 then (77 / 100 : ℝ) else 41 / 50) * δ ^ (n : ℝ)⁻¹ *
        (1 + ((n : ℝ)⁻¹) ^ 2 * (1 - δ ^ 2)) := by
    rcases (by omega : n = 8 ∨ n = 9) with rfl | rfl
    · rw [if_pos rfl, if_pos rfl]
      exact octic_mass δ (by simpa using hδ) hδ1
    · rw [if_neg (by norm_num), if_neg (by norm_num)]
      exact nonic_mass δ (by simpa using hδ) hδ1
  have hA0 : 0 ≤ (if n = 8 then (77 / 100 : ℝ) else 41 / 50) * δ ^ (n : ℝ)⁻¹ *
        (1 + ((n : ℝ)⁻¹) ^ 2 * (1 - δ ^ 2)) := by
    have hd2 : δ ^ 2 ≤ 1 := pow_le_one₀ hδpos.le hδ1
    have : (0 : ℝ) ≤ if n = 8 then (77 / 100 : ℝ) else 41 / 50 := by split_ifs <;> norm_num
    have h1 : 0 ≤ δ ^ (n : ℝ)⁻¹ := Real.rpow_nonneg hδpos.le _
    have h2 : 0 ≤ 1 + ((n : ℝ)⁻¹) ^ 2 * (1 - δ ^ 2) :=
      add_nonneg zero_le_one (mul_nonneg (by positivity) (by linarith))
    positivity
  set A := (if n = 8 then (77 / 100 : ℝ) else 41 / 50) * δ ^ (n : ℝ)⁻¹ *
        (1 + ((n : ℝ)⁻¹) ^ 2 * (1 - δ ^ 2)) with hAdef
  set U := 2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (n : ℝ))) /
        Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2 with hU
  set J := 2 ^ (1 / (n : ℝ)) * Real.sqrt Real.pi * Real.Gamma (1 / (2 * (n : ℝ))) /
        Real.Gamma ((1 + 1 / (n : ℝ)) / 2) with hJdef
  have hle : Erdos114.lemniscateLength p ≤ ENNReal.ofReal (U - A) := by
    rw [ENNReal.ofReal_sub U hA0]
    exact ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top hlen
  refine hle.trans (le_trans (ENNReal.ofReal_le_ofReal ?_) hJ)
  linarith only [hgap, hA]

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H3_R1
