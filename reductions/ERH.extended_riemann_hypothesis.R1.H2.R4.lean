import OMAReductions.R_ERH_extended_riemann_hypothesis_R1
import Mathlib

/-!
# Reciprocal Power-Series Radius Bound for Regularized Dedekind Zeta via Entireness and Zero-Free Half-Plane

Reduces `ERH.extended_riemann_hypothesis.R1.H2` (existence of a formal power series `p`
centered at `c = 2 + i t` with radius `≥ 3 / 2` inverting `(z - 1) * ζ_K(z)` near `c`) to
two canonical analytic properties of the regularized Dedekind zeta function:

- `H1` (Entire continuation of `(z - 1) * ζ_K(z)`): there exists an entire function
  `Φ : ℂ → ℂ` (`Differentiable ℂ Φ`) agreeing with `(z - 1) * NumberField.dedekindZeta K z`
  on `{z | 1 < z.re}`.
- `H2` (Zero-free open right half-plane `{z | 1 / 2 < z.re}`): any entire continuation `Φ`
  of `(z - 1) * ζ_K(z)` is non-vanishing on `{z | 1 / 2 < z.re}`.

In `main`, `g z := (Φ z)⁻¹` is holomorphic on `{z | 1 / 2 < z.re}`, hence on every closed disk
`closedBall c R` with `0 < R < 3 / 2`. By Cauchy's power series theorem
`DifferentiableOn.hasFPowerSeriesOnBall` and uniqueness of Taylor series `HasFPowerSeriesAt.unique`,
the Taylor series `p` of `g` at `c` satisfies `(R : ENNReal) ≤ p.radius` for all `R < 3 / 2`,
yielding `ENNReal.ofReal (3 / 2) ≤ p.radius` and `((z - 1) * ζ_K(z)) * p.sum (z - c) = 1` on `𝓝 c`.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R4

open Complex Metric Filter Topology

/-- Entire continuation of the regularized Dedekind zeta function `(z - 1) * ζ_K(z)` on `ℂ`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    ∃ Φ : ℂ → ℂ, Differentiable ℂ Φ ∧
      ∀ z : ℂ, 1 < z.re → Φ z = (z - 1) * NumberField.dedekindZeta K z

/-- Non-vanishing of the entire regularized Dedekind zeta function `(z - 1) * ζ_K(z)` on the
open half-plane `{z | 1 / 2 < z.re}`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (Φ : ℂ → ℂ),
    Differentiable ℂ Φ →
    (∀ z : ℂ, 1 < z.re → Φ z = (z - 1) * NumberField.dedekindZeta K z) →
    ∀ z : ℂ, 1 / 2 < z.re → Φ z ≠ 0

theorem main :
    H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R1.H2 := by
  intro h1 h2 K _ _ t c
  obtain ⟨Φ, hΦ_diff, hΦ_eq⟩ := h1 K
  have hΦ_nz : ∀ z : ℂ, 1 / 2 < z.re → Φ z ≠ 0 := h2 K Φ hΦ_diff hΦ_eq
  set g : ℂ → ℂ := fun z => (Φ z)⁻¹
  have hg_diff_on : ∀ (R : NNReal), (R : ℝ) < 3 / 2 →
      DifferentiableOn ℂ g (closedBall c (R : ℝ)) := by
    intro R hR z hz
    have hdist : ‖z - c‖ ≤ (R : ℝ) := by
      simpa [dist_eq_norm] using mem_closedBall.mp hz
    have hre_diff : |z.re - 2| ≤ ‖z - c‖ := by
      have h1' : (z - c).re = z.re - 2 := by simp [c]
      rw [← h1']
      exact abs_re_le_norm (z - c)
    have hre : 1 / 2 < z.re := by
      have habs := abs_le.mp (le_trans hre_diff hdist)
      linarith
    exact (hΦ_diff z).inv (hΦ_nz z hre) |>.differentiableWithinAt
  have hR1 : (1 : NNReal) < (3 / 2 : ℝ) := by norm_num
  have hps1 : HasFPowerSeriesOnBall g (cauchyPowerSeries g c 1) c (1 : NNReal) :=
    (hg_diff_on 1 hR1).hasFPowerSeriesOnBall zero_lt_one
  set p : FormalMultilinearSeries ℂ ℂ ℂ := cauchyPowerSeries g c 1
  have hrad : ENNReal.ofReal (3 / 2 : ℝ) ≤ p.radius := by
    apply ENNReal.le_of_forall_pos_le_add
    intro ε hε htop
    by_cases hε_big : (3 / 2 : ℝ) ≤ (ε : ℝ)
    · have hle : ENNReal.ofReal (3 / 2 : ℝ) ≤ (ε : ENNReal) := by
        rw [← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal hε_big
      exact le_trans hle le_add_self
    · replace hε_big : (ε : ℝ) < 3 / 2 := lt_of_not_ge hε_big
      let R : NNReal := ⟨3 / 2 - (ε : ℝ), by linarith⟩
      have hR_pos : (0 : NNReal) < R := by
        change (0 : ℝ) < 3 / 2 - (ε : ℝ)
        linarith
      have hR_lt : (R : ℝ) < 3 / 2 := by
        change 3 / 2 - (ε : ℝ) < 3 / 2
        have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
        linarith
      have hpsR : HasFPowerSeriesOnBall g (cauchyPowerSeries g c R) c R :=
        (hg_diff_on R hR_lt).hasFPowerSeriesOnBall hR_pos
      have hp_eq : p = cauchyPowerSeries g c R :=
        HasFPowerSeriesAt.eq_formalMultilinearSeries hps1.hasFPowerSeriesAt hpsR.hasFPowerSeriesAt
      have hR_le : (R : ENNReal) ≤ p.radius := by
        rw [hp_eq]
        exact hpsR.r_le
      have hsum : ENNReal.ofReal (3 / 2 : ℝ) = (R : ENNReal) + (ε : ENNReal) := by
        rw [← ENNReal.coe_add]
        have hval : (3 / 2 : ℝ) = ((R + ε : NNReal) : ℝ) := by
          change (3 / 2 : ℝ) = (3 / 2 - (ε : ℝ)) + (ε : ℝ)
          ring
        rw [hval, ENNReal.ofReal_coe_nnreal]
      rw [hsum]
      gcongr
  refine ⟨p, hrad, ?_⟩
  have hball_nhds : Metric.eball c (1 : NNReal) ∈ 𝓝 c := Metric.eball_mem_nhds c (by simp)
  have hre_nhds : {z : ℂ | 1 < z.re} ∈ 𝓝 c :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp [c])
  filter_upwards [hball_nhds, hre_nhds] with z hz_ball hz_re
  have hsum_eq : p.sum (z - c) = g z := by
    have hz_sub : z - c ∈ Metric.eball (0 : ℂ) (1 : NNReal) := by
      simpa [Metric.mem_eball, edist_eq_enorm_sub] using hz_ball
    simpa [add_sub_cancel] using (hps1.sum hz_sub).symm
  rw [hsum_eq, ← hΦ_eq z hz_re]
  exact mul_inv_cancel₀ (hΦ_nz z (by linarith))

end OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R4
