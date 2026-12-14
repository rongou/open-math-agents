import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
import Mathlib

open Polynomial Complex Metric Set MeasureTheory Filter Topology
open scoped ENNReal

/-!
# Boundary mass for a scalar limit: Fatou over the boundary circle

Splits step `H2` of `R1.H2.R1.H4.R2.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1` (Zhang's
`boundary_mass_with_length_of_scalar_limit` at `n = 4`, arXiv:2611.12830). `μ` is the
normalized arclength on the unit circle, `D r ξ` the normalized length deficit at `r ξ`, and
`r_k = 1 - 1/(k+2)`. The proof here is Zhang's Fatou argument.

* `H1` (`tendsto_negative_boundary_average`): `∫ (D r_k ξ)⁻ dμ → 0`.
* `H2` (`unitCircleProbability_isProbabilityMeasure`, `aemeasurable_normalizedLengthDeficit`,
  `ae_tendsto_boundaryLineDeficit`): `μ` is a probability measure, each `D r` is
  a.e.-measurable, and `(D r_k ξ)⁺` converges for a.e. `ξ`.
* `H3` (`weighted_lemniscate_length_ge_leadingCoeff`): for a monic `p` with critical values in
  the closed unit disk, `∫_{|p|=1} |B|^2 dμH[1] ≥ 2π |lead B|^2`.
* `H4` (`mass_balance_before_boundary` with `sourceCoefficientExcess_zero/one_eq`, given `H3`):
  for `0 < r < 1`, the zeroth and first coefficient excesses plus `∫ (D r)⁺ dμ` are at most
  the scalar remainder plus `∫ (D r)⁻ dμ`; and the length of `F 0` is finite.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1

/-- Vanishing negative part (Zhang, `tendsto_negative_boundary_average`, `n = 4`). -/
def H1 : Prop := ∀ F : ℂ → ℂ[X],
    (∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = 4 ∧
      (F β).coeff ((F β).natDegree - 1) = 0) →
    (∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((F β ^ 2 % (F β).derivative).coeff j) β) →
    (∀ ζ, (F 0).derivative.eval ζ = 0 → ‖(F 0).eval ζ‖ = 1) →
    let μ : Measure ℂ := (ENNReal.ofReal (2 * Real.pi))⁻¹ • (μH[1] : Measure ℂ).restrict (sphere 0 1)
    let a : ℂ → ℝ := fun β => (1 - ‖β‖ ^ 2) ^ ((4 : ℕ) : ℝ)⁻¹
    let S : ℂ → ℂ[X] := fun β => C (((a β : ℂ))⁻¹ ^ (F β).natDegree)⁻¹ *
      (F β).comp (C (a β : ℂ)⁻¹ * X + C 0) - C (star β)
    let D : ℝ → ℂ → ℝ := fun r ξ => (1 - r ^ 2) ^ (-((4 : ℕ) : ℝ)⁻¹) *
      ((Erdos114.lemniscateLength (X ^ 4 - 1)).toReal -
        (Erdos114.lemniscateLength (S ((r : ℂ) * ξ))).toReal)
    Tendsto (fun k : ℕ => ∫⁻ ξ, ENNReal.ofReal (-D (1 - 1 / ((k : ℝ) + 2)) ξ) ∂μ) atTop (𝓝 0)

/-- Probability, measurability and a.e. convergence (Zhang, `n = 4`). -/
def H2 : Prop := ∀ F : ℂ → ℂ[X],
    (∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = 4 ∧
      (F β).coeff ((F β).natDegree - 1) = 0) →
    (∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((F β ^ 2 % (F β).derivative).coeff j) β) →
    (∀ ζ, (F 0).derivative.eval ζ = 0 → ‖(F 0).eval ζ‖ = 1) →
    let μ : Measure ℂ := (ENNReal.ofReal (2 * Real.pi))⁻¹ • (μH[1] : Measure ℂ).restrict (sphere 0 1)
    let a : ℂ → ℝ := fun β => (1 - ‖β‖ ^ 2) ^ ((4 : ℕ) : ℝ)⁻¹
    let S : ℂ → ℂ[X] := fun β => C (((a β : ℂ))⁻¹ ^ (F β).natDegree)⁻¹ *
      (F β).comp (C (a β : ℂ)⁻¹ * X + C 0) - C (star β)
    let D : ℝ → ℂ → ℝ := fun r ξ => (1 - r ^ 2) ^ (-((4 : ℕ) : ℝ)⁻¹) *
      ((Erdos114.lemniscateLength (X ^ 4 - 1)).toReal -
        (Erdos114.lemniscateLength (S ((r : ℂ) * ξ))).toReal)
    IsProbabilityMeasure μ ∧ (∀ r : ℝ, 0 ≤ r → r < 1 → AEMeasurable (D r) μ) ∧
      ∀ᵐ ξ ∂μ, Tendsto (fun k : ℕ => ENNReal.ofReal (D (1 - 1 / ((k : ℝ) + 2)) ξ)) atTop
        (𝓝 (liminf (fun k : ℕ => ENNReal.ofReal (D (1 - 1 / ((k : ℝ) + 2)) ξ)) atTop))

/-- Weighted lemniscate length (Zhang, `weighted_lemniscate_length_ge_leadingCoeff`). -/
def H3 : Prop := ∀ p B : ℂ[X], p.Monic → 0 < p.natDegree →
    (∀ ζ, p.derivative.eval ζ = 0 → ‖p.eval ζ‖ ≤ 1) →
    ENNReal.ofReal (2 * Real.pi * ‖B.leadingCoeff‖ ^ 2) ≤
      ∫⁻ z in Erdos114.lemniscate p, ENNReal.ofReal (‖B.eval z‖ ^ 2) ∂(μH[1] : Measure ℂ)

/-- Mass balance before the boundary, given the weighted length bound (Zhang,
`mass_balance_before_boundary`, `n = 4`, coefficients 0 and 1). -/
def H4 : Prop := (∀ p B : ℂ[X], p.Monic → 0 < p.natDegree →
      (∀ ζ, p.derivative.eval ζ = 0 → ‖p.eval ζ‖ ≤ 1) →
      ENNReal.ofReal (2 * Real.pi * ‖B.leadingCoeff‖ ^ 2) ≤
        ∫⁻ z in Erdos114.lemniscate p, ENNReal.ofReal (‖B.eval z‖ ^ 2) ∂(μH[1] : Measure ℂ)) →
    ∀ F : ℂ → ℂ[X],
    (∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = 4 ∧
      (F β).coeff ((F β).natDegree - 1) = 0) →
    (∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((F β ^ 2 % (F β).derivative).coeff j) β) →
    (∀ ζ, (F 0).derivative.eval ζ = 0 → ‖(F 0).eval ζ‖ = 1) →
    let μ : Measure ℂ := (ENNReal.ofReal (2 * Real.pi))⁻¹ • (μH[1] : Measure ℂ).restrict (sphere 0 1)
    let a : ℂ → ℝ := fun β => (1 - ‖β‖ ^ 2) ^ ((4 : ℕ) : ℝ)⁻¹
    let S : ℂ → ℂ[X] := fun β => C (((a β : ℂ))⁻¹ ^ (F β).natDegree)⁻¹ *
      (F β).comp (C (a β : ℂ)⁻¹ * X + C 0) - C (star β)
    let D : ℝ → ℂ → ℝ := fun r ξ => (1 - r ^ 2) ^ (-((4 : ℕ) : ℝ)⁻¹) *
      ((Erdos114.lemniscateLength (X ^ 4 - 1)).toReal -
        (Erdos114.lemniscateLength (S ((r : ℂ) * ξ))).toReal)
    Erdos114.lemniscateLength (F 0) ≠ ⊤ ∧ ∀ r : ℝ, 0 < r → r < 1 →
      ENNReal.ofReal ((Erdos114.lemniscateLength (F 0)).toReal - 2 * Real.pi) +
          ENNReal.ofReal (r ^ 2) * ENNReal.ofReal ((∫⁻ z in Erdos114.lemniscate (F 0),
            ENNReal.ofReal (‖(C (1 / 2 : ℂ) * (F 0 ^ 2 / (F 0).derivative).derivative).eval z‖ ^ 2)
              ∂(μH[1] : Measure ℂ)).toReal -
            2 * Real.pi * ((((4 : ℕ) : ℝ) + 1) / (2 * ((4 : ℕ) : ℝ))) ^ 2) +
          ∫⁻ ξ, ENNReal.ofReal (D r ξ) ∂μ ≤
        ENNReal.ofReal ((1 - r ^ 2) ^ (-((4 : ℕ) : ℝ)⁻¹)) * Erdos114.lemniscateLength (X ^ 4 - 1) -
          ∑' j : ℕ, ENNReal.ofReal (r ^ (2 * j)) * ENNReal.ofReal (2 * Real.pi *
            ((ascPochhammer ℝ j).eval ((((4 : ℕ) : ℝ) + 1) / (2 * ((4 : ℕ) : ℝ))) /
              (j.factorial : ℝ)) ^ 2) +
          ∫⁻ ξ, ENNReal.ofReal (-D r ξ) ∂μ

/-- Fatou's lemma with a vanishing negative part (Zhang, `fatou_mass_of_vanishing_negative`). -/
theorem fatou_mass {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    (A B N : ℕ → ℝ≥0∞) (a b : ℝ≥0∞) (f : ℕ → Y → ℝ≥0∞) (g : Y → ℝ≥0∞)
    (hA : Tendsto A atTop (𝓝 a)) (hB : Tendsto B atTop (𝓝 b))
    (hN : Tendsto N atTop (𝓝 0))
    (hm : ∀ k, AEMeasurable (f k) μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun k => f k x) atTop (𝓝 (g x)))
    (hbound : ∀ᶠ k in atTop, A k + ∫⁻ x, f k x ∂μ ≤ B k + N k) :
    a + ∫⁻ x, g x ∂μ ≤ b := by
  let H (k : ℕ) (x : Y) := A k + f k x
  have hHm (k : ℕ) : AEMeasurable (H k) μ := aemeasurable_const.add (hm k)
  have hFatou : (∫⁻ x, a + g x ∂μ) ≤ liminf (fun k => ∫⁻ x, H k x ∂μ) atTop := by
    apply le_trans ?_ (lintegral_liminf_le' hHm)
    apply lintegral_mono_ae
    filter_upwards [hlim] with x hx
    exact ((hA.add hx).liminf_eq).symm.le
  have hconst (c : ℝ≥0∞) (h : Y → ℝ≥0∞) :
      (∫⁻ x, c + h x ∂μ) = c + ∫⁻ x, h x ∂μ := by
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  rw [hconst] at hFatou
  have hupper : liminf (fun k => ∫⁻ x, H k x ∂μ) atTop ≤ b := by
    have hmono : (fun k => ∫⁻ x, H k x ∂μ) ≤ᶠ[atTop] (fun k => B k + N k) := by
      filter_upwards [hbound] with k hk
      simpa only [H, hconst] using hk
    have H' := liminf_le_liminf hmono
    have ht : Tendsto (fun k => B k + N k) atTop (𝓝 b) := by
      simpa only [add_zero] using hB.add hN
    exact H'.trans_eq ht.liminf_eq
  exact hFatou.trans hupper

/-- `r_k = 1 - 1/(k+2) → 1`. -/
theorem tendsto_radius : Tendsto (fun k : ℕ => 1 - 1 / ((k : ℝ) + 2)) atTop (𝓝 1) := by
  have H := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 2)
  have H' := (tendsto_const_nhds (x := (1 : ℝ))).sub H
  simp only [sub_zero] at H'
  refine H'.congr fun k => ?_
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat]

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro hneg hae hW hbal F hF hder hcv B hB μ a S D
  have N : Tendsto (fun k : ℕ => ∫⁻ ξ, ENNReal.ofReal (-D (1 - 1 / ((k : ℝ) + 2)) ξ) ∂μ)
      atTop (𝓝 0) := hneg F hF hder hcv
  obtain ⟨hprob, hmeas, hlim⟩ : IsProbabilityMeasure μ ∧
      (∀ r : ℝ, 0 ≤ r → r < 1 → AEMeasurable (D r) μ) ∧
      ∀ᵐ ξ ∂μ, Tendsto (fun k : ℕ => ENNReal.ofReal (D (1 - 1 / ((k : ℝ) + 2)) ξ)) atTop
        (𝓝 (liminf (fun k : ℕ => ENNReal.ofReal (D (1 - 1 / ((k : ℝ) + 2)) ξ)) atTop)) :=
    hae F hF hder hcv
  set e1 : ℝ≥0∞ := ENNReal.ofReal ((∫⁻ z in Erdos114.lemniscate (F 0),
      ENNReal.ofReal (‖(C (1 / 2 : ℂ) * (F 0 ^ 2 / (F 0).derivative).derivative).eval z‖ ^ 2)
        ∂(μH[1] : Measure ℂ)).toReal -
      2 * Real.pi * ((((4 : ℕ) : ℝ) + 1) / (2 * ((4 : ℕ) : ℝ))) ^ 2) with he1
  set e0 : ℝ≥0∞ := ENNReal.ofReal ((Erdos114.lemniscateLength (F 0)).toReal - 2 * Real.pi)
    with he0
  obtain ⟨hfin, hbal'⟩ : Erdos114.lemniscateLength (F 0) ≠ ⊤ ∧ ∀ r : ℝ, 0 < r → r < 1 →
      e0 + ENNReal.ofReal (r ^ 2) * e1 + ∫⁻ ξ, ENNReal.ofReal (D r ξ) ∂μ ≤
        ENNReal.ofReal ((1 - r ^ 2) ^ (-((4 : ℕ) : ℝ)⁻¹)) * Erdos114.lemniscateLength (X ^ 4 - 1) -
          ∑' j : ℕ, ENNReal.ofReal (r ^ (2 * j)) * ENNReal.ofReal (2 * Real.pi *
            ((ascPochhammer ℝ j).eval ((((4 : ℕ) : ℝ) + 1) / (2 * ((4 : ℕ) : ℝ))) /
              (j.factorial : ℝ)) ^ 2) +
          ∫⁻ ξ, ENNReal.ofReal (-D r ξ) ∂μ :=
    hbal hW F hF hder hcv
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hp0 := hF 0 h0
  -- the length of `F 0` is at least `2π`
  have hW1 := hW (F 0) 1 hp0.1 (by rw [hp0.2.1]; norm_num) (fun ζ hζ => (hcv ζ hζ).le)
  simp only [leadingCoeff_one, norm_one, one_pow, mul_one, eval_one, ENNReal.ofReal_one,
    setLIntegral_const, one_mul] at hW1
  have h2pi : 2 * Real.pi ≤ (Erdos114.lemniscateLength (F 0)).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hfin).mp hW1
  have hLL : Erdos114.lemniscateLength (F 0) = ENNReal.ofReal (2 * Real.pi) + e0 := by
    rw [he0, ← ENNReal.ofReal_add Real.two_pi_pos.le (by linarith),
      show 2 * Real.pi + ((Erdos114.lemniscateLength (F 0)).toReal - 2 * Real.pi) =
        (Erdos114.lemniscateLength (F 0)).toReal by ring, ENNReal.ofReal_toReal hfin]
  -- Fatou along `r_k`
  have hr (k : ℕ) : 0 < 1 - 1 / ((k : ℝ) + 2) ∧ 1 - 1 / ((k : ℝ) + 2) < 1 := by
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    have hk1 : 1 / ((k : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    exact ⟨by linarith, by linarith⟩
  have hA : Tendsto (fun k : ℕ => e0 + ENNReal.ofReal ((1 - 1 / ((k : ℝ) + 2)) ^ 2) * e1)
      atTop (𝓝 (e0 + e1)) := by
    have ht := (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_radius.pow 2)
    have ht' := ENNReal.Tendsto.mul_const ht (Or.inr (show e1 ≠ ⊤ from ENNReal.ofReal_ne_top))
    simp only [one_pow, ENNReal.ofReal_one, one_mul] at ht'
    exact tendsto_const_nhds.add ht'
  have H := fatou_mass μ _ _ _ _ _
    (fun k ξ => ENNReal.ofReal (D (1 - 1 / ((k : ℝ) + 2)) ξ))
    (fun ξ => liminf (fun k : ℕ => ENNReal.ofReal (D (1 - 1 / ((k : ℝ) + 2)) ξ)) atTop)
    hA hB N (fun k => (hmeas _ (hr k).1.le (hr k).2).ennreal_ofReal) hlim
    (Eventually.of_forall fun k => hbal' _ (hr k).1 (hr k).2)
  calc Erdos114.lemniscateLength (F 0) + e1 +
        ∫⁻ ξ, liminf (fun k : ℕ => ENNReal.ofReal (D (1 - 1 / ((k : ℝ) + 2)) ξ)) atTop ∂μ
      = ENNReal.ofReal (2 * Real.pi) + ((e0 + e1) +
        ∫⁻ ξ, liminf (fun k : ℕ => ENNReal.ofReal (D (1 - 1 / ((k : ℝ) + 2)) ξ)) atTop ∂μ) := by
        rw [hLL]; ring
    _ ≤ ENNReal.ofReal (2 * Real.pi) + B := by gcongr

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
