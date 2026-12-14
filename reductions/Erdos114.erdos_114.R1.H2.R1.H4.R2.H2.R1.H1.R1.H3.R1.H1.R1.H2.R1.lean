import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H1_R1_H3_R1_H1_R1
import Mathlib

open Polynomial Complex Metric Set MeasureTheory Filter Topology
open scoped ENNReal

/-!
# Möbius boundary mass: scalar limit and boundary mass

Splits step `H2` of `R1.H2.R1.H4.R2.H2.R1.H1.R1.H3.R1.H1.R1` (Zhang's `mobius_boundary_mass` at
`n = 4`, arXiv:2611.12830) into the two halves of its proof.

* `H1` (`scalarMassRemainder_limit`): the scalar remainder
  `(1 - r^2)^(-1/4) · length(X^4 - 1) - Σ_k r^(2k) · 2π c_k^2`, with `c_k = (5/8)_k / k!`,
  tends to `-2π Γ(-1/4) / Γ(3/8)^2` as `r → 1⁻`.
* `H2` (`boundary_mass_with_length_of_scalar_limit`): for a Möbius polynomial flow `F`,
  length plus first excess plus boundary line deficit is at most `2π + B`, whenever the
  scalar remainder along `r_k = 1 - 1/(k+2)` tends to `B`.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1

/-- Scalar remainder limit (Zhang, `scalarMassRemainder_limit`, `n = 4`). -/
def H1 : Prop := Tendsto (fun r : ℝ => ENNReal.ofReal ((1 - r ^ 2) ^ (-((4 : ℕ) : ℝ)⁻¹)) *
      Erdos114.lemniscateLength (X ^ 4 - 1) -
      ∑' k : ℕ, ENNReal.ofReal (r ^ (2 * k)) * ENNReal.ofReal (2 * Real.pi *
        ((ascPochhammer ℝ k).eval ((((4 : ℕ) : ℝ) + 1) / (2 * ((4 : ℕ) : ℝ))) /
          (k.factorial : ℝ)) ^ 2))
    (𝓝[<] 1) (𝓝 (ENNReal.ofReal ((-2 * Real.pi) * (Real.Gamma (-((4 : ℕ) : ℝ)⁻¹) /
      Real.Gamma (1 - (((4 : ℕ) : ℝ) + 1) / (2 * ((4 : ℕ) : ℝ))) ^ 2))))

/-- Boundary mass for a given scalar limit (Zhang,
`boundary_mass_with_length_of_scalar_limit`, `n = 4`, first excess only). -/
def H2 : Prop := ∀ F : ℂ → ℂ[X],
    (∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = 4 ∧
      (F β).coeff ((F β).natDegree - 1) = 0) →
    (∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((F β ^ 2 % (F β).derivative).coeff j) β) →
    (∀ ζ, (F 0).derivative.eval ζ = 0 → ‖(F 0).eval ζ‖ = 1) →
    ∀ B : ℝ≥0∞, Tendsto (fun k : ℕ => ENNReal.ofReal
        ((1 - (1 - 1 / ((k : ℝ) + 2)) ^ 2) ^ (-((4 : ℕ) : ℝ)⁻¹)) *
        Erdos114.lemniscateLength (X ^ 4 - 1) -
        ∑' j : ℕ, ENNReal.ofReal ((1 - 1 / ((k : ℝ) + 2)) ^ (2 * j)) * ENNReal.ofReal
          (2 * Real.pi * ((ascPochhammer ℝ j).eval ((((4 : ℕ) : ℝ) + 1) / (2 * ((4 : ℕ) : ℝ))) /
            (j.factorial : ℝ)) ^ 2)) atTop (𝓝 B) →
    let μ : Measure ℂ := (ENNReal.ofReal (2 * Real.pi))⁻¹ • (μH[1] : Measure ℂ).restrict (sphere 0 1)
    let a : ℂ → ℝ := fun β => (1 - ‖β‖ ^ 2) ^ ((4 : ℕ) : ℝ)⁻¹
    let S : ℂ → ℂ[X] := fun β => C (((a β : ℂ))⁻¹ ^ (F β).natDegree)⁻¹ *
      (F β).comp (C (a β : ℂ)⁻¹ * X + C 0) - C (star β)
    let D : ℝ → ℂ → ℝ := fun r ξ => (1 - r ^ 2) ^ (-((4 : ℕ) : ℝ)⁻¹) *
      ((Erdos114.lemniscateLength (X ^ 4 - 1)).toReal -
        (Erdos114.lemniscateLength (S ((r : ℂ) * ξ))).toReal)
    Erdos114.lemniscateLength (F 0) +
        ENNReal.ofReal ((∫⁻ z in Erdos114.lemniscate (F 0), ENNReal.ofReal
          (‖(C (1 / 2 : ℂ) * (F 0 ^ 2 / (F 0).derivative).derivative).eval z‖ ^ 2)
            ∂(μH[1] : Measure ℂ)).toReal -
          2 * Real.pi * ((((4 : ℕ) : ℝ) + 1) / (2 * ((4 : ℕ) : ℝ))) ^ 2) +
        ∫⁻ ξ, liminf (fun k : ℕ => ENNReal.ofReal (D (1 - 1 / ((k : ℝ) + 2)) ξ)) atTop ∂μ ≤
      ENNReal.ofReal (2 * Real.pi) + B

/-- `r_k = 1 - 1/(k+2)` tends to `1` from below. -/
theorem tendsto_boundary_radius :
    Tendsto (fun k : ℕ => 1 - 1 / ((k : ℝ) + 2)) atTop (𝓝[<] 1) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, Eventually.of_forall fun k => ?_⟩
  · have H := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 2)
    have H' := (tendsto_const_nhds (x := (1 : ℝ))).sub H
    simp only [sub_zero] at H'
    refine H'.congr fun k => ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat]
  · have hk : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    simp only [Set.mem_Iio]
    linarith

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 F hF hder hcv
  exact h2 F hF hder hcv _ (h1.comp tendsto_boundary_radius)

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
