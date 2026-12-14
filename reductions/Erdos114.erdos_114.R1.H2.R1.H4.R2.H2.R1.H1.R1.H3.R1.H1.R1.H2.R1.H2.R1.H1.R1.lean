import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
import Mathlib

open Polynomial Complex Metric Set MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

/-!
# Vanishing negative boundary part: two length facts

Splits step `H1` of `R1.H2.R1.H4.R2.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R1` (Zhang's
`tendsto_negative_boundary_average` at `n = 4`, arXiv:2611.12830) at two independent lemmas.

* `H1` (`exists_uniform_real_length_bound`): lemniscate lengths of monic polynomials of a
  fixed degree are uniformly bounded.
* `H2` (`tendsto_circle_inverse_model_difference`): under coefficient convergence
  `P k → p` and shrinking circles through `0`, the length difference between the inverse
  images under `z ↦ z^n` and under `P k` tends to the affine line deficit of `p`.
* `H3`: `H1` and `H2` imply the vanishing of the negative boundary part.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-- Uniform length bound (Zhang, `exists_uniform_real_length_bound`). -/
def H1 : Prop := ∀ n : ℕ, 0 < n → ∃ C : ℝ, 0 ≤ C ∧
    ∀ p : ℂ[X], p.Monic → p.natDegree = n → (Erdos114.lemniscateLength p).toReal ≤ C

/-- Circle-to-line model difference (Zhang, `tendsto_circle_inverse_model_difference`). -/
def H2 : Prop := ∀ (P : ℕ → ℂ[X]) (p : ℂ[X]), p.Monic → 2 ≤ p.natDegree →
    (∀ k, (P k).Monic) → (∀ k, (P k).natDegree = p.natDegree) →
    (∀ k, (P k).coeff ((P k).natDegree - 1) = 0) →
    (∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j))) →
    ∀ (A : ℕ → ℂ) (a : ℂ), (∀ k, ‖A k‖ = 1) → ‖a‖ = 1 → Tendsto A atTop (𝓝 a) →
    ∀ T : ℕ → ℝ, (∀ k, T k ≠ 0) → Tendsto T atTop (𝓝 0) →
    Tendsto (fun k =>
      (μH[1] ((fun z : ℂ => z ^ p.natDegree) ⁻¹' {w : ℂ | T k * ‖w‖ ^ 2 = 2 * (A k * w).im})).toReal -
      (μH[1] ((P k).eval ⁻¹' {w : ℂ | T k * ‖w‖ ^ 2 = 2 * (A k * w).im})).toReal) atTop
      (𝓝 (limUnder atTop (fun R : ℝ => 2 * p.natDegree * R -
        (μH[1] (p.eval ⁻¹' ((fun t : ℝ => 0 + conj a * (t : ℂ)) ''
          Icc (-(R ^ p.natDegree)) (R ^ p.natDegree)))).toReal)))

/-- The negative boundary part vanishes, given `H1` and `H2` (Zhang,
`tendsto_negative_boundary_average`, `n = 4`). -/
def H3 : Prop := (∀ n : ℕ, 0 < n → ∃ C : ℝ, 0 ≤ C ∧
      ∀ p : ℂ[X], p.Monic → p.natDegree = n → (Erdos114.lemniscateLength p).toReal ≤ C) →
    (∀ (P : ℕ → ℂ[X]) (p : ℂ[X]), p.Monic → 2 ≤ p.natDegree →
      (∀ k, (P k).Monic) → (∀ k, (P k).natDegree = p.natDegree) →
      (∀ k, (P k).coeff ((P k).natDegree - 1) = 0) →
      (∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j))) →
      ∀ (A : ℕ → ℂ) (a : ℂ), (∀ k, ‖A k‖ = 1) → ‖a‖ = 1 → Tendsto A atTop (𝓝 a) →
      ∀ T : ℕ → ℝ, (∀ k, T k ≠ 0) → Tendsto T atTop (𝓝 0) →
      Tendsto (fun k =>
        (μH[1] ((fun z : ℂ => z ^ p.natDegree) ⁻¹' {w : ℂ | T k * ‖w‖ ^ 2 = 2 * (A k * w).im})).toReal -
        (μH[1] ((P k).eval ⁻¹' {w : ℂ | T k * ‖w‖ ^ 2 = 2 * (A k * w).im})).toReal) atTop
        (𝓝 (limUnder atTop (fun R : ℝ => 2 * p.natDegree * R -
          (μH[1] (p.eval ⁻¹' ((fun t : ℝ => 0 + conj a * (t : ℂ)) ''
            Icc (-(R ^ p.natDegree)) (R ^ p.natDegree)))).toReal)))) →
    ∀ F : ℂ → ℂ[X],
    (∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = 4 ∧
      (F β).coeff ((F β).natDegree - 1) = 0) →
    (∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((F β ^ 2 % (F β).derivative).coeff j) β) →
    (∀ ζ, (F 0).derivative.eval ζ = 0 → ‖(F 0).eval ζ‖ = 1) →
    let a : ℂ → ℝ := fun β => (1 - ‖β‖ ^ 2) ^ ((4 : ℕ) : ℝ)⁻¹
    let S : ℂ → ℂ[X] := fun β => C (((a β : ℂ))⁻¹ ^ (F β).natDegree)⁻¹ *
      (F β).comp (C (a β : ℂ)⁻¹ * X + C 0) - C (star β)
    let D : ℝ → ℂ → ℝ := fun r ξ => (1 - r ^ 2) ^ (-((4 : ℕ) : ℝ)⁻¹) *
      ((Erdos114.lemniscateLength (X ^ 4 - 1)).toReal -
        (Erdos114.lemniscateLength (S ((r : ℂ) * ξ))).toReal)
    Tendsto (fun k : ℕ => ∫⁻ ξ, ENNReal.ofReal (-D (1 - 1 / ((k : ℝ) + 2)) ξ)
      ∂((ENNReal.ofReal (2 * Real.pi))⁻¹ • (μH[1] : Measure ℂ).restrict (sphere 0 1)))
      atTop (𝓝 0)

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 F hF hder hcv
  exact h3 h1 h2 F hF hder hcv

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
