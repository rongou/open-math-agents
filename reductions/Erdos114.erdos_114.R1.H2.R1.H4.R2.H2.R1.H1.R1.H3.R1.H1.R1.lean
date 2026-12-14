import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H1_R1_H3_R1
import Mathlib

open Polynomial Complex Metric Set MeasureTheory Filter Topology
open scoped ENNReal

/-!
# Universal length bound for monic quartics: maximizer, flow, boundary mass

Splits step `H1` of `R1.H2.R1.H4.R2.H2.R1.H1.R1.H3.R1` (Zhang's
`length_le_mobiusUniversalBound` at `n = 4`, arXiv:2611.12830) into the three ingredients of
its proof: a length maximizer `q` among monic quartics, centered, with all critical values on
the unit circle; the Möbius polynomial flow `F` started at `q`; and the boundary mass bound for
that flow. `H1` and `H2` are stated exactly as in `R1.H2.R1.H4.R2.H2.R1.H2.R1.H2.R1`.

* `H1` (`exists_global_mobius_polynomial_flow`, `n = 4`).
* `H2` (`mobius_boundary_mass`, `n = 4`, first excess only): length plus nonnegative terms is at
  most `2π - 2π Γ(-1/4) / Γ(3/8)^2`.
* `H3` (`exists_length_maximizer_on_unit_circle`, `n = 4`).
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H1_R1_H3_R1_H1_R1

/-- Global Möbius polynomial flow (Zhang, `exists_global_mobius_polynomial_flow`, `n = 4`). -/
def H1 : Prop := ∀ p : ℂ[X], p.Monic → p.natDegree = 4 → p.coeff (p.natDegree - 1) = 0 →
    (∀ ζ, p.derivative.eval ζ = 0 → ‖p.eval ζ‖ ≤ 1) →
    ∃ F : ℂ → ℂ[X], F 0 = p ∧
      (∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = 4 ∧
        (F β).coeff ((F β).natDegree - 1) = 0) ∧
      (∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
        ((F β ^ 2 % (F β).derivative).coeff j) β)

/-- Möbius boundary mass (Zhang, `mobius_boundary_mass`, `n = 4`, first excess only). -/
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
    Erdos114.lemniscateLength (F 0) +
        ENNReal.ofReal ((∫⁻ z in Erdos114.lemniscate (F 0), ENNReal.ofReal
          (‖(C (1 / 2 : ℂ) * (F 0 ^ 2 / (F 0).derivative).derivative).eval z‖ ^ 2)
            ∂(μH[1] : Measure ℂ)).toReal -
          2 * Real.pi * ((((4 : ℕ) : ℝ) + 1) / (2 * ((4 : ℕ) : ℝ))) ^ 2) +
        ∫⁻ ξ, liminf (fun k : ℕ => ENNReal.ofReal (D (1 - 1 / ((k : ℝ) + 2)) ξ)) atTop ∂μ ≤
      ENNReal.ofReal (2 * Real.pi) + ENNReal.ofReal ((-2 * Real.pi) *
        (Real.Gamma (-((4 : ℕ) : ℝ)⁻¹) /
          Real.Gamma (1 - (((4 : ℕ) : ℝ) + 1) / (2 * ((4 : ℕ) : ℝ))) ^ 2))

/-- A length maximizer among monic quartics, centered, with critical values on the unit circle
(Zhang, `exists_length_maximizer_on_unit_circle`, `n = 4`). -/
def H3 : Prop := ∃ p : ℂ[X], p.Monic ∧ p.natDegree = 4 ∧ p.coeff (p.natDegree - 1) = 0 ∧
    (∀ ζ, p.derivative.eval ζ = 0 → ‖p.eval ζ‖ = 1) ∧
    ∀ q : ℂ[X], q.Monic → q.natDegree = 4 →
      μH[1] {z : ℂ | ‖q.eval z‖ = 1} ≤ μH[1] {z : ℂ | ‖p.eval z‖ = 1}

/-- `Γ(-1/4) < 0` (Zhang, `gamma_negative_inverse_degree` at `n = 4`). -/
theorem gamma_neg_inv_four : Real.Gamma (-((4 : ℕ) : ℝ)⁻¹) < 0 := by
  have hx : 0 < ((4 : ℕ) : ℝ)⁻¹ := by norm_num
  have hx1 : ((4 : ℕ) : ℝ)⁻¹ < 1 := by norm_num
  have hpos := Real.Gamma_pos_of_pos (show 0 < 1 - ((4 : ℕ) : ℝ)⁻¹ by linarith)
  have hrec := Real.Gamma_add_one (neg_ne_zero.mpr hx.ne')
  rw [show -((4 : ℕ) : ℝ)⁻¹ + 1 = 1 - ((4 : ℕ) : ℝ)⁻¹ by ring] at hrec
  rw [hrec] at hpos
  nlinarith

theorem main : H1 → H2 → H3 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H1_R1_H3_R1.H1 := by
  intro hflow hmass hmax p hp hd
  obtain ⟨q, hq, hdq, hcq, hcv, hm⟩ := hmax
  obtain ⟨F, hF0, hF, hder⟩ := hflow q hq hdq hcq (fun ζ h => (hcv ζ h).le)
  have H := hmass F hF hder (by rw [hF0]; exact hcv)
  dsimp only at H
  have hq1 : μH[1] {z : ℂ | ‖q.eval z‖ = 1} ≤ ENNReal.ofReal (2 * Real.pi) +
      ENNReal.ofReal ((-2 * Real.pi) * (Real.Gamma (-((4 : ℕ) : ℝ)⁻¹) /
        Real.Gamma (1 - (((4 : ℕ) : ℝ) + 1) / (2 * ((4 : ℕ) : ℝ))) ^ 2)) := by
    refine le_trans ?_ H
    have he : μH[1] {z : ℂ | ‖q.eval z‖ = 1} = Erdos114.lemniscateLength (F 0) := by
      rw [hF0]; rfl
    rw [he]
    exact le_add_right (le_add_right le_rfl)
  have hg : (1 - (((4 : ℕ) : ℝ) + 1) / (2 * ((4 : ℕ) : ℝ))) = (1 - ((4 : ℕ) : ℝ)⁻¹) / 2 := by
    norm_num
  rw [hg] at hq1
  have hX : 0 ≤ (-2 * Real.pi) * (Real.Gamma (-((4 : ℕ) : ℝ)⁻¹) /
      Real.Gamma ((1 - ((4 : ℕ) : ℝ)⁻¹) / 2) ^ 2) :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith [Real.pi_pos])
      (div_nonpos_of_nonpos_of_nonneg gamma_neg_inv_four.le (sq_nonneg _))
  rw [← ENNReal.ofReal_add (by positivity) hX] at hq1
  calc μH[1] {z : ℂ | ‖p.eval z‖ = 1} ≤ μH[1] {z : ℂ | ‖q.eval z‖ = 1} := hm p hp hd
    _ ≤ _ := hq1
    _ = _ := by congr 1; ring

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H1_R1_H3_R1_H1_R1
