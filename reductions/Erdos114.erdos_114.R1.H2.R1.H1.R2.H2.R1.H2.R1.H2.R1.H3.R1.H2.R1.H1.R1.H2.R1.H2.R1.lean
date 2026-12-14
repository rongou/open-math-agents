import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
Reduction of Erdős Problem 114 step `H4.R2.H3.R1.H1.R1.H3.R1.H1` (universal length bound
`lemniscateLength Q ≤ U_n` for monic `Q` of degree `5 ≤ n ≤ 7`, with
`U_n = 2π - 2π Γ(-1/n) / Γ((1 - 1/n)/2)^2`).

Follows Zhang (arXiv:2611.12830) and the Lean development `EHP`
(`length_le_mobiusUniversalBound`). The three hypotheses are stated for every `n ≥ 2`, with the
same text as the steps `H4.R2.H4.R1.H3.R1.H1.R1.H2.R1.H1`, `H4.R2.H4.R1.H3.R1.H1.R1.H2.R1.H2` and
`H4.R2.H4.R1.H3.R1.H1.R1.H4`, so the proofs of those steps apply unchanged.
- H1 (`exists_global_mobius_polynomial_flow`): a centered monic polynomial of degree n with
  critical values in the closed unit disk is the time-0 member of a Möbius polynomial flow F on
  the unit disk.
- H2 (`mobius_boundary_mass_bound`, first excess term only): along such a flow whose time-0 member
  has its critical values on the unit circle, length(F 0) + E(F 0) + the mean boundary deficit is
  at most U_n.
- H3 (`exists_length_maximizer_on_unit_circle`): some centered monic polynomial of degree n with
  critical values on the unit circle has maximal lemniscate length.
The main theorem applies H2 to the flow (H1) of the maximizer (H3) and drops the two nonnegative
terms.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1

open Polynomial MeasureTheory Filter Metric Set
open scoped ENNReal

/-- The Möbius polynomial flow (Zhang `exists_global_mobius_polynomial_flow`). -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ p : ℂ[X], p.Monic → p.natDegree = n → p.coeff (n-1) = 0 →
    (∀ z : ℂ, p.derivative.IsRoot z → ‖p.eval z‖ ≤ 1) →
    ∃ F : ℂ → ℂ[X], F 0 = p ∧
      (∀ β ∈ ball (0:ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ (F β).coeff (n-1) = 0) ∧
      ∀ j : ℕ, ∀ β ∈ ball (0:ℂ) 1, HasDerivAt (fun t => (F t).coeff j)
        (((F β) ^ 2 % (F β).derivative).coeff j) β

/-- Boundary mass bound along the flow, keeping the first coefficient excess
(Zhang `mobius_boundary_mass_bound`). -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ F : ℂ → ℂ[X],
    (∀ β ∈ ball (0:ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ (F β).coeff (n-1) = 0) →
    (∀ j : ℕ, ∀ β ∈ ball (0:ℂ) 1, HasDerivAt (fun t => (F t).coeff j)
      (((F β) ^ 2 % (F β).derivative).coeff j) β) →
    (∀ z : ℂ, (F 0).derivative.IsRoot z → ‖(F 0).eval z‖ = 1) →
    ∀ N : ℝ → ℂ → ℝ, (∀ r ξ, N r ξ = (1 - r ^ 2) ^ (-(n:ℝ)⁻¹) *
      ((Erdos114.lemniscateLength (X ^ n - 1)).toReal - (Erdos114.lemniscateLength
        (C ((((1 - ‖(r:ℂ) * ξ‖ ^ 2) ^ (n:ℝ)⁻¹ : ℝ) : ℂ)⁻¹ ^ (F ((r:ℂ) * ξ)).natDegree)⁻¹ *
          (F ((r:ℂ) * ξ)).comp (C (((1 - ‖(r:ℂ) * ξ‖ ^ 2) ^ (n:ℝ)⁻¹ : ℝ) : ℂ)⁻¹ * X + C 0) -
          C (star ((r:ℂ) * ξ)))).toReal)) →
    Erdos114.lemniscateLength (F 0) +
        ENNReal.ofReal ((∫⁻ z in Erdos114.lemniscate (F 0), ENNReal.ofReal
          (‖(C (1 / 2 : ℂ) * ((F 0) ^ 2 / (F 0).derivative).derivative).eval z‖ ^ 2)
          ∂(μH[1] : Measure ℂ)).toReal - 2 * Real.pi * (((n : ℝ) + 1) / (2 * n)) ^ 2) +
        ∫⁻ ξ, liminf (fun k : ℕ => ENNReal.ofReal (N (1 - 1 / ((k:ℝ) + 2)) ξ)) atTop
          ∂((ENNReal.ofReal (2 * Real.pi))⁻¹ • (μH[1] : Measure ℂ).restrict (sphere (0:ℂ) 1)) ≤
      ENNReal.ofReal (2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (n : ℝ))) /
        Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2)

/-- A length maximizer with critical values on the unit circle
(Zhang `exists_length_maximizer_on_unit_circle`). -/
def H3 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ q : ℂ[X], q.Monic ∧ q.natDegree = n ∧ q.coeff (n-1) = 0 ∧
    (∀ z : ℂ, q.derivative.IsRoot z → ‖q.eval z‖ = 1) ∧
    ∀ p : ℂ[X], p.Monic → p.natDegree = n →
      Erdos114.lemniscateLength p ≤ Erdos114.lemniscateLength q

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro hflow hmass hmax n _hn28 q_in hq_in hdq_in _hcv_in _hdiff_in
  obtain ⟨q, hq, hdq, hcq, hcv, hm⟩ := hmax n (by omega)
  obtain ⟨F, hF0, hF, hder⟩ := hflow n (by omega) q hq hdq hcq (fun z hz => (hcv z hz).le)
  subst hF0
  have H := hmass n (by omega) F hF hder hcv _ (fun _ _ => rfl)
  exact (hm q_in hq_in hdq_in).trans ((le_add_right (le_add_right le_rfl)).trans H)

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
