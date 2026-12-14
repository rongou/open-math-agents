import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H3_R1
import Mathlib

/-!
Reduction of Erdos 114 step R1.H2.R1.H4.R2.H4.R1.H3.R1.H1 (`prop:new-mass` with the collinear
line bound, and the first exterior coefficient on a disk, degrees 16 through 27).

Follows Zhang (arXiv:2611.12830) and the Lean development `EHP` (`collinear_circle_mass`,
`disk_first_exterior_energy_of_bound`). Write E(q) for the first source-coefficient excess
`∫_{|q| = 1} |(1/2) (q^2 / q')'|^2 dμH[1] - 2π ((n + 1) / (2n))^2`, b = (1 - 1/n)/2, and
U_n = 2π - 2π Γ(-1/n) / Γ(b)^2 (eq:universal-constant). Each hypothesis is a single theorem of
`EHP`, stated with Mathlib notions only.
- H1 (line normalization, `collinear_line_deficit_of_diameter`): a bound L for the affine line
  deficit of centered polynomials with collinear critical values of diameter 2 gives, by an
  affine rescaling, the bound L (diam / 2)^(1/n) for every diameter.
- H2 (Möbius boundary mass, `length_add_first_excess_diameter_le_of_line_bound`): under such a
  line bound with L ≥ 0, a centered monic q with critical values on the unit circle has
  length(q) + E(q) + L (diam / 2)^(1/n) at most U_n.
- H3 (first exterior coefficient, `disk_exterior_coefficient_lower` and
  `first_exterior_coefficient_energy`, with the universal length bound as an explicit premise B
  in place of `length_le_mobiusUniversalBound`): if every monic polynomial of degree n has length
  at most B, a monic q with critical values in the closed unit disk has a number y ≥ 0 (the norm
  of the degree-n exterior coefficient) with 2π b^2 y^2 ≤ E(q) and b |c| - K ρ ≤ y for every
  disk D(c, ρ), ρ ≤ 1, containing the critical values and every K ≥ 0 with B / (2π) - 1 ≤ K^2.
- H4 (`exists_length_maximizer_on_unit_circle`): some centered monic polynomial of degree n with
  critical values on the unit circle has maximal lemniscate length.
The main theorem gets the line bound from H1, the universal length bound U_n from H4 and H2
(applied to the maximizer), and then E and y from H2 and H3.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H3_R1_H1_R1

open Polynomial MeasureTheory Filter Metric Set
open scoped ENNReal

/-- Line normalization (Zhang `collinear_line_deficit_of_diameter`). -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ L : ℝ,
    (∀ F : ℂ[X], F.Monic → F.natDegree = n → F.coeff (n-1) = 0 →
      Metric.diam (F.eval '' {z | F.derivative.IsRoot z}) = 2 →
      ∀ w u : ℂ, ‖u‖ = 1 →
        F.eval '' {z | F.derivative.IsRoot z} ⊆ Set.range (fun t : ℝ => w+u*(t:ℂ)) →
        L < limUnder atTop (fun R : ℝ => 2*(n:ℝ)*R -
          (μH[1] (F.eval ⁻¹' ((fun t : ℝ => w+u*(t:ℂ)) ''
            Set.Icc (-(R^n)) (R^n)))).toReal)) →
    ∀ p : ℂ[X], p.Monic → p.natDegree = n → p.coeff (n-1) = 0 →
      (∃ x y : ℂ, p.derivative.IsRoot x ∧ p.derivative.IsRoot y ∧ p.eval x ≠ p.eval y) →
      ∀ w u : ℂ, ‖u‖ = 1 →
        p.eval '' {z | p.derivative.IsRoot z} ⊆ Set.range (fun t : ℝ => w+u*(t:ℂ)) →
        L * (Metric.diam (p.eval '' {z | p.derivative.IsRoot z}) / 2) ^ (n:ℝ)⁻¹ ≤
          limUnder atTop (fun R : ℝ => 2*(n:ℝ)*R -
            (μH[1] (p.eval ⁻¹' ((fun t : ℝ => w+u*(t:ℂ)) ''
              Set.Icc (-(R^n)) (R^n)))).toReal)

/-- Möbius boundary mass with the first excess and a line-deficit bound
(Zhang `length_add_first_excess_diameter_le_of_line_bound`). -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ L : ℝ, 0 ≤ L →
    (∀ p : ℂ[X], p.Monic → p.natDegree = n → p.coeff (n-1) = 0 →
      (∃ x y : ℂ, p.derivative.IsRoot x ∧ p.derivative.IsRoot y ∧ p.eval x ≠ p.eval y) →
      ∀ w u : ℂ, ‖u‖ = 1 →
        p.eval '' {z | p.derivative.IsRoot z} ⊆ Set.range (fun t : ℝ => w+u*(t:ℂ)) →
        L * (Metric.diam (p.eval '' {z | p.derivative.IsRoot z}) / 2) ^ (n:ℝ)⁻¹ ≤
          limUnder atTop (fun R : ℝ => 2*(n:ℝ)*R -
            (μH[1] (p.eval ⁻¹' ((fun t : ℝ => w+u*(t:ℂ)) ''
              Set.Icc (-(R^n)) (R^n)))).toReal)) →
    ∀ q : ℂ[X], q.Monic → q.natDegree = n → q.coeff (n-1) = 0 →
      (∀ z : ℂ, q.derivative.IsRoot z → ‖q.eval z‖ = 1) →
      Erdos114.lemniscateLength q +
          ENNReal.ofReal ((∫⁻ z in Erdos114.lemniscate q, ENNReal.ofReal
              (‖(C (1 / 2 : ℂ) * (q ^ 2 / q.derivative).derivative).eval z‖ ^ 2)
              ∂(μH[1] : Measure ℂ)).toReal - 2 * Real.pi * (((n : ℝ) + 1) / (2 * n)) ^ 2) +
          ENNReal.ofReal (L * (Metric.diam (q.eval '' {z | q.derivative.IsRoot z}) / 2) ^
            (n:ℝ)⁻¹) ≤
        ENNReal.ofReal (2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (n : ℝ))) /
          Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2)

/-- First exterior coefficient on a disk, with a length bound B for all monic polynomials of
degree n (Zhang `disk_exterior_coefficient_lower`, `first_exterior_coefficient_energy`). -/
def H3 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ B : ℝ,
    (∀ p : ℂ[X], p.Monic → p.natDegree = n → Erdos114.lemniscateLength p ≤ ENNReal.ofReal B) →
    ∀ q : ℂ[X], q.Monic → q.natDegree = n →
      (∀ z : ℂ, q.derivative.IsRoot z → ‖q.eval z‖ ≤ 1) →
      ∃ y : ℝ, 0 ≤ y ∧
        2 * Real.pi * ((1 - 1 / (n : ℝ)) / 2) ^ 2 * y ^ 2 ≤
          (∫⁻ z in Erdos114.lemniscate q, ENNReal.ofReal
              (‖(C (1 / 2 : ℂ) * (q ^ 2 / q.derivative).derivative).eval z‖ ^ 2)
              ∂(μH[1] : Measure ℂ)).toReal - 2 * Real.pi * (((n : ℝ) + 1) / (2 * n)) ^ 2 ∧
        ∀ (c : ℂ) (ρ K : ℝ), 0 < ρ → ρ ≤ 1 →
          (∀ z : ℂ, q.derivative.IsRoot z → ‖q.eval z - c‖ ≤ ρ) → 0 ≤ K →
          B / (2 * Real.pi) - 1 ≤ K ^ 2 →
          (1 - 1 / (n : ℝ)) / 2 * ‖c‖ - K * ρ ≤ y

/-- A length maximizer with critical values on the unit circle
(Zhang `exists_length_maximizer_on_unit_circle`). -/
def H4 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ q : ℂ[X], q.Monic ∧ q.natDegree = n ∧ q.coeff (n-1) = 0 ∧
    (∀ z : ℂ, q.derivative.IsRoot z → ‖q.eval z‖ = 1) ∧
    ∀ p : ℂ[X], p.Monic → p.natDegree = n →
      Erdos114.lemniscateLength p ≤ Erdos114.lemniscateLength q

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4 n hn hn' hline q hq hd hc hu _
  have hn2 : 2 ≤ n := by omega
  have hL0 : (0 : ℝ) ≤ (if n = 16 then (21/25:ℝ) else 49/60) := by
    split_ifs <;> norm_num
  have hl := h1 n hn2 _ hline
  -- The universal length bound U_n, from the maximizer.
  obtain ⟨Q, hQ, hQd, hQc, hQu, hQmax⟩ := h4 n hn2
  have hQmass := h2 n hn2 _ hL0 hl Q hQ hQd hQc hQu
  have hUB : ∀ p : ℂ[X], p.Monic → p.natDegree = n →
      Erdos114.lemniscateLength p ≤ ENNReal.ofReal (2 * Real.pi - 2 * Real.pi *
        Real.Gamma (-(1 / (n : ℝ))) / Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2) :=
    fun p hp hpd => (hQmax p hp hpd).trans ((le_add_right (le_add_right le_rfl)).trans hQmass)
  obtain ⟨y, hy0, hyE, hdisk⟩ := h3 n hn2 _ hUB q hq hd (fun z hz => (hu z hz).le)
  refine ⟨_, y, hy0, hyE, h2 n hn2 _ hL0 hl q hq hd hc hu, ?_⟩
  intro c ρ K hρ hρ1 hball hK hKH
  apply hdisk c ρ K hρ hρ1 hball hK
  set r := Real.Gamma (-(1 / (n : ℝ))) / Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2 with hr
  have h2pi : (2 * Real.pi) ≠ 0 := by positivity
  have hU : (2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (n : ℝ))) /
      Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2) / (2 * Real.pi) - 1 = -r := by
    rw [mul_div_assoc, ← hr]
    field_simp
    ring
  rw [hU]
  exact hKH

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H3_R1_H1_R1
