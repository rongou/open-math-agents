import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H3_R1
import Mathlib

/-!
Reduction of Erdos 114 step R1.H2.R1.H4.R2.H4.R1.H3.R1.H1.R1.H2 (the Möbius boundary mass with the
first coefficient excess and the collinear line bound, `prop:new-mass`).

Follows Zhang (arXiv:2611.12830) and the Lean development `EHP`
(`length_add_first_excess_diameter_le_of_line_bound`). A centered monic q of degree n with critical
values on the unit circle is the time-0 member of a Möbius polynomial flow F on the unit disk
(each F β monic, centered, of degree n, with coefficient velocity (F β)^2 mod (F β)'). For r < 1 and
|ξ| = 1, N(r, ξ) is the renormalized length deficit (1 - r^2)^(-1/n) (length(X^n - 1) - length of
F(rξ) rescaled by s = (1 - |rξ|^2)^(1/n) and translated by the conjugate of rξ). The boundary
deficit is the liminf of N along r_k = 1 - 1/(k + 2), averaged over normalized arclength on the
unit circle.
- H1 (`exists_global_mobius_polynomial_flow`): the flow exists for every centered monic polynomial
  of degree n with critical values in the closed unit disk.
- H2 (`mobius_boundary_mass_bound`, first excess term only): length(F 0) + E(F 0) + the mean
  boundary deficit is at most U_n = 2π - 2π Γ(-1/n) / Γ((1 - 1/n)/2)^2.
- H3 (`mean_boundary_deficit_of_line_bound`): under the line bound with L ≥ 0, two distinct
  critical values v₁, v₂ of F 0 give L (|v₁ - v₂| / 2)^(1/n) ≤ the mean boundary deficit.
The main theorem takes the flow of q, a diameter pair of the finite set of critical values, and
adds the two bounds.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1

open Polynomial MeasureTheory Filter Metric Set
open scoped ENNReal

private lemma diam_pair (S : Set ℂ) (hS : IsCompact S) (hne : S.Nonempty) :
    ∃ v₁ ∈ S, ∃ v₂ ∈ S, ‖v₁ - v₂‖ = Metric.diam S := by
  obtain ⟨v, hv, hmax⟩ := (hS.prod hS).exists_isMaxOn (hne.prod hne)
    (continuous_fst.dist continuous_snd).continuousOn
  refine ⟨v.1, hv.1, v.2, hv.2, ?_⟩
  apply le_antisymm
  · simpa only [dist_eq_norm] using dist_le_diam_of_mem hS.isBounded hv.1 hv.2
  · apply diam_le_of_forall_dist_le (norm_nonneg _)
    intro x hx y hy
    have h : dist x y ≤ dist v.1 v.2 := hmax (show (x, y) ∈ S ×ˢ S from ⟨hx, hy⟩)
    simpa only [dist_eq_norm] using h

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

/-- The line bound bounds the mean boundary deficit from below
(Zhang `mean_boundary_deficit_of_line_bound`). -/
def H3 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ L : ℝ, 0 ≤ L →
    (∀ p : ℂ[X], p.Monic → p.natDegree = n → p.coeff (n-1) = 0 →
      (∃ x y : ℂ, p.derivative.IsRoot x ∧ p.derivative.IsRoot y ∧ p.eval x ≠ p.eval y) →
      ∀ w u : ℂ, ‖u‖ = 1 →
        p.eval '' {z | p.derivative.IsRoot z} ⊆ Set.range (fun t : ℝ => w+u*(t:ℂ)) →
        L * (Metric.diam (p.eval '' {z | p.derivative.IsRoot z}) / 2) ^ (n:ℝ)⁻¹ ≤
          limUnder atTop (fun R : ℝ => 2*(n:ℝ)*R -
            (μH[1] (p.eval ⁻¹' ((fun t : ℝ => w+u*(t:ℂ)) ''
              Set.Icc (-(R^n)) (R^n)))).toReal)) →
    ∀ F : ℂ → ℂ[X],
    (∀ β ∈ ball (0:ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ (F β).coeff (n-1) = 0) →
    (∀ j : ℕ, ∀ β ∈ ball (0:ℂ) 1, HasDerivAt (fun t => (F t).coeff j)
      (((F β) ^ 2 % (F β).derivative).coeff j) β) →
    (∀ z : ℂ, (F 0).derivative.IsRoot z → ‖(F 0).eval z‖ = 1) →
    ∀ N : ℝ → ℂ → ℝ, (∀ r ξ, N r ξ = (1 - r ^ 2) ^ (-(n:ℝ)⁻¹) *
      ((Erdos114.lemniscateLength (X ^ n - 1)).toReal - (Erdos114.lemniscateLength
        (C ((((1 - ‖(r:ℂ) * ξ‖ ^ 2) ^ (n:ℝ)⁻¹ : ℝ) : ℂ)⁻¹ ^ (F ((r:ℂ) * ξ)).natDegree)⁻¹ *
          (F ((r:ℂ) * ξ)).comp (C (((1 - ‖(r:ℂ) * ξ‖ ^ 2) ^ (n:ℝ)⁻¹ : ℝ) : ℂ)⁻¹ * X + C 0) -
          C (star ((r:ℂ) * ξ)))).toReal)) →
    ∀ x y : ℂ, (F 0).derivative.IsRoot x → (F 0).derivative.IsRoot y →
      (F 0).eval x ≠ (F 0).eval y →
      ENNReal.ofReal (L * (‖(F 0).eval x - (F 0).eval y‖ / 2) ^ (n:ℝ)⁻¹) ≤
        ∫⁻ ξ, liminf (fun k : ℕ => ENNReal.ofReal (N (1 - 1 / ((k:ℝ) + 2)) ξ)) atTop
          ∂((ENNReal.ofReal (2 * Real.pi))⁻¹ • (μH[1] : Measure ℂ).restrict (sphere (0:ℂ) 1))

theorem main : H1 → H2 → H3 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro h1 h2 h3 n hn L hL hline q hq hd hc hu
  obtain ⟨F, hF0, hF, hder⟩ := h1 n hn q hq hd hc (fun z hz => (hu z hz).le)
  subst hF0
  have Hmass := h2 n hn F hF hder hu _ (fun _ _ => rfl)
  refine le_trans (add_le_add (le_refl _) ?_) Hmass
  set S := (F 0).eval '' {z | (F 0).derivative.IsRoot z} with hS
  by_cases hdiam : Metric.diam S = 0
  · rw [hdiam, zero_div, Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))),
      mul_zero, ENNReal.ofReal_zero]
    exact zero_le'
  have hd0 : (F 0).derivative ≠ 0 := by
    intro h0
    have h1' := Polynomial.derivative_eq_zero.mp h0
    omega
  have hfin : S.Finite := (Polynomial.finite_setOfPred_isRoot hd0).image _
  have hne : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    exact hdiam (by rw [h, Metric.diam_empty])
  obtain ⟨v₁, ⟨x, hx, rfl⟩, v₂, ⟨y, hy, rfl⟩, hdist⟩ := diam_pair S hfin.isCompact hne
  have hxy : (F 0).eval x ≠ (F 0).eval y := by
    intro he
    apply hdiam
    rw [← hdist]
    simp only [he, sub_self, norm_zero]
  have H := h3 n hn L hL hline F hF hder hu _ (fun _ _ => rfl) x y hx hy hxy
  rwa [hdist] at H

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1
