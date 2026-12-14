import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H2_R1
import Mathlib

open Polynomial Complex Metric Set MeasureTheory Filter Topology
open scoped ENNReal

/-!
# Möbius boundary mass for quartics: flow, mass, and mean line deficit

Splits step `H2` of `R1.H2.R1.H4.R2.H2.R1.H2.R1` (Zhang's
`length_add_first_excess_diameter_le_of_line_bound` at `n = 4`, arXiv:2611.12830) into the
three ingredients of its proof. `F` is a Möbius polynomial flow on the unit parameter disk,
`μ` is the normalized arclength on the unit circle, and `D r ξ` is the normalized length
deficit of the circle-normalized polynomial at the parameter `r ξ`.

* `H1` (`exists_global_mobius_polynomial_flow`): every centered monic quartic with critical
  values in the closed unit disk starts a polynomial flow `F` with
  `∂_β F(β) = F(β)^2 mod F(β)'`, monic, of degree 4 and centered on the open disk.
* `H2` (`mobius_boundary_mass`): length, plus the first source-coefficient excess, plus the
  boundary line deficit `∫ liminf_k D(1 - 1/(k+2), ξ) dμ`, is at most
  `2π - 2π Γ(-1/4) / Γ(3/8)^2`.
* `H3` (`mean_boundary_deficit_of_line_bound`): a line bound `L (diam/2)^(1/4)` for
  collinear critical values gives `L (|v₁ - v₂|/2)^(1/4)` as a lower bound for the boundary
  line deficit, for any two critical values `v₁ ≠ v₂` of `F 0`.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H2_R1_H2_R1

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

/-- Mean boundary line deficit from a line bound (Zhang,
`mean_boundary_deficit_of_line_bound`, `n = 4`). -/
def H3 : Prop := ∀ L : ℝ, 0 ≤ L →
    (∀ q : ℂ[X], q.Monic → q.natDegree = 4 → q.coeff (q.natDegree - 1) = 0 →
      (∃ x y : ℂ, q.derivative.IsRoot x ∧ q.derivative.IsRoot y ∧ q.eval x ≠ q.eval y) →
      ∀ w₀ u : ℂ, ‖u‖ = 1 →
      (∀ z, q.derivative.IsRoot z → ∃ t : ℝ, q.eval z = w₀ + u * (t : ℂ)) →
      ∃ D : ℝ, Tendsto (fun R : ℝ => 8 * R -
          (μH[1] (q.eval ⁻¹' ((fun t : ℝ => w₀ + u * (t : ℂ)) '' Icc (-(R ^ 4)) (R ^ 4)))).toReal)
          atTop (𝓝 D) ∧
        L * (diam {v : ℂ | ∃ z, q.derivative.IsRoot z ∧ q.eval z = v} / 2) ^ ((4 : ℝ)⁻¹) ≤ D) →
    ∀ F : ℂ → ℂ[X],
    (∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = 4 ∧
      (F β).coeff ((F β).natDegree - 1) = 0) →
    (∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((F β ^ 2 % (F β).derivative).coeff j) β) →
    (∀ ζ, (F 0).derivative.eval ζ = 0 → ‖(F 0).eval ζ‖ = 1) →
    ∀ x y : ℂ, (F 0).derivative.eval x = 0 → (F 0).derivative.eval y = 0 →
      (F 0).eval x ≠ (F 0).eval y →
    let a : ℂ → ℝ := fun β => (1 - ‖β‖ ^ 2) ^ ((4 : ℕ) : ℝ)⁻¹
    let S : ℂ → ℂ[X] := fun β => C (((a β : ℂ))⁻¹ ^ (F β).natDegree)⁻¹ *
      (F β).comp (C (a β : ℂ)⁻¹ * X + C 0) - C (star β)
    let D : ℝ → ℂ → ℝ := fun r ξ => (1 - r ^ 2) ^ (-((4 : ℕ) : ℝ)⁻¹) *
      ((Erdos114.lemniscateLength (X ^ 4 - 1)).toReal -
        (Erdos114.lemniscateLength (S ((r : ℂ) * ξ))).toReal)
    ENNReal.ofReal (L * (‖(F 0).eval x - (F 0).eval y‖ / 2) ^ ((4 : ℕ) : ℝ)⁻¹) ≤
      ∫⁻ ξ, liminf (fun k : ℕ => ENNReal.ofReal (D (1 - 1 / ((k : ℝ) + 2)) ξ)) atTop
        ∂((ENNReal.ofReal (2 * Real.pi))⁻¹ • (μH[1] : Measure ℂ).restrict (sphere 0 1))

/-- `Γ(-1/4) < 0` (Zhang, `gamma_negative_inverse_degree` at `n = 4`). -/
theorem gamma_neg_inv_four : Real.Gamma (-((4 : ℕ) : ℝ)⁻¹) < 0 := by
  have hx : 0 < ((4 : ℕ) : ℝ)⁻¹ := by norm_num
  have hx1 : ((4 : ℕ) : ℝ)⁻¹ < 1 := by norm_num
  have hpos := Real.Gamma_pos_of_pos (show 0 < 1 - ((4 : ℕ) : ℝ)⁻¹ by linarith)
  have hrec := Real.Gamma_add_one (neg_ne_zero.mpr hx.ne')
  rw [show -((4 : ℕ) : ℝ)⁻¹ + 1 = 1 - ((4 : ℕ) : ℝ)⁻¹ by ring] at hrec
  rw [hrec] at hpos
  nlinarith

/-- A compact nonempty set of the plane realizes its diameter (Zhang, `compact_diameter_pair`). -/
theorem diam_pair (S : Set ℂ) (hS : IsCompact S) (hne : S.Nonempty) :
    ∃ v₁ ∈ S, ∃ v₂ ∈ S, ‖v₁ - v₂‖ = Metric.diam S := by
  obtain ⟨v, hv, hmax⟩ := (hS.prod hS).exists_isMaxOn (hne.prod hne)
    (continuous_fst.dist continuous_snd).continuousOn
  refine ⟨v.1, hv.1, v.2, hv.2, ?_⟩
  apply le_antisymm
  · simpa only [dist_eq_norm] using dist_le_diam_of_mem hS.isBounded hv.1 hv.2
  · apply diam_le_of_forall_dist_le (norm_nonneg _)
    intro x hx y hy
    simpa only [Set.mem_ofPred_eq, dist_eq_norm] using hmax (show (x, y) ∈ S ×ˢ S from ⟨hx, hy⟩)

theorem main : H1 → H2 → H3 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 L hL hline p hp hd hc hcv
  obtain ⟨F, hF0, hF, hder⟩ := h1 p hp hd hc (fun ζ hζ => (hcv ζ hζ).le)
  subst hF0
  have hcv' : ∀ ζ, (F 0).derivative.eval ζ = 0 → ‖(F 0).eval ζ‖ = 1 := hcv
  have M := h2 F hF hder hcv'
  have Mn := h3 L hL hline F hF hder hcv'
  dsimp only at M Mn
  set E : ℝ := (∫⁻ z in Erdos114.lemniscate (F 0), ENNReal.ofReal
      (‖(C (1 / 2 : ℂ) * (F 0 ^ 2 / (F 0).derivative).derivative).eval z‖ ^ 2)
        ∂(μH[1] : Measure ℂ)).toReal with hE
  set G : ℝ := (-2 * Real.pi) * (Real.Gamma (-((4 : ℕ) : ℝ)⁻¹) /
      Real.Gamma (1 - (((4 : ℕ) : ℝ) + 1) / (2 * ((4 : ℕ) : ℝ))) ^ 2) with hG
  obtain ⟨I, hMI, hMnI⟩ : ∃ I : ℝ≥0∞,
      Erdos114.lemniscateLength (F 0) +
        ENNReal.ofReal (E - 2 * Real.pi * ((((4 : ℕ) : ℝ) + 1) / (2 * ((4 : ℕ) : ℝ))) ^ 2) + I ≤
        ENNReal.ofReal (2 * Real.pi) + ENNReal.ofReal G ∧
      ∀ x y : ℂ, (F 0).derivative.eval x = 0 → (F 0).derivative.eval y = 0 →
        (F 0).eval x ≠ (F 0).eval y →
        ENNReal.ofReal (L * (‖(F 0).eval x - (F 0).eval y‖ / 2) ^ ((4 : ℕ) : ℝ)⁻¹) ≤ I :=
    ⟨_, M, Mn⟩
  have hGnn : 0 ≤ G := by
    rw [hG]
    exact mul_nonneg_of_nonpos_of_nonpos (by nlinarith [Real.pi_pos])
      (div_nonpos_of_nonpos_of_nonneg gamma_neg_inv_four.le (sq_nonneg _))
  have hRHS : ENNReal.ofReal (2 * Real.pi) + ENNReal.ofReal G ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
  have hLHS := ne_top_of_le_ne_top hRHS hMI
  obtain ⟨h12, hI⟩ := ENNReal.add_ne_top.mp hLHS
  obtain ⟨hLL, -⟩ := ENNReal.add_ne_top.mp h12
  have hreal := ENNReal.toReal_mono hRHS hMI
  rw [ENNReal.toReal_add h12 hI, ENNReal.toReal_add hLL ENNReal.ofReal_ne_top,
    ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal Real.two_pi_pos.le, ENNReal.toReal_ofReal hGnn] at hreal
  have hmax : E - 2 * Real.pi * ((((4 : ℕ) : ℝ) + 1) / (2 * ((4 : ℕ) : ℝ))) ^ 2 ≤
      (ENNReal.ofReal (E - 2 * Real.pi * ((((4 : ℕ) : ℝ) + 1) / (2 * ((4 : ℕ) : ℝ))) ^ 2)).toReal := by
    rw [ENNReal.toReal_ofReal']
    exact le_max_left _ _
  -- the diameter term
  set Sv : Set ℂ := {v : ℂ | ∃ z, (F 0).derivative.IsRoot z ∧ (F 0).eval z = v} with hSv
  have hdiam : L * (diam Sv / 2) ^ ((4 : ℝ)⁻¹) ≤ I.toReal := by
    have hd0 : (F 0).derivative ≠ 0 := by
      intro h0
      have := derivative_eq_zero.mp h0
      omega
    have hfin : Sv.Finite := by
      apply ((Polynomial.finite_setOfPred_isRoot hd0).image (fun z => (F 0).eval z)).subset
      rintro v ⟨z, hz, rfl⟩
      exact ⟨z, hz, rfl⟩
    have hzero : L * (0 / 2 : ℝ) ^ ((4 : ℝ)⁻¹) = 0 := by
      rw [zero_div, Real.zero_rpow (by norm_num), mul_zero]
    by_cases hne : Sv.Nonempty
    · obtain ⟨v₁, ⟨x, hx, rfl⟩, v₂, ⟨y, hy, rfl⟩, hxy⟩ := diam_pair Sv hfin.isCompact hne
      by_cases heq : (F 0).eval x = (F 0).eval y
      · rw [← hxy, heq, sub_self, norm_zero, hzero]
        exact ENNReal.toReal_nonneg
      · have H := hMnI x y hx hy heq
        rw [ENNReal.ofReal_le_iff_le_toReal hI] at H
        rw [← hxy]
        convert H using 3
        norm_num
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Metric.diam_empty, hzero]
      exact ENNReal.toReal_nonneg
  refine ⟨hLL, ?_⟩
  have h58 : ((((4 : ℕ) : ℝ) + 1) / (2 * ((4 : ℕ) : ℝ))) = 5 / 8 := by norm_num
  have hGv : G = - (2 * Real.pi * Real.Gamma (-(1 / 4 : ℝ)) / Real.Gamma (3 / 8 : ℝ) ^ 2) := by
    rw [hG, show (-((4 : ℕ) : ℝ)⁻¹) = -(1 / 4 : ℝ) by norm_num,
      show (1 - (((4 : ℕ) : ℝ) + 1) / (2 * ((4 : ℕ) : ℝ))) = 3 / 8 by norm_num]
    ring
  rw [h58] at hmax
  rw [hGv] at hreal
  linarith

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H2_R1_H2_R1
