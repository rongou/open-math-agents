import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H3_R1
import Mathlib

/-!
Reduction of Erdős Problem 114 step `H4.R2.H3.R1.H1.R1.H3.R1.H2`
(stationary two-coefficient circle-to-line mass balance, `5 ≤ n ≤ 7`), following Zhang
(arXiv:2611.12830): `prop:new-mass`, `lem:stationary-coefficients`, `lem:circle-line-limit` and
Step 3 of `prop:small-circle-transfer`.

The mean boundary deficit is written exactly as in `mobius_boundary_mass_bound` (step
`H4.R2.H3.R1.H1.R1.H3.R1.H1.R1.H2`): for a Möbius flow `F` on the unit disk,
`N r ξ = (1-r²)^{-1/n} (ℓ(X^n-1) - ℓ(P_{rξ}))` with the normalized deformation `P_β`, and the
deficit is `∫⁻ ξ, liminf_k N (1 - 1/(k+2)) ξ` for the normalized measure on the unit circle.

* `H1` (`prop:new-mass` with `lem:stationary-coefficients`): for a centered global maximizer `p`
  with critical values on the unit circle,
  `ℓ(p) + 2π (W |h_n|² + |γ₂|²) + (mean deficit) ≤ U_n`.
* `H2` (`lem:circle-line-limit` and Step 3 of `prop:small-circle-transfer`): with the line-deficit
  hypothesis, the mean deficit is at least `δ^{1/n} L_n ⟨(|1-ξ v||1-ξ v'|)^{-1/n}⟩`.
* `H3` (existence): exterior data of `p` on the unit disk, the Möbius flow of `p` on the unit disk,
  and exterior data of radius `1/2` along the flow for `|β| < 1/2`.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H3_R1_H2_R1

open Polynomial MeasureTheory Set Complex Metric Filter Erdos114
open scoped ENNReal Real

/-- Two-coefficient stationary mass bound. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → n ≤ 7 →
  let W : ℝ := if n=5 then 318/1000 else if n=6 then 313/1000 else 308/1000
  let E (q : ℂ[X]) (r : ℝ) (φ g : ℂ → ℂ) :=
    DifferentiableOn ℂ φ (ball 0 r) ∧ φ 0 = 1 ∧ (∀ u ∈ ball 0 r, u ≠ 0 → u^n*q.eval (φ u/u) = 1) ∧
    DifferentiableOn ℂ g (ball 0 r) ∧ g 0 = 1 ∧ (∀ u ∈ ball 0 r, g u^2 = φ u - u*deriv φ u)
  ∀ p : ℂ[X], p.Monic → p.natDegree = n → p.coeff (n-1) = 0 →
    (∀ x, p.derivative.IsRoot x → ‖p.eval x‖ = 1) →
    (∀ q : ℂ[X], q.Monic → q.natDegree = n → lemniscateLength q ≤ lemniscateLength p) →
  ∀ (φ g : ℂ → ℂ) (F : ℂ → ℂ[X]) (φF gF : ℂ → ℂ → ℂ), E p 1 φ g → F 0 = p →
    (∀ β ∈ ball (0:ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ (F β).coeff (n-1) = 0 ∧
      ∀ j, HasDerivAt (fun t => (F t).coeff j) (((F β)^2 % (F β).derivative).coeff j) β) →
    (∀ β ∈ ball (0:ℂ) (1/2), E (F β) (1/2) (φF β) (gF β)) →
  ∀ N : ℝ → ℂ → ℝ, (∀ r ξ, N r ξ = (1 - r^2)^(-(n:ℝ)⁻¹) * ((lemniscateLength (X^n - 1)).toReal -
    (lemniscateLength (C ((((1 - ‖(r:ℂ)*ξ‖^2)^(n:ℝ)⁻¹ : ℝ) : ℂ)⁻¹^(F ((r:ℂ)*ξ)).natDegree)⁻¹ *
      (F ((r:ℂ)*ξ)).comp (C (((1 - ‖(r:ℂ)*ξ‖^2)^(n:ℝ)⁻¹ : ℝ) : ℂ)⁻¹ * X + C 0) -
      C (star ((r:ℂ)*ξ)))).toReal)) →
    let b : ℝ := (1-1/(n:ℝ))/2
    let h1 := iteratedDeriv n g 0 / (n.factorial:ℂ)
    let h2 := iteratedDeriv (2*n) g 0 / ((2*n).factorial:ℂ)
    let γ2 := ((b*(b+1)/2:ℝ):ℂ)*h2 - (b:ℂ)*deriv (fun β => iteratedDeriv n (gF β) 0 / (n.factorial:ℂ)) 0
    lemniscateLength p + ENNReal.ofReal (2*π*(W*‖h1‖^2 + ‖γ2‖^2)) +
      ∫⁻ ξ, liminf (fun k : ℕ => ENNReal.ofReal (N (1 - 1/((k:ℝ)+2)) ξ)) atTop
        ∂((ENNReal.ofReal (2*π))⁻¹ • (μH[1] : Measure ℂ).restrict (sphere (0:ℂ) 1)) ≤
      ENNReal.ofReal (2*π - 2*π*Real.Gamma (-(1/(n:ℝ)))/Real.Gamma b^2)

/-- Circle-to-line lower bound for the mean boundary deficit. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → n ≤ 7 →
  let L : ℝ := if n=5 then 9/10 else if n=6 then 73/100 else 367/500
  (∀ F : ℂ[X], F.Monic → F.natDegree = n → F.coeff (n-1) = 0 →
    (∀ x, F.derivative.IsRoot x → (F.eval x).im = 0 ∧ |(F.eval x).re| ≤ 1) →
    (∃ x, F.derivative.IsRoot x ∧ F.eval x = 1) → (∃ y, F.derivative.IsRoot y ∧ F.eval y = -1) →
    L < (1/2:ℝ)*∫ θ in Ioo (0:ℝ) π, ∫ h : ℝ, ((n:ℝ) -
      (({x:ℝ | (F.eval (exp ((θ:ℂ)*I)*((x:ℂ)+(h:ℂ)*I))).im = 0}).ncard:ℝ))) →
  ∀ p : ℂ[X], p.Monic → p.natDegree = n → p.coeff (n-1) = 0 →
    (∀ x, p.derivative.IsRoot x → ‖p.eval x‖ = 1) →
  ∀ δ > (0:ℝ), ∀ x₀ y₀, p.derivative.IsRoot x₀ → p.derivative.IsRoot y₀ → ‖p.eval x₀ - p.eval y₀‖ = 2*δ →
  ∀ F : ℂ → ℂ[X], F 0 = p →
    (∀ β ∈ ball (0:ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ (F β).coeff (n-1) = 0 ∧
      ∀ j, HasDerivAt (fun t => (F t).coeff j) (((F β)^2 % (F β).derivative).coeff j) β) →
  ∀ N : ℝ → ℂ → ℝ, (∀ r ξ, N r ξ = (1 - r^2)^(-(n:ℝ)⁻¹) * ((lemniscateLength (X^n - 1)).toReal -
    (lemniscateLength (C ((((1 - ‖(r:ℂ)*ξ‖^2)^(n:ℝ)⁻¹ : ℝ) : ℂ)⁻¹^(F ((r:ℂ)*ξ)).natDegree)⁻¹ *
      (F ((r:ℂ)*ξ)).comp (C (((1 - ‖(r:ℂ)*ξ‖^2)^(n:ℝ)⁻¹ : ℝ) : ℂ)⁻¹ * X + C 0) -
      C (star ((r:ℂ)*ξ)))).toReal)) →
    ENNReal.ofReal (δ^(1/(n:ℝ)))*(ENNReal.ofReal L*((ENNReal.ofReal (2*π))⁻¹*∫⁻ t in Ioo (0:ℝ) (2*π),
      ENNReal.ofReal ((‖1-exp ((t:ℂ)*I)*p.eval x₀‖*‖1-exp ((t:ℂ)*I)*p.eval y₀‖)^(-(1/(n:ℝ)))))) ≤
    ∫⁻ ξ, liminf (fun k : ℕ => ENNReal.ofReal (N (1 - 1/((k:ℝ)+2)) ξ)) atTop
      ∂((ENNReal.ofReal (2*π))⁻¹ • (μH[1] : Measure ℂ).restrict (sphere (0:ℂ) 1))

/-- Existence of exterior data, of the Möbius flow, and of exterior data along the flow. -/
def H3 : Prop :=
  ∀ n : ℕ, 5 ≤ n → n ≤ 7 →
  let E (q : ℂ[X]) (r : ℝ) (φ g : ℂ → ℂ) :=
    DifferentiableOn ℂ φ (ball 0 r) ∧ φ 0 = 1 ∧ (∀ u ∈ ball 0 r, u ≠ 0 → u^n*q.eval (φ u/u) = 1) ∧
    DifferentiableOn ℂ g (ball 0 r) ∧ g 0 = 1 ∧ (∀ u ∈ ball 0 r, g u^2 = φ u - u*deriv φ u)
  ∀ p : ℂ[X], p.Monic → p.natDegree = n → p.coeff (n-1) = 0 →
    (∀ x, p.derivative.IsRoot x → ‖p.eval x‖ = 1) →
    ∃ (φ g : ℂ → ℂ) (F : ℂ → ℂ[X]) (φF gF : ℂ → ℂ → ℂ), E p 1 φ g ∧ F 0 = p ∧
      (∀ β ∈ ball (0:ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ (F β).coeff (n-1) = 0 ∧
        ∀ j, HasDerivAt (fun t => (F t).coeff j) (((F β)^2 % (F β).derivative).coeff j) β) ∧
      ∀ β ∈ ball (0:ℂ) (1/2), E (F β) (1/2) (φF β) (gF β)

theorem main : H1 → H2 → H3 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H3_R1.H2 := by
  intro hA hB hX n hn5 hn7 ofR L W E hline p hp hdp hcp hunit hmax δ hδ x₀ y₀ hx₀ hy₀ hxy
  obtain ⟨φ, g, F, φF, gF, hE, hF0, hFl, hEF⟩ := hX n hn5 hn7 p hp hdp hcp hunit
  set N : ℝ → ℂ → ℝ := fun r ξ => (1 - r^2)^(-(n:ℝ)⁻¹) * ((lemniscateLength (X^n - 1)).toReal -
    (lemniscateLength (C ((((1 - ‖(r:ℂ)*ξ‖^2)^(n:ℝ)⁻¹ : ℝ) : ℂ)⁻¹^(F ((r:ℂ)*ξ)).natDegree)⁻¹ *
      (F ((r:ℂ)*ξ)).comp (C (((1 - ‖(r:ℂ)*ξ‖^2)^(n:ℝ)⁻¹ : ℝ) : ℂ)⁻¹ * X + C 0) -
      C (star ((r:ℂ)*ξ)))).toReal) with hNdef
  have hN : ∀ r ξ, N r ξ = (1 - r^2)^(-(n:ℝ)⁻¹) * ((lemniscateLength (X^n - 1)).toReal -
    (lemniscateLength (C ((((1 - ‖(r:ℂ)*ξ‖^2)^(n:ℝ)⁻¹ : ℝ) : ℂ)⁻¹^(F ((r:ℂ)*ξ)).natDegree)⁻¹ *
      (F ((r:ℂ)*ξ)).comp (C (((1 - ‖(r:ℂ)*ξ‖^2)^(n:ℝ)⁻¹ : ℝ) : ℂ)⁻¹ * X + C 0) -
      C (star ((r:ℂ)*ξ)))).toReal) := fun _ _ => rfl
  have hmass := hA n hn5 hn7 p hp hdp hcp hunit hmax φ g F φF gF hE hF0 hFl hEF N hN
  have hdef := hB n hn5 hn7 hline p hp hdp hcp hunit δ hδ x₀ y₀ hx₀ hy₀ hxy F hF0 hFl N hN
  dsimp only at hmass hdef
  have hfin : lemniscateLength p ≠ ⊤ := by
    intro htop
    rw [htop, top_add, top_add, top_le_iff] at hmass
    exact ENNReal.ofReal_ne_top hmass
  refine ⟨hfin, φ, g, F, φF, gF, hE, hF0, fun β hβ => ?_, ?_⟩
  · have hβ1 : β ∈ ball (0:ℂ) 1 := ball_subset_ball (by norm_num) hβ
    obtain ⟨h1, h2, h3, h4⟩ := hFl β hβ1
    exact ⟨h1, h2, h3, h4, hEF β hβ⟩
  · simp only [ofR, W, L]
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity), ENNReal.ofReal_toReal hfin]
    exact (add_le_add le_rfl hdef).trans hmass

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H3_R1_H2_R1
