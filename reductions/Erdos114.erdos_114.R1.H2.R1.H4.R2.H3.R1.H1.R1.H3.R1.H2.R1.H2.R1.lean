import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H3_R1_H2_R1
import Mathlib

open Polynomial Complex Metric Set Filter MeasureTheory Erdos114
open scoped ENNReal Real Topology
namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → n ≤ 7 →
  let L : ℝ := if n=5 then 9/10 else if n=6 then 73/100 else 367/500
  (∀ F : ℂ[X], F.Monic → F.natDegree = n → F.coeff (n-1) = 0 →
    (∀ x, F.derivative.IsRoot x → (F.eval x).im = 0 ∧ |(F.eval x).re| ≤ 1) →
    (∃ x, F.derivative.IsRoot x ∧ F.eval x = 1) → (∃ y, F.derivative.IsRoot y ∧ F.eval y = -1) →
    L < (1/2:ℝ)*∫ θ in Ioo (0:ℝ) π, ∫ h : ℝ, ((n:ℝ) -
      (({x:ℝ | (F.eval (exp ((θ:ℂ)*I)*((x:ℂ)+(h:ℂ)*I))).im = 0}).ncard:ℝ))) →
  (∀ q : ℂ[X], q.Monic → q.natDegree = n → q.coeff (n-1) = 0 →
    (∃ x y, q.derivative.IsRoot x ∧ q.derivative.IsRoot y ∧ q.eval x ≠ q.eval y) →
    ∀ w u : ℂ, ‖u‖ = 1 →
      q.eval '' {z | q.derivative.IsRoot z} ⊆ range (fun t : ℝ => w + u * (t:ℂ)) →
      L * (Metric.diam (q.eval '' {z | q.derivative.IsRoot z}) / 2) ^ (n:ℝ)⁻¹ ≤
      limUnder atTop (fun R : ℝ => 2*(n:ℝ)*R -
        (μH[1] (q.eval ⁻¹' ((fun t : ℝ => w+u*(t:ℂ)) '' Icc (-(R^n)) (R^n)))).toReal))

def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → n ≤ 7 →
  let L : ℝ := if n=5 then 9/10 else if n=6 then 73/100 else 367/500
  (∀ q : ℂ[X], q.Monic → q.natDegree = n → q.coeff (n-1) = 0 →
    (∃ x y, q.derivative.IsRoot x ∧ q.derivative.IsRoot y ∧ q.eval x ≠ q.eval y) →
    ∀ w u : ℂ, ‖u‖ = 1 →
      q.eval '' {z | q.derivative.IsRoot z} ⊆ range (fun t : ℝ => w + u * (t:ℂ)) →
      L * (Metric.diam (q.eval '' {z | q.derivative.IsRoot z}) / 2) ^ (n:ℝ)⁻¹ ≤
      limUnder atTop (fun R : ℝ => 2*(n:ℝ)*R -
        (μH[1] (q.eval ⁻¹' ((fun t : ℝ => w+u*(t:ℂ)) '' Icc (-(R^n)) (R^n)))).toReal)) →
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
theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 n hn5 hn7 L hb p hp hd hc hv δ hδ x y hx hy hxy F hF0 hF N hN
  exact h2 n hn5 hn7 (h1 n hn5 hn7 hb) p hp hd hc hv δ hδ x y hx hy hxy F hF0 hF N hN
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
