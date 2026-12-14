import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

open Erdos114 Polynomial Complex MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal Real
noncomputable section

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-- Polynomial coefficient flow and its pole-free boundary limits. -/
def H1 : Prop :=
  ∀ n : ℕ, 28 ≤ n →
  ∀ q : ℂ[X], q.Monic → q.natDegree = n →
    (∀ z, q.derivative.IsRoot z → ‖q.eval z‖ = 1) →
    ∃ (c : ℂ) (G : ℂ → ℂ[X]) (F : ℝ → ℂ[X]) (P : ℝ → ℝ → ℂ[X]),
      G 0 = q.comp (X + C c) ∧
      (∀ β ∈ ball (0 : ℂ) 1,
        (G β).Monic ∧ (G β).natDegree = n ∧ (G β).coeff (n - 1) = 0) ∧
      (∀ j β, β ∈ ball (0 : ℂ) 1 →
        HasDerivAt (fun t => (G t).coeff j) (((G β)^2 % (G β).derivative).coeff j) β) ∧
      (∀ t : ℝ, (∀ z, q.derivative.IsRoot z → cexp (t * I) * q.eval z ≠ 1) →
        (F t).Monic ∧ (F t).natDegree = n ∧
        (∀ z, q.derivative.IsRoot z → ∃ y, (F t).derivative.IsRoot y ∧
          (F t).eval y = q.eval z / (1 - cexp (t * I) * q.eval z)) ∧
        ∀ k, Tendsto (fun r : ℝ => (C ((1 - r ^ 2 : ℂ)⁻¹) *
          ((P r t).comp (C (((1 - r ^ 2) ^ (1 / (n : ℝ)) : ℝ) : ℂ) * X) +
            C (r * cexp (-t * I)))).coeff k) (nhdsWithin 1 (Iio 1)) (nhds ((F t).coeff k))) ∧
      (∀ r ∈ Ioo (0 : ℝ) 1, ∀ t : ℝ, (P r t).Monic ∧ (P r t).natDegree = n ∧
          ∀ y, (P r t).derivative.IsRoot y → ∃ z, q.derivative.IsRoot z ∧
            (P r t).eval y = (q.eval z - r * cexp (-t * I)) / (1 - r * cexp (t * I) * q.eval z)) ∧
      (∀ r ∈ Ioo (0 : ℝ) 1, ∀ t : ℝ,
        let β := (r : ℂ) * cexp ((t : ℂ) * I)
        (1 - r ^ 2) ^ (-(1 / (n : ℝ))) * (lemniscateLength (P r t)).toReal =
          (μH[1] ((G β).eval ⁻¹' ((fun v : ℂ => v / (1 - β * v)) '' sphere (0 : ℂ) 1))).toReal)

/-- Source analytic Jacobian and its polynomial Taylor coefficients. -/
def H2 : Prop :=
  ∀ n : ℕ, 28 ≤ n →
  ∀ q : ℂ[X], q.Monic → q.natDegree = n →
    (∀ z, q.derivative.IsRoot z → ‖q.eval z‖ = 1) →
  ∀ (c : ℂ) (G : ℂ → ℂ[X]), G 0 = q.comp (X + C c) →
      (∀ β ∈ ball (0 : ℂ) 1,
        (G β).Monic ∧ (G β).natDegree = n ∧ (G β).coeff (n - 1) = 0) →
      (∀ j β, β ∈ ball (0 : ℂ) 1 →
        HasDerivAt (fun t => (G t).coeff j) (((G β)^2 % (G β).derivative).coeff j) β) →
    ∃ (u : ℂ → ℂ → ℂ) (A : ℕ → ℂ[X]),
      (∀ β ∈ ball (0 : ℂ) 1,
        (μH[1] ((G β).eval ⁻¹' ((fun v : ℂ => v / (1 - β * v)) '' sphere (0 : ℂ) 1))).toReal =
        ∫ z in {z : ℂ | ‖q.eval z‖ = 1}, ‖u β z‖ ^ 2 ∂(μH[1])) ∧
      ContinuousOn (Function.uncurry u) (Metric.ball (0 : ℂ) 1 ×ˢ {z : ℂ | ‖q.eval z‖ = 1}) ∧
      (∀ z ∈ {z : ℂ | ‖q.eval z‖ = 1},
        DifferentiableOn ℂ (fun β => u β z) (Metric.ball (0 : ℂ) 1) ∧
        ∀ k : ℕ, iteratedDeriv k (fun β => u β z) 0 / (k.factorial : ℂ) = (A k).eval z) ∧
      A 0 = 1 ∧
      A 1 = C (1 / 2 : ℂ) *
        (C ((n : ℂ)⁻¹) * (q ^ 2 /ₘ (C ((n : ℂ)⁻¹) * q.derivative))).derivative ∧
      ∀ k : ℕ, (A k).natDegree = n * k ∧
        (A k).leadingCoeff =
          (((∏ i ∈ Finset.range k, ((1 + 1 / (n : ℝ)) / 2 + (i : ℝ))) / (k.factorial : ℝ) : ℝ) : ℂ)

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 n hn
  dsimp only
  intro q hq hd hc _
  obtain ⟨c,G,F,P,hG0,hG,hder,hF,hP,hL⟩ := h1 n hn q hq hd hc
  obtain ⟨u,A,hu,hucont,hudiff,hA0,hA1,hAk⟩ := h2 n hn q hq hd hc c G hG0 hG hder
  refine ⟨F,P,u,A,hF,fun r hr => ⟨hP r hr,fun t => ?_⟩,hucont,hudiff,hA0,hA1,hAk⟩
  rw [hL r hr t]
  apply hu
  rw [mem_ball,dist_zero_right,norm_mul,Complex.norm_exp]
  simp [Complex.mul_re, abs_of_pos hr.1,hr.2]

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
