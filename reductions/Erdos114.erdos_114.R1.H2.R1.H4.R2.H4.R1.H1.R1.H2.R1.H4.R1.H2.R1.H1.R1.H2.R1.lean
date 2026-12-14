import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1
import Mathlib

/-! Reduce the exterior coefficient slope to a disk with diameter chord. -/
namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
open Polynomial MeasureTheory Filter Topology Set Metric
open scoped ENNReal

def H1 : Prop :=
  ∀ S : Set ℂ, IsCompact S → S.Nonempty →
    (∀ w ∈ S, ‖w‖ = 1) → Metric.diam S ≤ 8/5 →
    ∃ c : ℂ, ‖c‖^2+(Metric.diam S/2)^2=1 ∧ ∀ w∈S, ‖w-c‖≤Metric.diam S/2

def H2 : Prop :=
  ∀ q : ℂ[X], q.Monic → q.natDegree = 9 → q.coeff (9-1) = 0 →
    (∀ z : ℂ, q.derivative.IsRoot z → ‖q.eval z‖ = 1) →
    ∀ (c : ℂ) (δ : ℝ), 0 < δ → δ ≤ 4/5 → ‖c‖^2+δ^2=1 →
    (∀ z : ℂ, q.derivative.IsRoot z → ‖q.eval z-c‖≤δ) →
    ∀ g H : ℂ → ℂ, g 0 = 1 → AnalyticOnNhd ℂ g (Metric.ball 0 1) →
    (∀ t ∈ Metric.ball (0:ℂ) 1, ∑ k ∈ Finset.range (9+1),
      q.coeff k * t^(9-k) * (g t)^k = 1) →
    H 0 = 1 → AnalyticOnNhd ℂ H (Metric.ball 0 1) →
    (∀ t ∈ Metric.ball (0:ℂ) 1, H t ^ 2 = g t - t * deriv g t) →
      ((1-(9:ℝ)⁻¹)/2)*‖c‖-(28/25:ℝ)*δ ≤ ‖iteratedDeriv 9 H 0 / ((Nat.factorial 9) : ℂ)‖

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 q hq hd hc hu δ hδ hpos g H hg0 hga hg hH0 hHa hH C hC hCD hs
  let S := q.eval '' {z | q.derivative.IsRoot z}
  have hder : q.derivative ≠ 0 := by
    intro he
    have hh := natDegree_derivative (p := q)
    rw [he, natDegree_zero, hd] at hh
    omega
  have hf : S.Finite := (finite_setOfPred_isRoot hder).image _
  have hne : S.Nonempty := by
    by_contra! he
    have hz : S = ∅ := he
    change δ = Metric.diam S / 2 at hδ
    rw [hz, Metric.diam_empty] at hδ
    linarith
  have hDs : Metric.diam S ≤ 8/5 := by change δ = Metric.diam S / 2 at hδ; linarith
  obtain ⟨c,hcs,hball⟩ := h1 S hf.isCompact hne
    (by rintro _ ⟨z,hz,rfl⟩; exact hu z hz) hDs
  change δ = Metric.diam S / 2 at hδ
  rw [← hδ] at hcs hball
  have hCnorm : C ≤ ‖c‖ := (sq_le_sq₀ hC (norm_nonneg _)).mp (by linarith)
  have hh := h2 q hq hd hc hu c δ hpos hs hcs
    (fun z hz => hball _ ⟨z,hz,rfl⟩) g H hg0 hga hg hH0 hHa hH
  exact (sub_le_sub_right (mul_le_mul_of_nonneg_left hCnorm (by norm_num : 0 ≤ ((1-(9:ℝ)⁻¹)/2))) _).trans hh

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
