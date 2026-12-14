import OMAReductions.R_arxiv_2609_07551_R1_H2_R1
import Mathlib

open OMA.S_arxiv_2609_07551
open Set Metric
open scoped ContDiff

namespace OMA.R_arxiv_2609_07551_R1_H2_R1_H2_R1

/-- Products of a fixed direction with a vector are stationary directions throughout the ball. -/
def H1 : Prop :=
  ∀ (d : ℕ) (Ω : Set (Space d)) (B : Space d → ConnectionTensor d),
    IsOpen Ω → ContDiffOn ℝ ∞ B Ω → (∀ q ∈ Ω, CubicSymmetric (B q)) →
    MidpointInvariant Ω B → ∀ (p : Space d) (s : ℝ), 0 < s → ball p s ⊆ Ω →
    ∀ z : Space d, (∀ q ∈ ball p s, fderiv ℝ B q z = 0 ∧
      ∀ l w : Space d, (fderiv ℝ B q l) z w = 0) →
    ∀ y ∈ ball p s, ∀ v : Space d, ∀ q ∈ ball p s, fderiv ℝ B q (B y z v) = 0

/-- When the full product range is stationary, every differentiated cubic tensor
annihilates that range in its first input. -/
def H2 : Prop :=
  ∀ (d : ℕ) (Ω : Set (Space d)) (B : Space d → ConnectionTensor d),
    IsOpen Ω → ContDiffOn ℝ ∞ B Ω → (∀ q ∈ Ω, CubicSymmetric (B q)) →
    MidpointInvariant Ω B → ∀ (p : Space d) (s : ℝ), 0 < s → ball p s ⊆ Ω →
    ∀ z : Space d, (∀ q ∈ ball p s, fderiv ℝ B q z = 0 ∧
      ∀ l w : Space d, (fderiv ℝ B q l) z w = 0) →
    ∀ y ∈ ball p s, (∀ v : Space d, ∀ q ∈ ball p s, fderiv ℝ B q (B y z v) = 0) →
    ∀ v : Space d, ∀ q ∈ ball p s, ∀ l w : Space d, (fderiv ℝ B q l) (B y z v) w = 0

theorem main : H1 → H2 → OMA.R_arxiv_2609_07551_R1_H2_R1.H2 := by
  intro first slots d Ω B hΩ smooth sym midpoint p s hs inside z fixedZ y hy v q hq
  have rangeStationary := first d Ω B hΩ smooth sym midpoint p s hs inside z fixedZ y hy
  exact ⟨rangeStationary v q hq,
    slots d Ω B hΩ smooth sym midpoint p s hs inside z fixedZ y hy rangeStationary v q hq⟩

end OMA.R_arxiv_2609_07551_R1_H2_R1_H2_R1
