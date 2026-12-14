import OMAReductions.R_arxiv_2609_07551_R1
import Mathlib

open OMA.S_arxiv_2609_07551
open Set Metric
open scoped ContDiff InnerProductSpace

namespace OMA.R_arxiv_2609_07551_R1_H2_R1

/-- Constant positive cubic amplitude yields a nonzero fixed vector on a subball
of every neighborhood. -/
def H1 : Prop :=
  ∀ (d : ℕ) (Ω : Set (Space d)) (B : Space d → ConnectionTensor d),
    IsOpen Ω → IsConnected Ω → ContDiffOn ℝ ∞ B Ω →
    (∀ x ∈ Ω, CubicSymmetric (B x)) → MidpointInvariant Ω B →
    ∀ a : ℝ, 0 < a →
    (∀ x ∈ Ω, sSup ((fun z : Space d ↦ inner ℝ (B x z z) z) '' closedBall 0 1) = a) →
    ∀ x ∈ Ω, ∀ r > (0 : ℝ), ∃ p ∈ Ω, p ∈ ball x r ∧ ∃ s > (0 : ℝ),
      ball p s ⊆ Ω ∧ ∃ z : Space d, z ≠ 0 ∧ ∀ y ∈ ball p s, fderiv ℝ B y z = 0 ∧ ∀ l v : Space d, (fderiv ℝ B y l) z v = 0

/-- Multiplication by the tensor at any point of a ball preserves its common
fixed directions. This statement applies without a positivity assumption. -/
def H2 : Prop :=
  ∀ (d : ℕ) (Ω : Set (Space d)) (B : Space d → ConnectionTensor d),
    IsOpen Ω → ContDiffOn ℝ ∞ B Ω → (∀ x ∈ Ω, CubicSymmetric (B x)) →
    MidpointInvariant Ω B → ∀ (p : Space d) (s : ℝ), 0 < s → ball p s ⊆ Ω →
    ∀ z : Space d, (∀ q ∈ ball p s, fderiv ℝ B q z = 0 ∧ ∀ l w : Space d, (fderiv ℝ B q l) z w = 0) → ∀ y ∈ ball p s, ∀ v : Space d,
      ∀ q ∈ ball p s, fderiv ℝ B q (B y z v) = 0 ∧ ∀ l w : Space d, (fderiv ℝ B q l) (B y z v) w = 0

theorem main : H1 → H2 → OMA.R_arxiv_2609_07551_R1.H2 := by
  intro direction multiplication d Ω B hΩ connected smooth symmetric midpoint a ha height x hx r hr
  obtain ⟨p, hp, near, s, hs, sub, w, nonzero, fixedW⟩ :=
    direction d Ω B hΩ connected smooth symmetric midpoint a ha height x hx r hr
  let fixed (z : Space d) : Prop := ∀ y ∈ ball p s, fderiv ℝ B y z = 0 ∧
    ∀ l v : Space d, (fderiv ℝ B y l) z v = 0
  let D : Submodule ℝ (Space d) :=
    { carrier := {z | fixed z}
      zero_mem' := by
        intro y _
        exact ⟨map_zero _, fun l v ↦ by simp⟩
      add_mem' := by
        intro z w hz hw y hy
        obtain ⟨az, bz⟩ := hz y hy
        obtain ⟨aw, bw⟩ := hw y hy
        constructor
        · ext u v : 2
          change ((fderiv ℝ B y) (z + w)) u v = 0
          rw [map_add]
          change ((fderiv ℝ B y) z) u v + ((fderiv ℝ B y) w) u v = 0
          simpa only [az, aw, ContinuousLinearMap.zero_apply] using
            (zero_add (0 : Space d))
        · intro l v
          rw [map_add, ContinuousLinearMap.add_apply, bz l v, bw l v, zero_add]
      smul_mem' := by
        intro c z hz y hy
        obtain ⟨az, bz⟩ := hz y hy
        constructor
        · ext u v : 2
          change ((fderiv ℝ B y) (c • z)) u v = 0
          rw [map_smul]
          change c • (((fderiv ℝ B y) z) u v) = 0
          simpa only [az, ContinuousLinearMap.zero_apply] using
            (smul_zero c : c • (0 : Space d) = 0)
        · intro l v
          rw [map_smul, ContinuousLinearMap.smul_apply, bz l v, smul_zero]
    }
  have hD : D ≠ ⊥ := by
    intro h
    have mem : w ∈ D := fixedW
    rw [h] at mem
    change w = 0 at mem
    exact nonzero mem
  refine ⟨p, hp, near, s, hs, sub, D, hD, ?_⟩
  intro y hy z hz
  have allFixed : fixed z := hz
  obtain ⟨stationary, slots⟩ := allFixed y hy
  exact ⟨stationary, slots, multiplication d Ω B hΩ smooth symmetric midpoint
    p s hs sub z allFixed y hy⟩

end OMA.R_arxiv_2609_07551_R1_H2_R1
