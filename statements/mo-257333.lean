import Mathlib
/-! # Estimating the size of a subset of ℝ^N
https://mathoverflow.net/questions/257333
-/
namespace OMA.S_mo_257333
open Filter MeasureTheory
abbrev V (N : ℕ) := EuclideanSpace ℝ (Fin N)
def shell (N : ℕ) : Set (V N) := {x | Real.sqrt N / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * Real.sqrt N}
noncomputable def score {N : ℕ} (x y : V N) (i : Fin N) : ℝ :=
  (inner ℝ x y / (‖x‖ * ‖y‖))^2 / ((i.val : ℝ) + 1)
/-- The relative-volume implication holds only vacuously: no such universal positive-density lower estimate exists. -/
theorem main : ∀ (M : ∀ N, V N ≃ₗ[ℝ] V N) (b : ∀ N, Module.Basis (Fin N) ℝ (V N))
  (P : ∀ N, Set (V N)), (∀ N x i, inner ℝ (M N x) (b N i) = x i) →
  (∀ᶠ N in atTop, ∀ i, b N i ∈ shell N) → (∀ N, P N ⊆ shell N) →
  (∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ᶠ N in atTop, ∀ s ∈ P N, ∀ i : Fin N, k ≤ i.val + 1 → score (M N s) (b N i) i ≤ C / (N : ℝ)^3) →
  (let lower := ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ᶠ N in atTop, ∀ s ∈ shell N,
     d * N ≤ (((Finset.univ : Finset (Fin N)).filter (fun i => c / (N : ℝ)^3 ≤ score (M N s) (b N i) i)).card : ℝ)
   ¬ lower ∧ (lower → Tendsto (fun N => volume (P N) / volume (shell N)) atTop (nhds 0))) := by sorry
end OMA.S_mo_257333
