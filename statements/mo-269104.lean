import Mathlib
/-! # Mountain Pass Theorem on a non-vector space
https://mathoverflow.net/questions/269104
-/
namespace OMA.S_mo_269104
open Filter Topology Set
open scoped Manifold
/-- Palais–Smale compactness measured by the energy lost in one descent step. -/
def StepCompact {M : Type*} [TopologicalSpace M] (I : M → ℝ) (D : M → M) : Prop :=
  ∀ (x : ℕ → M) (c : ℝ), Tendsto (I ∘ x) atTop (𝓝 c) →
    Tendsto (fun n => I (x n) - I (D (x n))) atTop (𝓝 0) →
    ∃ y : M, ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (x ∘ k) atTop (𝓝 y)
/-- Sublevel path connectivity at height b. -/
def Reach {M : Type*} [TopologicalSpace M] (I : M → ℝ) (o p : M) (b : ℝ) : Prop :=
  ∃ γ : Path o p, ∀ t, I (γ t) ≤ b

theorem main : ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) 1 M]
    (I : M → ℝ) (hI : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 1 I) (o p : M),
    Nonempty (Path o p) → I o = 0 → I p < 0 →
    (∃ U ∈ 𝓝 o, ∀ x ∈ U, x ≠ o → 0 < I x) →
    ∀ D : C(M,M), D o = o → (∀ x, I (D x) ≤ I x) →
    (∀ x, I (D x) = I x → mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) I x = 0) →
    Reach I (D p) p 0 → StepCompact I D →
    ∃ x, 0 < I x ∧ mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) I x = 0 := by sorry
end OMA.S_mo_269104
