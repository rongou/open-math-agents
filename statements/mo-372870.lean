import Mathlib
/-! # Weak unique continuation for planar minimal graphs
https://mathoverflow.net/questions/372870

We use the classical parametric characterization of a smooth minimal surface:
locally it admits regular conformal harmonic parametrizations. The horizontal
projection of such a chart for a graph is a coordinate homeomorphism.
-/
namespace OMA.S_mo_372870
open scoped ContDiff
abbrev GraphMap {k : ℕ} (p : ℂ → ℂ) (u : ℂ → Fin k → ℝ) (z : ℂ) : EuclideanSpace ℝ (Fin (2+k)) :=
  WithLp.toLp 2 (Fin.append ![(p z).re, (p z).im] (u (p z)))

def MinimalGraph {k : ℕ} (Ω : Set ℂ) (u : ℂ → Fin k → ℝ) : Prop :=
  ∀ x ∈ Ω, ∃ p : OpenPartialHomeomorph ℂ ℂ, x ∈ p.target ∧ p.target ⊆ Ω ∧ IsPreconnected p.source ∧
    (∀ z ∈ p.source, let D := fderiv ℝ (GraphMap p u) z; inner ℝ (D 1) (D Complex.I) = 0 ∧ ‖D 1‖ = ‖D Complex.I‖ ∧ D 1 ≠ 0) ∧
    (∀ i, ∀ z ∈ p.source, InnerProductSpace.HarmonicAt (fun w => GraphMap p u w i) z)

theorem main : ∀ (k : ℕ) (Ω U : Set ℂ) (u : ℂ → Fin k → ℝ), IsOpen Ω → IsConnected Ω → ContDiffOn ℝ ∞ u Ω → MinimalGraph Ω u → IsOpen U → U.Nonempty → U ⊆ Ω → Set.EqOn u 0 U → Set.EqOn u 0 Ω := by sorry
end OMA.S_mo_372870
