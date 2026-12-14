import Mathlib

/-!
# Comparing smooth-path tests with Brownian event probabilities

MathOverflow 128276 asks whether a condition on the target event alone
makes the proposed probability bound valid for every tested event. Consider
the identity equation dX = dW with zero initial value. Its reconstruction on
a smooth path is f(t) - f(0), by the fundamental theorem of calculus.

The universal bound holds exactly for targets of Wiener probability one.
Even when the target is closed and both events contain the zero path, the
gap can be arbitrarily close to one. The counterexamples are closed in the
compact-open topology, hence also in the stronger uniform topology from
the question. They pass the test even on every path right-differentiable
at zero, which includes all continuously differentiable paths.

A separate sufficient condition uses joint approximation: if test paths
and their reconstructions converge almost surely to the solution and the
driving noise, the comparison holds for open source and closed target
events. This implication requires no coefficient hypotheses in itself.

Source: user32372, https://mathoverflow.net/questions/128276/
Lean formalization by @jh005479-sudo using Mathlib.
-/

noncomputable section
namespace OMA.S_mo_128276

section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology

abbrev Path := C(ℝ≥0, ℝ)

def started : Set Path := {f | f 0 = 0}

def rightDifferentiable (f : Path) : Prop :=
  DifferentiableWithinAt ℝ (fun t : ℝ => f t.toNNReal) (Ici 0) 0

def reconstruct (f : Path) : Path :=
  ⟨fun t => f t - f 0,f.continuous.sub continuous_const⟩

end

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology

theorem main :
    (∀ (g : ℝ → ℝ), ContDiff ℝ 1 g → ∀ t : ℝ≥0,
      (∫ u in (0:ℝ)..(t:ℝ), deriv g u) = g t - g 0) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (W : Ω → Path),
      IsPreBrownianReal (fun t ω => W ω t) P →
      (∀ F : Set Path,
        (∀ E : Set Path, IsClosed E →
          (∀ f ∈ E, rightDifferentiable f → reconstruct f ∈ F) →
          P (W ⁻¹' E) ≤ P (W ⁻¹' F)) ↔ P (W ⁻¹' F) = 1) ∧
      (∀ F : Set Path, IsClosed F → P (W ⁻¹' F) < 1 →
        ∃ E : Set Path, IsClosed E ∧ F ∩ started ⊆ E ∧
          (∀ f ∈ E, rightDifferentiable f → f ∈ F ∧ reconstruct f = f) ∧
          P (W ⁻¹' F) < P (W ⁻¹' E)) ∧
      P (W ⁻¹' {(0 : Path)}) = 0 ∧
      (∀ a : ℝ≥0∞, a < 1 → ∃ E : Set Path, IsClosed E ∧ (0 : Path) ∈ E ∧
        (∀ f ∈ E, rightDifferentiable f → f = 0) ∧ a < P (W ⁻¹' E))) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X W : Ω → Path)
      (T : Path → Path) (S : Path → Prop) (E F : Set Path),
      IsOpen E → IsClosed F → (∀ f ∈ E, S f → T f ∈ F) →
      (∀ᵐ ω ∂P, ∃ x : ℕ → Path, (∀ n, S (x n)) ∧
        Tendsto x atTop (𝓝 (X ω)) ∧ Tendsto (T ∘ x) atTop (𝓝 (W ω))) →
      P (X ⁻¹' E) ≤ P (W ⁻¹' F)) := by
  sorry

end OMA.S_mo_128276
