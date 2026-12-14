import Mathlib

/-!
# Holomorphic subbundles and spectral projections
https://mathoverflow.net/questions/381568

Work at an arbitrary point in a base chart and a holomorphic trivialization
of the ambient bundle (the tangent chart for TX). All conditions are germs,
so the coordinate functions can be extended arbitrarily outside the chart.
An adapted holomorphic frame is an invertible holomorphic matrix carrying
a fixed subspace to the varying fibers. One can use the fiber at the center
as the fixed subspace by a constant change of basis.

For a single subbundle the complement may be chosen locally. For an entire
eigensplitting the projections along the other eigenspaces are prescribed.
We start from the direct sum already obtained in the question and need
neither smoothness nor compactness for the two local tests.
-/

namespace OMA.S_mo_381568
open Filter Topology

abbrev Op (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] := F →L[ℂ] F

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- A holomorphic ambient frame adapted to the family of subspaces. -/
def HolSub (W : E → Submodule ℂ F) (x : E) : Prop :=
  ∃ B : E → Op F, ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ B y ∧ IsUnit (B y) ∧
    ∀ v, B y v ∈ W y ↔ v ∈ W x

/-- A retraction onto W, with no orthogonality requirement. -/
def Projects (P : Op F) (W : Submodule ℂ F) : Prop :=
  (∀ v, P v ∈ W) ∧ ∀ v ∈ W, P v = v

def eig (A : E → Op F) (μ : E → ℂ) (y : E) : Submodule ℂ F :=
  Module.End.eigenspace (A y).toLinearMap (μ y)

/-- Coordinate projections of the given direct sum of eigenspaces. -/
def Spectral {ι : Type} [Fintype ι] (A : E → Op F) (μ : ι → E → ℂ)
    (P : ι → E → Op F) (y : E) : Prop :=
  (∑ i, P i y) = 1 ∧ (∀ i, Projects (P i y) (eig A (μ i) y)) ∧
    ∀ i j, i ≠ j → ∀ v ∈ eig A (μ j) y, P i y v = 0

theorem main :
    ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
      [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] (x : E),
    (∀ W : E → Submodule ℂ F, HolSub W x ↔
      ∃ Q : E → Op F, ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ Q y ∧ Projects (Q y) (W y)) ∧
    (∀ {ι : Type} [Fintype ι] (A : E → Op F) (μ : ι → E → ℂ) (P : ι → E → Op F),
      (∀ᶠ y in 𝓝 x, Spectral A μ P y) →
      ((∀ i, HolSub (eig A (μ i)) x) ↔
        ∀ i, ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ (P i) y)) := by sorry

end OMA.S_mo_381568
