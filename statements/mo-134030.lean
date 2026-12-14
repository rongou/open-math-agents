import Mathlib

namespace OMA.S_mo_134030

open CategoryTheory
open scoped ENNReal

universe u v

variable {X : Type u} [Groupoid.{v} X]

/-- The space of arrows, with its topology supplied separately from the unit space. -/
abbrev Arrow (X : Type u) [Groupoid.{v} X] := Σ x y : X, x ⟶ y

def arrowId (x : X) : Arrow X := ⟨x, x, 𝟙 x⟩

def arrowInv (g : Arrow X) : Arrow X := ⟨g.2.1, g.1, Groupoid.inv g.2.2⟩

def arrowComp (p : {p : Arrow X × Arrow X // p.1.2.1 = p.2.1}) : Arrow X :=
  ⟨p.1.1.1, p.1.2.2.1, p.1.1.2.2 ≫ eqToHom p.2 ≫ p.1.2.2.2⟩

/-- The source map is a local homeomorphism, and the groupoid operations are continuous. -/
structure Etale (X : Type u) [Groupoid.{v} X] [TopologicalSpace X]
    [TopologicalSpace (Arrow X)] : Prop where
  source_localHomeomorph : IsLocalHomeomorph (fun g : Arrow X => g.1)
  unit_continuous : Continuous (arrowId (X := X))
  inverse_continuous : Continuous (arrowInv (X := X))
  composition_continuous : Continuous (arrowComp (X := X))

abbrev SourceFiber (x : X) := Σ y : X, x ⟶ y

/-- The finitely supported vectors of ℓ²-norm at most one. -/
abbrev FiniteUnitBall (I : Type*) :=
  {ξ : I →₀ ℂ // ξ.sum (fun _ c => ‖c‖ ^ 2) ≤ 1}

/-- The norm of the regular convolution matrices. Testing against two finitely
supported unit-ball vectors computes the operator norm on each source fiber.
The extended codomain allows the same formula on arbitrary coefficient functions. -/
noncomputable def reducedNorm (f : Arrow X → ℂ) : ℝ≥0∞ :=
  ⨆ (x : X) (ξ : FiniteUnitBall (SourceFiber x)) (η : FiniteUnitBall (SourceFiber x)),
    ↑‖η.1.sum (fun g a =>
      ξ.1.sum (fun h b =>
        star a * f ⟨h.1, g.1, Groupoid.inv h.2 ≫ g.2⟩ * b))‖₊

variable [TopologicalSpace (Arrow X)]

def compactlySupportedContinuous (f : Arrow X → ℂ) : Prop :=
  Continuous f ∧ HasCompactSupport f

/-- The reduced completion in its canonical realization by coefficient functions.
The reduced norm dominates the supremum norm on coefficients, so every reduced
Cauchy sequence has a pointwise limit. The norm of the regular matrices computes
reduced distance to that limit by testing on finite vectors. -/
def ReducedCStar (X : Type u) [Groupoid.{v} X] [TopologicalSpace (Arrow X)] :=
  {a : Arrow X → ℂ // ∀ ε : ℝ, 0 < ε →
    ∃ s : Arrow X → ℂ, compactlySupportedContinuous s ∧
      reducedNorm (a - s) < ENNReal.ofReal ε}

/--
Pedro Resende, https://mathoverflow.net/questions/134030

For every locally compact Hausdorff étale groupoid, can each element of its reduced
C*-algebra be approximated in reduced norm by a continuous compactly supported
function whose support is contained in the support of that element?

The opening sentence makes second countability optional. The topology on the units
is identified with their subspace topology by the continuous unit section and
source map. The functions in the question are complex-valued, as in the usual
definition of the reduced groupoid C*-algebra. In (2), plain supp means closed
support on both sides, written tsupport in Lean. Resende distinguishes plain supp
from open support in his later discussion before Definition 5.29 of
https://arxiv.org/abs/2005.00933. Inclusion allows equality, as it must for
the zero element in the question.

Numerical controls used pair groupoids on one and two units. For each source
fiber, applying convolution to the coordinate unit vectors gave the original
coefficient matrix. The finite-vector formula on its leading singular vectors
agreed with the largest singular value. With s = a the reduced error was zero
and the supports were equal.

Example 2.4 of https://arxiv.org/abs/2412.05410 describes the HLS obstruction
for open support. The same obstruction applies to closed support after adjoining
a sequence of copies of the limit group, converging to that limit fiber.
-/
theorem main : ∀ (X : Type u) [Groupoid.{v} X] [TopologicalSpace X]
    [TopologicalSpace (Arrow X)] [LocallyCompactSpace (Arrow X)] [T2Space (Arrow X)],
    Etale X → ∀ (a : ReducedCStar X) (ε : ℝ), 0 < ε →
      ∃ s : Arrow X → ℂ, compactlySupportedContinuous s ∧
        reducedNorm (a.1 - s) < ENNReal.ofReal ε ∧ tsupport s ⊆ tsupport a.1 := by
  sorry

end OMA.S_mo_134030
