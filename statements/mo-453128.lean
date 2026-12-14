import Mathlib

/-!
# Quasi-completion by bounded uniform approximation on dual test sets

Source: https://mathoverflow.net/questions/453128

Use the weak dual of `E`. Its equicontinuous sets are the test sets.
For a family of linear maps it suffices to check equicontinuity at zero. The ambient function space carries uniform convergence on
these test sets. The Grothendieck realization consists of the linear
functions whose restriction to each test set is weakly continuous.

Here is a description by well-founded derivations in the full function
space. Start with evaluations on `E` and allow addition and scalar
multiplication. A bounded approximation step takes a family of already
generated functions, with a common bound on each test set, and adds any
function that can be uniformly approximated by that family on every test set.
The bounds and the approximating functions may depend on the test set. The
rules use only scalar evaluations and do not require testing continuity or
quasi-completeness during the construction.
-/

noncomputable section

open Set Filter Topology
open scoped UniformConvergence

namespace OMA.S_mo_453128

variable (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E]

/-- Equicontinuity of a family of linear functionals, expressed at zero. -/
def testSets : Set (Set (WeakDual 𝕜 E)) :=
  {S | ∀ ε : ℝ, 0 < ε → ∃ U ∈ 𝓝 (0 : E), ∀ x ∈ U, ∀ φ ∈ S, ‖φ x‖ < ε}

/-- The full function space with uniform convergence on equicontinuous sets. -/
abbrev Ambient := WeakDual 𝕜 E →ᵤ[testSets 𝕜 E] 𝕜

/-- Read a function in the uniform convergence space as an ordinary function. -/
abbrev values (f : Ambient 𝕜 E) : WeakDual 𝕜 E → 𝕜 :=
  UniformOnFun.toFun (testSets 𝕜 E) f

/-- The image of a vector under Grothendieck's evaluation map. -/
def evaluation (x : E) : Ambient 𝕜 E :=
  UniformOnFun.ofFun (testSets 𝕜 E) (fun φ => φ x)

/-- The underlying set of Grothendieck's realization of the completion. -/
def InCompletion (f : Ambient 𝕜 E) : Prop :=
  (∀ φ ψ, values 𝕜 E f (φ + ψ) = values 𝕜 E f φ + values 𝕜 E f ψ) ∧
  (∀ (c : 𝕜) φ, values 𝕜 E f (c • φ) = c * values 𝕜 E f φ) ∧
  (∀ S ∈ testSets 𝕜 E, Continuous (fun φ : S => values 𝕜 E f φ))

/-- A family of functions has a common magnitude bound on each test set. -/
def HasBounds (A : Set (Ambient 𝕜 E)) : Prop :=
  ∀ S ∈ testSets 𝕜 E, ∃ C : ℝ, ∀ g ∈ A, ∀ φ ∈ S, ‖values 𝕜 E g φ‖ ≤ C

/-- Approximation on one equicontinuous set at a time. -/
def Approximates (A : Set (Ambient 𝕜 E)) (f : Ambient 𝕜 E) : Prop :=
  ∀ S ∈ testSets 𝕜 E, ∀ ε : ℝ, 0 < ε →
    ∃ g ∈ A, ∀ φ ∈ S, dist (values 𝕜 E g φ) (values 𝕜 E f φ) < ε

/-- Derivations from evaluations using linear operations and bounded uniform approximation. -/
inductive Generated : Ambient 𝕜 E → Prop
  | eval (x : E) : Generated (evaluation 𝕜 E x)
  | add {f g} : Generated f → Generated g → Generated (f + g)
  | smul (c : 𝕜) {f} : Generated f → Generated (c • f)
  | approx {f} (A : Set (Ambient 𝕜 E)) : (∀ g ∈ A, Generated g) →
      HasBounds 𝕜 E A → Approximates 𝕜 E A f → Generated f

theorem main :
    ∀ (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
      [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
      (f : Ambient 𝕜 E),
    Generated 𝕜 E f ↔
      ∀ M : Submodule 𝕜 (Ambient 𝕜 E), (∀ g ∈ M, InCompletion 𝕜 E g) →
        QuasiCompleteSpace 𝕜 M → (∀ x : E, evaluation 𝕜 E x ∈ M) → f ∈ M := by sorry

end OMA.S_mo_453128
