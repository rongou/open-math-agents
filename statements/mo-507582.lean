import Mathlib

/-!
# Compatibility of definitions of manifolds between atlas and structure ring in abstract setting (uniqueness of sheaf recovery)

Source: https://mathoverflow.net/questions/507582 (Liding Yao, 29 January 2026)
Credit: @sobrien032

“My first question is, how (or whether) we can recover one from the other?”
“But how do we construct $\mathcal O_X$ canonically out of $\Gamma$? Do we need extra assumptions on these two structures?”

Scope: narrower than the question. main states only uniqueness of the original embedded real-function sheaf from its pullback-preserving pseudogroup on a locally compact Hausdorff second-countable space.

`main` states that any two such locally ringed subsheaves of continuous real functions on the same
model space are equal if their collections of section-preserving homeomorphisms agree on every
pair of open sets.

* We use the separation, local compactness and countability conditions suggested for the abstract
  model space. Sections on an open `U` form a unital subring of Mathlib's continuous maps
  `C(U, ℝ)`, with pointwise operations and the ordinary restrictions. The local membership
  condition, together with closure under restriction, is precisely the sheaf condition for a
  subsheaf of continuous functions. Compatible sections glue uniquely as continuous functions,
  and local membership puts the glued function in the subring. Equality of embedded sheaves is
  equality of these subrings on every open.
* Locality of the stalks is expressed by requiring that each local section `f` or `1 - f`
  is invertible after restriction to some open neighborhood of the given point. Evaluation at
  that point distinguishes the zero and unit germs. Every germ is represented by a section,
  and an inverse of a germ can be witnessed after shrinking to a common neighborhood.
* For every pair of opens and every homeomorphism between them, the defining test ranges over
  all continuous real functions on the target. Membership must be equivalent to membership
  after pullback, as in the question. Arbitrary functions give the same test because continuity
  itself is preserved and reflected by a homeomorphism.
* Recovery here means recovering the original embedded sheaf. The existence of a compatible
  sheaf for an arbitrary pseudogroup, the atlas comparison, the topology and completeness
  questions, and the update's general composition question are outside this uniqueness claim.
  The convergence proposal also leaves the meaning of set convergence unspecified.
-/

namespace OMA.S_mo_507582

open TopologicalSpace

variable {X : Type*} [TopologicalSpace X]

/-- Restriction of a continuous function along an inclusion of open subsets. -/
def restrict {U V : Opens X} (i : V ≤ U) (f : C(U, ℝ)) : C(V, ℝ) :=
  f.comp (ContinuousMap.inclusion i)

/-- Invertibility on some open neighborhood of a point of the domain. -/
def UnitNear (sections : ∀ U : Opens X, Subring C(U, ℝ)) {U : Opens X}
    (x : U) (f : C(U, ℝ)) : Prop :=
  ∃ (V : Opens X) (i : V ≤ U), (x : X) ∈ V ∧
    ∃ g ∈ sections V, restrict i f * g = 1

/-- An embedded subsheaf of continuous real functions with local rings as stalks. -/
structure FunctionSheaf (X : Type*) [TopologicalSpace X] where
  sections : ∀ U : Opens X, Subring C(U, ℝ)
  restrict_mem : ∀ {U V : Opens X} (i : V ≤ U) {f : C(U, ℝ)},
    f ∈ sections U → restrict i f ∈ sections V
  mem_of_locally : ∀ {U : Opens X} {f : C(U, ℝ)},
    (∀ x : U, ∃ (V : Opens X) (i : V ≤ U), (x : X) ∈ V ∧
      restrict i f ∈ sections V) → f ∈ sections U
  stalk_local : ∀ {U : Opens X} (x : U) {f : C(U, ℝ)},
    f ∈ sections U → UnitNear sections x f ∨ UnitNear sections x (1 - f)

/-- The homeomorphisms from `U` to `V` satisfying the question's proposed pullback test. -/
def preservingHomeomorphisms (O : FunctionSheaf X) (U V : Opens X) : Set (U ≃ₜ V) :=
  { e | ∀ f : C(V, ℝ), f ∈ O.sections V ↔ f.comp ⟨e, e.continuous⟩ ∈ O.sections U }

/-- The pullback-preserving pseudogroup uniquely determines the embedded sheaf. -/
theorem main :
    ∀ (X : Type) [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
      [SecondCountableTopology X],
      Function.Injective (preservingHomeomorphisms (X := X)) := by
  sorry

end OMA.S_mo_507582
