import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Separation.Hausdorff

/-!
# Characterization of minimal homeomorphisms and constancy of invariant functions

Source: https://mathoverflow.net/questions/23793 (question body).

The question considers a minimal diffeomorphism `D` of a compact manifold `M` ("meaning there are
no nontrivial invariant subspaces") and asks for a partial converse to Connes's theorem on
idempotents in the crossed product `C(M) ⋊_D ℤ`. Here we formalize the foundational topological
characterization of minimal homeomorphisms on any topological space `X`:
1. Every closed `D`-invariant subset (`D '' F = F`) is either `∅` or `Set.univ` if and only if
   every two-sided `ℤ`-orbit `{D^n x | n : ℤ}` is dense in `X`.
2. Under this minimality condition, every continuous `D`-invariant function `f : X → Y` into a
   Hausdorff space `Y` (in particular `Y = ℝ`) is constant.

Credit: @yhay81

Not stated here: smooth manifold structure, first cohomology, the crossed product C*-algebra
`C(M) ⋊_D ℤ`, Connes's theorem on nontrivial idempotents, and the open-ended question about a
partial converse constructing Powers-Rieffel-type projections.
-/

namespace OMA.S_mo_23793

/-- Two-sided integer iterate of a homeomorphism `D : X ≃ₜ X`. -/
def iterZ {X : Type*} [TopologicalSpace X] (D : X ≃ₜ X) : ℤ → X → X
  | Int.ofNat n => D^[n]
  | Int.negSucc n => D.symm^[n + 1]

/-- The full `ℤ`-orbit `{D^n x | n : ℤ}` of a point `x : X` under a homeomorphism `D`. -/
def orbit {X : Type*} [TopologicalSpace X] (D : X ≃ₜ X) (x : X) : Set X :=
  Set.range (fun n : ℤ => iterZ D n x)

/-- A homeomorphism `D : X ≃ₜ X` has no nontrivial closed `D`-invariant subsets if and only if
every two-sided `ℤ`-orbit is dense; in that case, every continuous `D`-invariant function into a
Hausdorff space is constant. -/
theorem main :
    ∀ {X : Type*} [TopologicalSpace X] (D : X ≃ₜ X),
      ((∀ F : Set X, IsClosed F → D '' F = F → F = ∅ ∨ F = Set.univ) ↔
        ∀ x : X, Dense (orbit D x)) ∧
      ((∀ F : Set X, IsClosed F → D '' F = F → F = ∅ ∨ F = Set.univ) →
        ∀ {Y : Type*} [TopologicalSpace Y] [T2Space Y] (f : X → Y),
          Continuous f → (∀ x : X, f (D x) = f x) → ∀ x y : X, f x = f y) := by
  sorry

end OMA.S_mo_23793
