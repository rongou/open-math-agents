import Mathlib

/-!
# Parallelizability of exotic structure

Source: https://mathoverflow.net/questions/62997
Asker: Sam Nariman
Credit: @evnsnclr

Can a smooth vector bundle be trivial as a topological vector bundle without being
trivial as a smooth vector bundle? The existence question is written as the negation
of the assertion that topological triviality always implies smooth triviality.

The last sentence of the post asks whether a bundle can be trivial in the topological
category but not in the smooth category. The tangent bundle and BO(7) in the preceding
sentences give the convention of finite-rank real vector bundles. The base is a
finite-dimensional Hausdorff second-countable smooth manifold without boundary,
using the usual smooth-manifold convention for the setting of the post. Triviality
in either category means a global fiberwise linear trivialization over the identity
on the base. Smoothness means C-infinity in both directions.

Not stated here: the opening assertion about all smooth structures on S^7, which the
post gives as an already answered example, and the broader question of comparing
tangent bundles across smooth structures, which the comments raise separately.

Control: on the trivial real line bundle over ℝ, at x = ±1/10 and ±1/100,
scaling by 1 + |x| and then dividing by it returned the original fiber coordinate.
At fiber coordinate 1, the difference quotients at 0 were −1 and 1 on the two
sides, versus 0 on both sides for the smooth identity trivialization.

Torsten Ekedahl answers the existence question by smoothing continuous sections.
https://mathoverflow.net/questions/62997/parallelizability-of-exotic-structure#comment158115_62997
-/

namespace OMA.S_mo_62997

open Bundle
open scoped Manifold ContDiff

universe u v

abbrev Coordinates (n : ℕ) := EuclideanSpace ℝ (Fin n)

theorem main :
    ¬ (∀ (m r : ℕ) (B : Type u) [TopologicalSpace B] [T2Space B]
      [SecondCountableTopology B] [ChartedSpace (Coordinates m) B]
      [IsManifold (𝓘(ℝ, Coordinates m)) ∞ B]
      (E : B → Type v) [∀ x, TopologicalSpace (E x)] [∀ x, AddCommMonoid (E x)]
      [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace (Coordinates r) E)]
      [FiberBundle (Coordinates r) E] [VectorBundle ℝ (Coordinates r) E]
      [ContMDiffVectorBundle ∞ (Coordinates r) E (𝓘(ℝ, Coordinates m))],
      (∃ e : Trivialization (Coordinates r) (TotalSpace.proj (F := Coordinates r) (E := E)),
        e.baseSet = Set.univ ∧ e.IsLinear ℝ) →
      ∃ e : Trivialization (Coordinates r) (TotalSpace.proj (F := Coordinates r) (E := E)),
        e.baseSet = Set.univ ∧ e.IsLinear ℝ ∧
        ContMDiff ((𝓘(ℝ, Coordinates m)).prod (𝓘(ℝ, Coordinates r)))
          ((𝓘(ℝ, Coordinates m)).prod (𝓘(ℝ, Coordinates r))) ∞ e ∧
        ContMDiff ((𝓘(ℝ, Coordinates m)).prod (𝓘(ℝ, Coordinates r)))
          ((𝓘(ℝ, Coordinates m)).prod (𝓘(ℝ, Coordinates r))) ∞
          e.toOpenPartialHomeomorph.symm) := by
  sorry

end OMA.S_mo_62997
