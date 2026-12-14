import Mathlib

/-!
# Exhaustion of a manifold by open $n$-cells

Source: https://mathoverflow.net/questions/352189
Credit: @aysms

Question (as posed): suppose a differentiable manifold `M^n` has an exhaustion
`M = ⋃ U_i` with `U_i ⊆ U_{i+1}`, where each `U_i` is diffeomorphic to `ℝ^n`. Is `M`
diffeomorphic to `ℝ^n`? (The source notes that for `n ≠ 4` the answer is yes, by the uniqueness of
the smooth structure on `ℝ^n`, so only the four-dimensional case is in question.)

Conventions.
* "Differentiable manifold" is read as a `C^∞` manifold without boundary modelled on `ℝ^n`
  (`𝓡 n`), with a Hausdorff and second countable topology. Both conditions follow anyway from the
  exhaustion hypothesis, since any two points, and any countable family of the `U_i`, lie in a
  common `U_i` or in a countable union of them.
* The `U_i` are open subsets (`TopologicalSpace.Opens M`) with the induced smooth structure,
  indexed by `i : ℕ`; `U_i ⊆ U_{i+1}` is `Monotone U`.
* "Diffeomorphic" means a `C^∞` diffeomorphism (`Diffeomorph … ∞`), and `ℝ^n` is
  `EuclideanSpace ℝ (Fin n)` with its standard smooth structure.
* The statement is for every dimension `n`, as the question is posed; the case `n = 4` is the
  open one.
* The statement records the affirmative answer, as the question is posed.
-/

namespace OMA.S_mo_352189

open scoped Manifold ContDiff

universe u

theorem main :
    ∀ (n : ℕ) (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
      (U : ℕ → TopologicalSpace.Opens M), Monotone U → (⋃ i, (U i : Set M)) = Set.univ →
      (∀ i, Nonempty (Diffeomorph (𝓡 n) (𝓡 n) (U i) (EuclideanSpace ℝ (Fin n)) ∞)) →
        Nonempty (Diffeomorph (𝓡 n) (𝓡 n) M (EuclideanSpace ℝ (Fin n)) ∞) := by
  sorry

end OMA.S_mo_352189
