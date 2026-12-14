import Mathlib

/-!
# Polygons with centroid at the origin on a compact codimension one submanifold

Source: https://mathoverflow.net/questions/203390
Listed on the desk as https://lefttosolve.com/p/mo-203390

The source (question by Ali Taghavi, MathOverflow, CC BY-SA) asks: let `M` be a compact codimension
one submanifold of `ℝⁿ` which does not contain `0`, and suppose the origin lies in a bounded
component of the complement of `M`. Is it true that for every `k > 1` there are distinct points
`z₁, …, z_k` in `M` with `z₁ + ⋯ + z_k = 0`?

Which part is stated. The question is a yes/no question, and it is open. `main` states its
affirmative reading in the universal form the source asks about: for every `n ≥ 2`, every compact
codimension one submanifold `M ⊆ ℝⁿ` with `0 ∉ M` and `0` in a bounded component of `ℝⁿ ∖ M`, and
every `k > 1`, there are pairwise distinct `z : Fin k → ℝⁿ` with all `z i ∈ M` and `∑ i, z i = 0`.
A proof answers the question yes; a counterexample refutes this reading.

Conventions and readings.
- The ambient space is `EuclideanSpace ℝ (Fin n)`. The hypothesis `2 ≤ n` is part of the reading:
  the source's motivation is curves in the plane (`n = 2`) and higher-dimensional analogues. For
  `n = 1` the claim is false (`M = {-1, 1}`, `k = 3`), so the question concerns `n ≥ 2`.
- "Compact codimension one submanifold" is read in the smooth sense (the question is tagged
  smooth-manifolds): `M` is compact and each point of `M` has an open neighbourhood `U` in which
  `M ∩ U` is the zero set of a `C^∞` function `f` with nonzero derivative on `U` (an embedded
  smooth hypersurface without boundary; `IsCodimOneSubmanifold`).
- The source's phrase "the origin lies in the bounded component of `ℝⁿ - {0}`" cannot be literal,
  since `0 ∉ ℝⁿ - {0}`. It is read as the complement of `M`, the component being the connected
  component of `0` in `Mᶜ` (`connectedComponentIn Mᶜ 0`), which must be bounded. For connected
  `M` this is the unique bounded component; for disconnected `M`, `0` then lies in the bounded
  component of the complement of some connected component of `M`, so allowing disconnected `M`
  does not change the question.
- "Distinct points" is `Function.Injective`. The centroid condition `∑ zᵢ = 0` is the sum condition
  of the source.
- The one answer on the page (not accepted) argues via Eckmann's theorem on means; that argument
  gives a `k`-tuple of points of `M` with sum `0` in which points may repeat, while the question
  asks for distinct points (the vertices of a polygon).
- No natural-number subtraction, division or junk values occur in the statement.
-/

namespace OMA.S_mo_203390

/-- `M` is a codimension one submanifold of the ambient space, in the sense of an
embedded hypersurface without boundary: each point of `M` has an open neighbourhood `U` and a
smooth function `f` with nonzero derivative on `U` such that `M ∩ U` is the zero set of `f` in `U`. -/
def IsCodimOneSubmanifold {n : ℕ} (M : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ x ∈ M, ∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧ x ∈ U ∧
    ∃ f : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧
      (∀ y ∈ U, fderiv ℝ f y ≠ 0) ∧ M ∩ U = {y | y ∈ U ∧ f y = 0}

/-- For every `n ≥ 2` and every compact codimension one submanifold `M ⊆ ℝⁿ` with `0 ∉ M` such that
`0` lies in a bounded component of `ℝⁿ ∖ M`, and for every `k > 1`, there are pairwise distinct
points `z 0, …, z (k-1)` of `M` whose sum is `0`. -/
theorem main :
    ∀ n : ℕ, 2 ≤ n → ∀ M : Set (EuclideanSpace ℝ (Fin n)),
      IsCompact M → IsCodimOneSubmanifold M → (0 : EuclideanSpace ℝ (Fin n)) ∉ M →
      Bornology.IsBounded (connectedComponentIn Mᶜ (0 : EuclideanSpace ℝ (Fin n))) →
      ∀ k : ℕ, 1 < k → ∃ z : Fin k → EuclideanSpace ℝ (Fin n),
        Function.Injective z ∧ (∀ i, z i ∈ M) ∧ ∑ i, z i = 0 := by
  sorry

end OMA.S_mo_203390
