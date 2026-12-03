import Mathlib

/-!
# Borel measurability

Source: https://mathoverflow.net/questions/358157 (asked 2020-04-21 by "A beginner mathmatician")
Credit: Brandon Bodily (@brandonbodily · https://www.linkedin.com/in/brandon-bodily)

Question (verbatim): "Suppose we have two locally compact Hausdorff spaces $X$ and $Y$.
Let $i:X\to Y$ be a continuous injection. Under what condition the Borel $\sigma$-algebra
of $X$ and $i(X)$ are isomorphic via the map $i$?"

The question asks for a condition, so we state the standard sufficient one as a theorem:
**if `X` is σ-compact** (for a locally compact Hausdorff `X` this holds in particular when `X`
is second countable, via the Mathlib instance
`sigmaCompactSpace_of_locally_compact_second_countable`), then `i` is a Borel isomorphism
onto `i(X)`.

How each notion is read:
* "locally compact Hausdorff" for `X` and `Y`: `[LocallyCompactSpace _] [T2Space _]`, as in
  the source. (Local compactness of `Y` is part of the setting but the proof does not use it.)
* "Borel σ-algebra": `[MeasurableSpace _] [BorelSpace _]` on `X` and on `Y`. The Borel
  σ-algebra of the subspace `i(X) = Set.range i` is the subtype σ-algebra, which Mathlib's
  `Subtype.borelSpace` identifies with the Borel σ-algebra of the subspace topology.
* "isomorphic via the map `i`": there is a measurable equivalence `e : X ≃ᵐ Set.range i`
  whose underlying map is `i`, i.e. `(e x : Y) = i x` for all `x`.
* We also state `MeasurableEmbedding i`: `i` is injective and measurable and sends every
  Borel subset of `X` to a Borel subset of `Y`. This is a little more than the question
  asks, because it also says that `i(X)` itself is Borel in `Y`.
-/

namespace OMA.S_mo_358157

universe u v

theorem main : ∀ (X : Type u) (Y : Type v) [TopologicalSpace X] [LocallyCompactSpace X]
    [T2Space X] [SigmaCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [LocallyCompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (i : X → Y), Continuous i → Function.Injective i →
      MeasurableEmbedding i ∧ ∃ e : X ≃ᵐ Set.range i, ∀ x, (e x : Y) = i x := by
  sorry

end OMA.S_mo_358157
