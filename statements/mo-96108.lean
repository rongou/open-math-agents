import Mathlib.Order.Filter.Ultrafilter.Basic

/-! # Non-principal ultrafilter extension of arbitrary proper filters (refuted claim)
Source: https://mathoverflow.net/questions/96108 (question body, refuted in first comment)

In the question body, the asker states the ultrafilter theorem on a set `A` as
"every filter over a set `A` can be extended to a non-principal ultrafilter".
The first comment points out that this formulation is false because a principal
ultrafilter cannot be extended to a non-principal ultrafilter.

We formalize this stated claim: for every infinite type `A` and every proper
filter `F : Filter A` (`F.NeBot`), there exists a non-principal ultrafilter
`U : Ultrafilter A` (`∀ a : A, (U : Filter A) ≠ pure a`) extending `F`
(`(U : Filter A) ≤ F`). This claim is false and is refuted by `OMA.disproof`.

Credit: @yhay81

Not stated: independence results between `DC_κ`, the ultrafilter theorem, and
uniformization.
-/
namespace OMA.S_mo_96108

theorem main :
    ∀ (A : Type) [Infinite A] (F : Filter A), F.NeBot →
      ∃ U : Ultrafilter A, (U : Filter A) ≤ F ∧ ∀ a : A, (U : Filter A) ≠ pure a := by
  sorry

end OMA.S_mo_96108
