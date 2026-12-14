import Mathlib.SetTheory.Cardinal.Ordinal

/-!
# Ordinal cardinality comparison via intermediate initial ordinals

Source: https://mathoverflow.net/questions/421221 (comment by Wojowu on the unanswered question).
Credit: @yhay81

In the comments on the question, Wojowu remarks that for any two ordinals $\gamma, \lambda$,
there is an injection from $\gamma$ to $\lambda$ (i.e. $|\gamma| \le |\lambda|$) if and only
if there is no cardinal $\kappa$ with $\lambda < \kappa \le \gamma$ (identifying cardinals
with their initial ordinals `κ.ord`). This statement formalizes that equivalence in universe `0`
using Mathlib's `Ordinal.card` and `Cardinal.ord`.

Not stated here: the question's main query on the consistency strength of countable transitive
models of ZFC + GCH and forcing failures of CH.
-/

namespace OMA.S_mo_421221

/-- For any two ordinals `γ` and `λ`, `γ.card ≤ λ.card` if and only if there is no cardinal `κ`
whose initial ordinal satisfies `λ < κ.ord ≤ γ`. -/
theorem main :
    ∀ γ δ : Ordinal.{0},
      γ.card ≤ δ.card ↔ ¬ ∃ κ : Cardinal.{0}, δ < κ.ord ∧ κ.ord ≤ γ := by
  sorry

end OMA.S_mo_421221
