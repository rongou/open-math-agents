import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Interval.Finset.Fin

/-!
# (∞,2)-categories as colimits of orientals

Source: https://mathoverflow.net/questions/438959 (question body: for each `n ≥ 0`, the mapping
categories `O^n(i, j)` of the 2-categorical oriental `O^n` are the poset of nonempty subsets
`S ⊆ [n]` with `min(S) = i` and `max(S) = j`, ordered by inclusion).
Credit: @yhay81

For `n : ℕ` and `i j : Fin n`, we define `mappingSet n i j` to be the finite set of subsets
`S : Finset (Fin n)` such that `i ∈ S`, `j ∈ S`, and every `x ∈ S` satisfies `i ≤ x ∧ x ≤ j`
(which is equivalent to `S` being nonempty with `min S = i` and `max S = j`). We state its exact
cardinality: `1` when `i = j`, `2 ^ (j.val - i.val - 1)` when `i < j`, and `0` when `j < i`.

Not stated here: the strict 2-category / (∞,2)-category structure on orientals `O^n` and whether
`(∞,2)`-categories are homotopy colimits over orientals.
-/

namespace OMA.S_mo_438959

/-- The finite set of subsets `S ⊆ Fin n` with minimum `i` and maximum `j`. -/
def mappingSet (n : ℕ) (i j : Fin n) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powerset.filter fun S => i ∈ S ∧ j ∈ S ∧ ∀ x ∈ S, i ≤ x ∧ x ≤ j

theorem main :
    ∀ (n : ℕ) (i j : Fin n),
      (i = j → (mappingSet n i j).card = 1) ∧
      (i < j → (mappingSet n i j).card = 2 ^ (j.val - i.val - 1)) ∧
      (j < i → (mappingSet n i j).card = 0) := by
  sorry

end OMA.S_mo_438959
