import Mathlib

/-!
# Arithmetic sums of Marczewski null sets

Source: https://mathoverflow.net/questions/319074
Credit: @markbentzjr

A set `A ⊆ ℝ` belongs to the Marczewski ideal `s⁰` when every nonempty perfect set of reals
has a nonempty perfect subset disjoint from `A`. The question asks whether such a set can
nevertheless be an additive basis of finite order: can finitely many copies of `A`, with
repetition allowed, sum to all of `ℝ`?

The proposition below is the positive form of that existence question: there is a Marczewski
null set `A` and a finite number `m ≥ 2` of summands such that every real number is a sum of
`m` elements of `A`.

## Conventions

* Mathlib's `Perfect` means closed and dense-in-itself. Nonemptiness is imposed separately,
  matching the standard descriptive-set-theoretic use of “perfect set” in the question.
* The `m`-fold sumset allows repeated use of the same element of `A`; it is
  `{x₁ + ⋯ + xₘ | xᵢ ∈ A}`.
* The existential quantification over `m` formalizes the question's alternatives
  `A + A = ℝ` or, more generally, a finite iterated sum equal to `ℝ`.
* Nothing is assumed about measurability or cardinality of `A` beyond membership in `s⁰`.
-/

namespace OMA.S_mo_319074

/-- The Marczewski ideal `s⁰` on the real line. -/
def IsMarczewskiNull (A : Set ℝ) : Prop :=
  ∀ P : Set ℝ, Perfect P → P.Nonempty →
    ∃ P' : Set ℝ, Perfect P' ∧ P'.Nonempty ∧ P' ⊆ P ∧ P' ∩ A = ∅

/-- The `m`-fold sumset of `A`, with repetitions allowed. For `m = 0` this is `{0}`. -/
noncomputable def iteratedSumSet (A : Set ℝ) (m : ℕ) : Set ℝ :=
  {x | ∃ f : Fin m → ℝ, (∀ i : Fin m, f i ∈ A) ∧ x = ∑ i : Fin m, f i}

/-- Positive form of the question: some Marczewski null set is an additive basis of finite
order at least two. -/
def ExistsMarczewskiNullAdditiveBasis : Prop :=
  ∃ A : Set ℝ, IsMarczewskiNull A ∧
    ∃ m : ℕ, 2 ≤ m ∧ iteratedSumSet A m = Set.univ

/-- Main formal statement of the question. -/
theorem main : ExistsMarczewskiNullAdditiveBasis := by
  sorry

end OMA.S_mo_319074
