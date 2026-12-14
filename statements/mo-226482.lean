import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Ultrafilter lemma and existence of free ultrafilters on infinite sets

Source: https://mathoverflow.net/questions/226482 (question body discussing free ultrafilters
on infinite sets and third comment stating the ultrafilter lemma that every proper filter
extends to an ultrafilter).
Credit: @yhay81

For any type `α`:
1. (Ultrafilter lemma) Every proper filter `F : Filter α` (`F.NeBot`) extends to an
   ultrafilter `U : Ultrafilter α` with `(U : Filter α) ≤ F`;
2. (Principal vs. free characterization) An ultrafilter `U : Ultrafilter α` is principal
   (`∃ a : α, U = pure a`) if and only if `∃ a : α, {a} ∈ U`, if and only if `U` contains
   a finite set (`∃ s : Set α, s.Finite ∧ s ∈ U`);
3. (Free ultrafilters on infinite sets) For every infinite type `α`, there exists a free
   (non-principal) ultrafilter `U : Ultrafilter α` extending `Filter.cofinite`.

Not stated here: the ZF-relative independence question of whether Łoś's theorem together with
the existence of a free ultrafilter (or free ultrafilters on every infinite set) implies the
full Axiom of Choice (the question's open inquiry).
-/

namespace OMA.S_mo_226482

theorem main :
    (∀ (α : Type) (F : Filter α) [F.NeBot],
      ∃ U : Ultrafilter α, (U : Filter α) ≤ F) ∧
    (∀ (α : Type) (U : Ultrafilter α),
      ((∃ a : α, U = pure a) ↔ (∃ a : α, ({a} : Set α) ∈ U)) ∧
      ((∃ a : α, U = pure a) ↔ (∃ s : Set α, s.Finite ∧ s ∈ U))) ∧
    (∀ (α : Type) [Infinite α],
      ∃ U : Ultrafilter α, (U : Filter α) ≤ Filter.cofinite ∧ ∀ a : α, U ≠ pure a) := by
  sorry

end OMA.S_mo_226482
