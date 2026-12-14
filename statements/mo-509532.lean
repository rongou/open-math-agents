import Mathlib.Data.Set.Finite.Basic

/-!
# What is known about the structure of cardinalities under Church's thesis?

Source: https://mathoverflow.net/questions/509532
Credit: @yhay81

The question asks about the structure of cardinalities in constructive set theory
under Church's thesis (e.g. in the effective topos / realizability models). As
explained in Comment [2], a central phenomenon is the existence of Dedekind-finite
infinite subsets of `ℕ` (externally realized by immune sets): given any countable
enumeration `(W_n)_{n ∈ ℕ}` of infinite subsets of `ℕ` (such as all infinite
computably enumerable subsets of `ℕ`), there exists an infinite subset `I ⊆ ℕ`
that contains no `W_n` as a subset.

We formalize this classical Post / Dekker-Myhill existence theorem for immune sets
relative to any countable family of infinite subsets of `ℕ`.
-/

namespace OMA.S_mo_509532

theorem main :
    ∀ W : ℕ → Set ℕ, (∀ n : ℕ, (W n).Infinite) →
      ∃ I : Set ℕ, I.Infinite ∧ ∀ n : ℕ, ¬ (W n ⊆ I) := by
  sorry

end OMA.S_mo_509532
