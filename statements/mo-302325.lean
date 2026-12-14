import Mathlib

/-!
# What is the relation of total functions in second order arithmetic and fast growing hierarchies?

Source: https://mathoverflow.net/questions/302325
Credit: @pankajarm

What is stated: the first question (can second order arithmetic define all the functions of a
fast growing hierarchy, for every countable ordinal, and prove them total?) has answer no, for a
counting reason. Take any family f indexed by ordinals such that for countable alpha < beta the
function f beta eventually strictly dominates f alpha (the defining growth property of a fast
growing hierarchy along countable ordinals, with any choice of fundamental sequences). Take any
enumeration code k (k a natural number) of the functions defined by formulas of second order
arithmetic. Then some countable ordinal alpha (alpha below omega_1) has f alpha outside the
enumeration, so not even definability holds, let alone provable totality.
Reading choices: second order arithmetic has countably many formulas, so its definable
functions N to N form a set indexed by N; this is modelled by an arbitrary map code from N to
the functions N to N (the statement holds for every such map). Countable ordinals are those
below (aleph 1).ord. The hierarchy is given abstractly by its eventual domination property.
Asks left out: the second question (higher order arithmetic versus second order) and the
request for a survey.
How it is settled: proved; eventual domination makes f injective on omega_1, which is
uncountable, while the range of code is countable.
-/

namespace OMA.S_mo_302325

theorem main : ∀ (f : Ordinal.{0} → (ℕ → ℕ)),
    (∀ α β : Ordinal.{0}, α < β → β < (Cardinal.aleph 1).ord →
      ∀ᶠ n in Filter.atTop, f α n < f β n) →
    ∀ (code : ℕ → (ℕ → ℕ)),
    ∃ α : Ordinal.{0}, α < (Cardinal.aleph 1).ord ∧ ∀ k : ℕ, code k ≠ f α := by sorry

end OMA.S_mo_302325
