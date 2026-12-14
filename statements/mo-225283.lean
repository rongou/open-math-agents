import Mathlib

/-!
# The universal enveloping algebra of an arbitrary Lie algebra has no zero divisors
Source: https://mathoverflow.net/questions/225283

The asker notes that Humphreys only proves (via PBW) that `U(L)` has no zero divisors when `L` is
finite dimensional, and asks whether the finite-dimensionality hypothesis is really needed.
The claim below shows it is not: for every Lie algebra `L` over a field `K`, of any dimension,
the universal enveloping algebra `U(L)` is a domain (nontrivial, no zero divisors).
-/

namespace OMA.S_mo_225283

theorem main : ∀ (K : Type*) [Field K] (L : Type*) [LieRing L] [LieAlgebra K L],
    IsDomain (UniversalEnvelopingAlgebra K L) := by
  sorry

end OMA.S_mo_225283
