import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Modules over the p-adic integers ℤ_p are not semisimple

Source: https://mathoverflow.net/questions/295303 (comment on the question).

In a comment on the question about motives modulo `ℓ`-adic homological equivalence, a commenter
points out that modules over `ℤ_ℓ` do not form a semisimple abelian category (so one must work
with rational `ℚ_ℓ` coefficients). Here we formalize this claim for every prime `p` (`Fact p.Prime`):
the principal ideal `Ideal.span {(p : ℤ_[p])}` has no complementary `ℤ_[p]`-submodule in `ℤ_[p]`,
and hence `ℤ_[p]` is not a semisimple module over itself (`¬ IsSemisimpleModule ℤ_[p] ℤ_[p]`).

Credit: @yhay81

Not stated here: motives up to `ℓ`-adic homological equivalence, Grothendieck's standard
conjecture D, Jannsen's theorem on numerical equivalence, and the open questions in the thread.
-/

namespace OMA.S_mo_295303

/-- For any prime `p`, the ideal `(p)` of the `p`-adic integers `ℤ_[p]` has no complementary
submodule, and `ℤ_[p]` is not a semisimple `ℤ_[p]`-module. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime],
      (¬ ∃ K : Ideal ℤ_[p], IsCompl (Ideal.span {(p : ℤ_[p])}) K) ∧
      ¬ IsSemisimpleModule ℤ_[p] ℤ_[p] := by
  sorry

end OMA.S_mo_295303
