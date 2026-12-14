import Mathlib.NumberTheory.Padics.PadicNumbers

/-!
# Can the p-adic be countable?

Source: https://mathoverflow.net/questions/471105

The question asks whether the `p`-adic numbers `ℚ_[p]` can be countable (not
sequence-avoiding). We formalize the claim that there exists a prime `p` and a
surjection `ℕ → ℚ_[p]` and disprove it via a direct `p`-adic Cantor diagonal argument
on base-`p` digit expansions `∑ k, b_k p^k`.

Credit: @yhay81
-/

namespace OMA.S_mo_471105

/-- Does there exist a prime `p` such that `ℚ_[p]` is countable (i.e. admits a
surjection `ℕ → ℚ_[p]`, failing to be sequence-avoiding)? -/
theorem main :
    ∃ (p : ℕ) (_ : Fact p.Prime) (g : ℕ → ℚ_[p]), Function.Surjective g := by
  sorry

end OMA.S_mo_471105
