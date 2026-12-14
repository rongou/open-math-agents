import Mathlib

namespace OMA.S_mo_280449

/-- Every countable limit ordinal admits a fundamental sequence, and the fast-growing
hierarchy extends to all countable ordinals (hence all recursive ordinals and beyond):
there exist a fundamental sequence assignment `s` for all countable limit ordinals
(below `ω₁ = (Cardinal.aleph 1).ord`) and a hierarchy `f : Ordinal → ℕ → ℕ` satisfying
the standard fast-growing hierarchy recurrences `f 0 n = n + 1`,
`f (succ α) n = (f α)^[n] n`, and `f λ n = f (s λ n) n` for countable limit `λ`. -/
theorem main :
    ∃ (s : Ordinal → ℕ → Ordinal) (f : Ordinal → ℕ → ℕ),
      (∀ lam : Ordinal, lam < (Cardinal.aleph 1).ord → Order.IsSuccLimit lam →
        StrictMono (s lam) ∧ (∀ n, s lam n < lam) ∧ (∀ β < lam, ∃ n, β < s lam n)) ∧
      (∀ n, f 0 n = n + 1) ∧
      (∀ α : Ordinal, α < (Cardinal.aleph 1).ord →
        ∀ n, f (Order.succ α) n = (f α)^[n] n) ∧
      (∀ lam : Ordinal, lam < (Cardinal.aleph 1).ord → Order.IsSuccLimit lam →
        ∀ n, f lam n = f (s lam n) n) := by
  sorry

end OMA.S_mo_280449
