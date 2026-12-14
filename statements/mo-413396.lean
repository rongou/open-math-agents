import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-!
# A prime generating algorithm

Source: https://mathoverflow.net/questions/413396
Credit: @inflation
Original formalization: https://github.com/inflation/open-math-agents/commit/bac3c79be522561666caed7952f656c1aa724f07

The main question asks whether the least-prime-factor iteration from any
finite set of primes eventually contains every prime. At time zero the
primes in the seed are already present. The source also asks how to
classify the primes reached from a particular seed and what changes when
all prime factors are inserted at once.
-/

-- uses note #2408954
namespace OMA.S_mo_413396

/-- Starting from `seed`, insert the least prime factor of the product plus one
at each step. If the product plus one is prime, that factor is the number itself. -/
def primeSetAt (seed : Finset ℕ) : ℕ → Finset ℕ
  | 0 => seed
  | n + 1 =>
      let current := primeSetAt seed n
      insert (Nat.minFac (current.prod id + 1)) current

theorem main :
    ∀ seed : Finset ℕ, (∀ q ∈ seed, Nat.Prime q) →
      ∀ p : ℕ, Nat.Prime p → ∃ n : ℕ, p ∈ primeSetAt seed n := by
  sorry

end OMA.S_mo_413396
