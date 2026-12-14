import Mathlib

/-!
# 3SAT generation with prescribed number of solutions
Source: https://mathoverflow.net/questions/287325
Clauses and conjunctions are unordered finite sets. The set of valid outputs
formulates search, with nonemptiness as its decision version. For every n > 3
the admissible count 2^n - 1 gives an empty output space, precluding even
unrestricted sampling, hence also polynomial-time uniform sampling.
We allow clauses of at most three literals, so the obstruction also applies
to the more restrictive convention of exactly three literals.
-/
namespace OMA.S_mo_287325

abbrev Clause (n : ℕ) := {s : Finset (Fin n × Bool) // s.card ≤ 3}
abbrev Formula (n : ℕ) := Finset (Clause n)
def models {n : ℕ} (f : Formula n) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun x => ∀ c ∈ f, ∃ l ∈ c.val, x l.1 = l.2

def outputs (n k : ℕ) : Finset (Formula n) := Finset.univ.filter fun f => (models f).card = k

theorem main : ∀ n : ℕ, 3 < n → outputs n (2^n - 1) = ∅ := by
  sorry

end OMA.S_mo_287325
