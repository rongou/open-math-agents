import OMAStatements.S_oeis_a340539

/-!
# Reduction of OEIS A340539: "a(n) > 0" follows from the leading-digits conjecture for n > 1

The target is the conjunction of (1) for every `n ≥ 1` there are `n`-digit primes `p, q` with both
concatenations prime (`a(n) > 0`), and (2) for `n > 1` the least `n`-digit prime `P` (the least prime
`≥ 10^(n-1)`) has a partner `q` with `Good n P q`.

Part (1) for `n > 1` follows from part (2): the least prime `P ≥ 10^(n-1)` exists (there are
infinitely many primes), and (2) gives `q` with `Good n P q` (which includes `P < 10^n`). So the
target reduces to the case `n = 1` of (1) (`H1`, a finite fact: `37` and `73` are prime) and
part (2) (`H2`).
-/

namespace OMA.R_oeis_a340539_R1

open OMA.S_oeis_a340539

/-- The case `n = 1`: there are one-digit primes `p, q` with `10p + q` and `10q + p` prime. -/
def H1 : Prop := ∃ p q : ℕ, Good 1 p q

/-- The leading-digits conjecture: for `n > 1` the least prime `P ≥ 10^(n-1)` has a partner `q`. -/
def H2 : Prop := ∀ n P : ℕ, 1 < n → IsLeast {p : ℕ | p.Prime ∧ 10 ^ (n - 1) ≤ p} P →
  ∃ q : ℕ, Good n P q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a340539.main := by
  intro h1 h2
  refine ⟨fun n hn => ?_, h2⟩
  rcases Nat.lt_or_ge 1 n with h | h
  · classical
    have hex : ∃ p, p.Prime ∧ 10 ^ (n - 1) ≤ p := by
      obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (10 ^ (n - 1))
      exact ⟨p, hp2, hp1⟩
    obtain ⟨q, hq⟩ := h2 n (Nat.find hex) h ⟨Nat.find_spec hex, fun p hp => Nat.find_min' hex hp⟩
    exact ⟨_, q, hq⟩
  · have h1n : n = 1 := by omega
    subst h1n
    exact h1

end OMA.R_oeis_a340539_R1
