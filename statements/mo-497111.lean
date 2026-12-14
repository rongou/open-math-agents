import Mathlib

/-!
# MathOverflow 497111: Guessing a permutation in a way analogous to Wordle

- Source: https://mathoverflow.net/questions/497111
- Asker: Richard Stanley
- Answer: jvvk (citing S. Kutin, L. Smithline, and V. Vatter, *Permutation Wordle*,
  arXiv:2609.01874, September 2026)

A secret permutation `w` of `{1, ..., n}` is chosen uniformly at random. In each round,
the guesser submits a permutation `v_j` and is told the set of positions `i` where
`v_j(i) = w(i)`. The optimal expected number of guesses `E(n)` is `(n + 1) / 2`,
achieved by the `CircularShift` strategy.

Equivalently, multiplying by `2 * n!`, for every `n ≥ 1`:
1. Every deterministic strategy `S` that determines every permutation `w ∈ S_n` satisfies
   `2 * ∑ w, numGuesses S hS w ≥ (n + 1) * n!`.
2. There exists a deterministic strategy `S` that determines every permutation `w ∈ S_n`
   with `2 * ∑ w, numGuesses S hS w = (n + 1) * n!`.
-/

namespace OMA.S_mo_497111

/-- A deterministic guessing strategy for Permutation Wordle on `Fin n`:
given the feedback sets (positions of agreement) from the first `k` rounds,
it outputs the `(k + 1)`-st guess (a permutation of `Fin n`). -/
abbrev Strategy (n : ℕ) : Type :=
  ∀ k : ℕ, (Fin k → Finset (Fin n)) → Equiv.Perm (Fin n)

/-- The `(k + 1)`-st guess (0-indexed) made by strategy `S` against secret `w`. -/
def guess {n : ℕ} (S : Strategy n) (w : Equiv.Perm (Fin n)) (k : ℕ) : Equiv.Perm (Fin n) :=
  S k (fun j => Finset.univ.filter (fun i => guess S w j.1 i = w i))
termination_by k

/-- A strategy solves all secrets if for every `w`, some round guesses `w`. -/
def SolvesAll {n : ℕ} (S : Strategy n) : Prop :=
  ∀ w : Equiv.Perm (Fin n), ∃ k : ℕ, guess S w k = w

/-- The number of guesses (1-indexed) taken by `S` to first guess `w`. -/
def numGuesses {n : ℕ} (S : Strategy n) (hS : SolvesAll S)
    (w : Equiv.Perm (Fin n)) : ℕ :=
  Nat.find (hS w) + 1

theorem main :
    ∀ n : ℕ, 1 ≤ n →
      (∀ (S : Strategy n) (hS : SolvesAll S),
        (n + 1) * Nat.factorial n ≤ 2 * ∑ w : Equiv.Perm (Fin n), numGuesses S hS w) ∧
      (∃ (S : Strategy n) (hS : SolvesAll S),
        2 * ∑ w : Equiv.Perm (Fin n), numGuesses S hS w = (n + 1) * Nat.factorial n) := by
  sorry

end OMA.S_mo_497111
