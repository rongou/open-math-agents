import OMAReductions.R_oeis_a087707_R1_H2_R1_H2_R1
import Mathlib

/-!
# A087707, step `oeis-a087707.R1.H2.R1.H2.R1.H1`: split by stopping time modulo `3^10`
Write `n = 3^s q + r` with `s = 10`. For `j < s` the iterate `g^j(n)` is divisible by `3`
exactly when `g^j(r)` is, where `g(k) = (5 k + 2) / 3`, as in
reductions/oeis-a087707.R1.H2.R1.H2.R1.lean. The parent already settled every lift in
which some `g^j` with `j < 9` is divisible by `3`. Among the remaining lifts,
32 have `g^9(r)` divisible by `3` (so `f^[10] n` is an integer above `n`);
the rest are the open core. Parent filters (`n % 729` in the step's eight residues,
`n % 9 = 8`, and the first nine `g`-iterates at `n % 19683` not divisible by `3`)
are kept.

* `H1`: the 32 lifts modulo `59049` with a uniform settlement at step 9;
* `H2`: the remaining lifts (the open core).
-/
-- Credit: @EtienneLefranc

namespace OMA.R_oeis_a087707_R1_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a087707

/-- Lifts with a uniform settlement at modulus 59049. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    n % 729 ∈ ({17, 29, 38, 107, 110, 179, 188, 200} : Finset ℕ) → n % 9 = 8 →
    (∀ j < 9, (fun k : ℕ => (5 * k + 2) / 3)^[j] (n % 19683) % 3 ≠ 0) →
    n % 59049 ∈ ({107, 1565, 5120, 6578, 6668, 8126, 11681, 13139,
      16055, 17513, 22058, 22616, 23516, 24074, 26423, 27881,
      28619, 30077, 32984, 32993, 34442, 34451, 37358, 38816,
      39554, 41012, 43919, 45377, 48221, 49679, 54782, 56240} : Finset ℕ) →
    ∃ m : ℕ, (f^[m] (n : ℚ)).den = 1 ∧ (n : ℚ) < f^[m] (n : ℚ)

/-- The remaining lifts. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    n % 729 ∈ ({17, 29, 38, 107, 110, 179, 188, 200} : Finset ℕ) → n % 9 = 8 →
    (∀ j < 9, (fun k : ℕ => (5 * k + 2) / 3)^[j] (n % 19683) % 3 ≠ 0) →
    n % 59049 ∉ ({107, 1565, 5120, 6578, 6668, 8126, 11681, 13139,
      16055, 17513, 22058, 22616, 23516, 24074, 26423, 27881,
      28619, 30077, 32984, 32993, 34442, 34451, 37358, 38816,
      39554, 41012, 43919, 45377, 48221, 49679, 54782, 56240} : Finset ℕ) →
    ∃ m : ℕ, (f^[m] (n : ℚ)).den = 1 ∧ (n : ℚ) < f^[m] (n : ℚ)

theorem main : H1 → H2 → OMA.R_oeis_a087707_R1_H2_R1_H2_R1.H1 := by
  intro h1' h2'
  intro n hn h729 h9 hper
  by_cases c : n % 59049 ∈ ({107, 1565, 5120, 6578, 6668, 8126, 11681, 13139,
      16055, 17513, 22058, 22616, 23516, 24074, 26423, 27881,
      28619, 30077, 32984, 32993, 34442, 34451, 37358, 38816,
      39554, 41012, 43919, 45377, 48221, 49679, 54782, 56240} : Finset ℕ)
  · exact h1' n hn h729 h9 hper c
  · exact h2' n hn h729 h9 hper c

end OMA.R_oeis_a087707_R1_H2_R1_H2_R1_H1_R1
