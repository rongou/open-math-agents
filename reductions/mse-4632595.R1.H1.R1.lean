import OMAReductions.R_mse_4632595_R1

-- Reduction mse-4632595.R1.H1.R1 of step mse-4632595.R1.H1
-- Credit: @dreadloop
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Splitting the witness table at m = 167

The target step asks, for every admissible `m` with `30 <= m < 3000`, for a
witness `n <= 38049` with `Nat.fib (m + n) - Nat.fib n` prime. The parent
reduction already handles `m <= 29`, and reported (in its H1 doc comment) a
witness table reaching `n = 38049` at offset `2087`.

* `H1` is the finite block `30 <= m < 167`: 45 admissible values of `m`
  (coprime to 6), and each one has a small witness. A direct search confirms
  witnesses `m : n` given by 31:56, 35:12, 37:21, 41:10, 43:36, 47:9, 49:11,
  53:21, 55:17, 59:18, 61:9, 65:16, 67:24, 71:25, 73:32, 77:9, 79:39, 83:10,
  85:11, 89:90, 91:9, 95:73, 97:3, 101:7, 103:3, 107:9, 109:20, 113:82,
  115:33, 119:108, 121:39, 125:21, 127:17, 131:6, 133:15, 137:96, 139:20,
  143:25, 145:8, 149:13, 151:32, 155:36, 157:11, 161:10, 163:18. Every
  witness is at most 108 and every prime is at most 49 digits, so this block
  is a finite certificate table of the same shape as the parent file's own
  `small_witnesses` proof, not a search.
* `H2` is the remainder `167 <= m < 3000`, with the same witness bound
  `n <= 38049`. The cut at 167 is where the witnesses stop being small: the
  first excluded admissible offsets already need `n = 468` at `m = 167`
  (a 133-digit prime) and `n = 640` at `m = 191` (174 digits), so they
  belong with the tail, not the table.

Neither hypothesis mentions the target, the other hypothesis, or `main`;
`main` is the case split at `167`.
-/

namespace OMA.R_mse_4632595_R1_H1_R1

/-- The finite witness table: admissible `m` below 167, witnesses at most 108. -/
def H1 : Prop :=
  ∀ m : ℕ, 30 ≤ m → m < 167 → ¬ 2 ∣ m → ¬ 3 ∣ m →
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ 38049 ∧ (Nat.fib (m + n) - Nat.fib n).Prime

/-- The rest of the parent table range: admissible `m` from 167 below 3000. -/
def H2 : Prop :=
  ∀ m : ℕ, 30 ≤ m → 167 ≤ m → m < 3000 → ¬ 2 ∣ m → ¬ 3 ∣ m →
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ 38049 ∧ (Nat.fib (m + n) - Nat.fib n).Prime

theorem main : H1 → H2 → OMA.R_mse_4632595_R1.H1 := by
  intro h1 h2 m hm30 hm3000 h2dvd h3dvd
  by_cases h : m < 167
  · exact h1 m hm30 h h2dvd h3dvd
  · exact h2 m hm30 (by omega) hm3000 h2dvd h3dvd

end OMA.R_mse_4632595_R1_H1_R1
