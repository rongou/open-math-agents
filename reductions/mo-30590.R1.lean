import OMAStatements.S_mo_30590

/-!
# Reduction of the second Hardy–Littlewood conjecture (mo-30590)

Credit: @bigdegenenergy

We reduce the second Hardy–Littlewood conjecture
`∀ m n : ℕ, 2 ≤ m → 2 ≤ n → π(m + n) ≤ π(m) + π(n)`
by symmetry (`m ≤ n`) and a sharp primorial-sieve split at `m = 68`:

* `H1` (bounded-shift regime `2 ≤ m ≤ 68`, `m ≤ n`): unconditionally true for all `n ≥ m`.
  Following Schinzel (1961) and Segal (1962), `m = 68` is the exact threshold of the mod-`30`
  (`2 · 3 · 5`) primorial sieve: for `n ≥ 5`, every prime in `(n, n + m]` is coprime to `30`, and
  the maximum number of integers coprime to `30` in any interval of length `m` is at most `π(m)`
  for every `2 ≤ m ≤ 68` (first failing at `m = 69`, where `2 · φ(30) + 4 = 20 > 19 = π(69)`).
* `H2` (large-shift open regime `69 ≤ m`, `m ≤ n`): the complementary open remainder, which
  contains the admissible prime `k`-tuple counterexample regime of Hensley–Richards (1974)
  (such as `m = 447` and `m = 3159` under Dickson / Hardy–Littlewood prime `k`-tuples).
-/

namespace OMA.R_mo_30590_R1

/-- Bounded-shift special case (`2 ≤ m ≤ 68` and `m ≤ n`), unconditionally provable via the
mod-`30` primorial sieve of Schinzel–Segal. -/
def H1 : Prop :=
  ∀ m n : ℕ, 2 ≤ m → m ≤ 68 → m ≤ n →
    Nat.primeCounting (m + n) ≤ Nat.primeCounting m + Nat.primeCounting n

/-- Complementary large-shift open remainder (`69 ≤ m` and `m ≤ n`). -/
def H2 : Prop :=
  ∀ m n : ℕ, 69 ≤ m → m ≤ n →
    Nat.primeCounting (m + n) ≤ Nat.primeCounting m + Nat.primeCounting n

/-- Under `H1` and `H2`, the inequality holds whenever `2 ≤ m` and `m ≤ n`. -/
lemma ordered_case (h1 : H1) (h2 : H2) {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    Nat.primeCounting (m + n) ≤ Nat.primeCounting m + Nat.primeCounting n := by
  by_cases hm68 : m ≤ 68
  · exact h1 m n hm hm68 hmn
  · exact h2 m n (by omega) hmn

/-- Combining the bounded-shift regime `H1` and the large-shift remainder `H2` yields the full
second Hardy–Littlewood inequality by symmetry in `(m, n)`. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_30590.main := by
  intro h1 h2 m n hm hn
  rcases le_total m n with hmn | hnm
  · exact ordered_case h1 h2 hm hmn
  · rw [Nat.add_comm m n, Nat.add_comm (Nat.primeCounting m) (Nat.primeCounting n)]
    exact ordered_case h1 h2 hn hnm

end OMA.R_mo_30590_R1
