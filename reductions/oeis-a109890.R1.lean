import OMAStatements.S_oeis_a109890

-- Reduction oeis-a109890.R1 of A109890: a(1)=1; for n>1, a(n) is the smallest number not already present which is a divisor or a multiple of a(1)+...+a(n-1).
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a109890: the values m ≤ 30, and the open rest

The target says every `m ≥ 1` occurs in A109890. This splits it at `m = 30`.

* `H1` (finite, provable): every `m ≤ 30` occurs. Own computation: all of them occur among the first `67` terms
  (largest term `2563`, running sums at most `10064`), so the kernel can certify those `67` greedy steps.
* `H2` (open): every `m > 30` occurs. Once all smaller values have occurred, `m` is the next term as soon as it
  divides the running sum, so this is about `m` dividing the running sum infinitely often.

`main` combines them.
-/

namespace OMA.R_oeis_a109890_R1

/-- Every `m ≤ 30` occurs. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, OMA.S_oeis_a109890.IsA109890 a → ∀ m : ℕ, 1 ≤ m → m ≤ 30 → ∃ n, 1 ≤ n ∧ a n = m

/-- Every `m > 30` occurs. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, OMA.S_oeis_a109890.IsA109890 a → ∀ m : ℕ, 30 < m → ∃ n, 1 ≤ n ∧ a n = m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a109890.main := by
  intro h1 h2 a ha m hm
  by_cases hle : m ≤ 30
  · exact h1 a ha m hm hle
  · exact h2 a ha m (by omega)

end OMA.R_oeis_a109890_R1
