import OMAStatements.S_oeis_a233417

-- Reduction oeis-a233417.R1 of A233417: a(n) = |{0 < k <= n/2: q(k)*q(n-k) + 1 is prime}|, where q(.) is the strict partition function (A000009).
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a233417: `n ≤ 100`, and the open rest

The target is Sun's pair of conjectures: for `n > 1` some `0 < k ≤ n / 2` makes `q k * q (n - k) + 1` prime, and for
`n > 5` some `0 < k < n` makes `q k * q (n - k) - 1` prime, where `q` counts the partitions into distinct parts.
This splits both parts at `n = 100`, keeping them together on each side.

* `H1` (finite, provable): both parts for `n ≤ 100`. `q s` equals the number of subsets of `[1, 100]` with sum `s`
  (a partition into distinct parts is its set of parts), which a subset-sum table computes in the kernel. For each
  `n`, the `k` giving the least prime value (at most `6083897`) is certified by trial division.
* `H2` (open): both parts for `n > 100`. The values `q k * q (n - k) ± 1` grow like `exp(π √(n / 3))`, and no method
  shows that such a sparse family contains a prime for every `n`.

`main` combines them.
-/

namespace OMA.R_oeis_a233417_R1

open OMA.S_oeis_a233417

/-- Both parts for `n ≤ 100`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 100 →
    0 < a n ∧ (5 < n → ∃ k : ℕ, 0 < k ∧ k < n ∧ (q k * q (n - k) - 1).Prime)

/-- Both parts for `n > 100`. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n → 0 < a n ∧ ∃ k : ℕ, 0 < k ∧ k < n ∧ (q k * q (n - k) - 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a233417.main := by
  intro h1 h2
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · by_cases h : n ≤ 100
    · exact (h1 n hn h).1
    · exact (h2 n (by omega)).1
  · by_cases h : n ≤ 100
    · exact (h1 n (by omega) h).2 hn
    · exact (h2 n (by omega)).2

end OMA.R_oeis_a233417_R1
