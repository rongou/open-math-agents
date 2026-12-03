import OMAStatements.S_oeis_a269519

-- Reduction oeis-a269519.R1 of A269519: Record (maximal) gaps between primes of the form 8k + 7.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a269519: infinitely many records, and the Cramér-type core

The target has two independent parts.

* `H1` (provable): there are infinitely many record gaps between consecutive primes `≡ 7 (mod 8)`. Dirichlet's
  theorem (in Mathlib) gives infinitely many such primes. The run `M + 2, ..., M + N + 2` with `M = (N + 8)!` is
  composite, so some pair of consecutive class members has gap `> N`. The first pair whose gap exceeds `N` is a
  record, and its endpoint is `> N`.
* `H2` (the open core): almost all record gaps are below `φ(8) log² q = 4 log² q`. This is a Cramér-type statement
  for the residue class (Kourbatov's conjecture); no unconditional bound of this strength is known.
-/

namespace OMA.R_oeis_a269519_R1

open OMA.S_oeis_a269519

/-- There are infinitely many record gaps between consecutive primes `≡ 7 (mod 8)`. -/
def H1 : Prop := {q : ℕ | RecordEnding q}.Infinite

/-- Almost all record gaps are below `4 log² q`. -/
def H2 : Prop := Filter.Tendsto (fun N : ℕ => (goodCount N : ℝ) / N) Filter.atTop (nhds 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a269519.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a269519_R1
