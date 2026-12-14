import OMAStatements.S_arxiv_2203_16658

-- Reduction arxiv-2203.16658.R2 of On Sequences in Cyclic Groups with Distinct Partial Sums
-- Credit: @bigdegenenergy

/-!
Split by the size of the set.

* `H1` (provable now, classical small case): every finite subset of size at most 4 of an
  abelian group that avoids `0` is sequenceable. This is a finite case analysis over the
  orderings of at most four elements, including the 2-torsion cases (`x + y = 0`, `2x = 0`).
  A brute-force check over many small groups (Z_n for n ≤ 12, Z_2^2, Z_2^3, Z_2 × Z_4, Z_3^2,
  Z_4^2, ...) found no counterexample.
* `H2` (the open part): the same statement for sets of size at least 5.

Combination: for a set `S` with `0 ∉ S`, either `S.card ≤ 4` (use `H1`) or `5 ≤ S.card` (use `H2`).
-/

namespace OMA.R_arxiv_2203_16658_R2

open OMA.S_arxiv_2203_16658

/-- Small case: sets with at most 4 elements. -/
def H1 : Prop := ∀ (G : Type) [AddCommGroup G] (S : Finset G), (0 : G) ∉ S →
  S.card ≤ 4 → Sequenceable S

/-- Open remainder: sets with at least 5 elements. -/
def H2 : Prop := ∀ (G : Type) [AddCommGroup G] (S : Finset G), (0 : G) ∉ S →
  5 ≤ S.card → Sequenceable S

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2203_16658.main := by
  intro h1 h2 G _ S h0
  rcases Nat.lt_or_ge S.card 5 with h | h
  · exact h1 G S h0 (by omega)
  · exact h2 G S h0 h

end OMA.R_arxiv_2203_16658_R2
