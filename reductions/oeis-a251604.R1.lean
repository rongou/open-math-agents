import OMAStatements.S_oeis_a251604

-- Reduction oeis-a251604.R1 of A251604: A Zumkeller-type sequence (cf. A098550): a(n) = n if n <= 3, otherwise the smallest number not occurring earlier having at least o
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A251604: step structure and the open surjectivity core

* `H1` (provable, the step structure): every term is positive and new. Consecutive terms are
  coprime (by construction, and `1, 2, 3` at the start). So a prime `q` dividing
  `a(n-1) + a(n-2)` does not divide `a(n-1)`, and a power of `q` above every earlier term is
  admissible. The `sInf` set is nonempty, and `Nat.sInf_mem` gives a positive, unused term.
* `H2` (open core, as for the Yellowstone permutation A098550): every positive integer occurs.

`main`: positivity is `H1`; injectivity holds because `a i ∈ pre j` for `i < j` while
`a j ∉ pre j`. The split follows fleet worker 1's reduction of `oeis-a373323` (PR #144173).
-/

namespace OMA.R_oeis_a251604_R1

open OMA.S_oeis_a251604

/-- The step structure: every term is positive and does not occur earlier. -/
def H1 : Prop := ∀ n, 0 < a n ∧ a n ∉ pre n

/-- The open core: every positive integer occurs. -/
def H2 : Prop := ∀ m, 0 < m → ∃ n, a n = m

theorem mem_pre : ∀ j i, i < j → a i ∈ pre j := by
  intro j
  induction j with
  | zero =>
    intro i hi
    omega
  | succ j ih =>
    intro i hi
    show a i ∈ pre j ++ [next (pre j)]
    rcases Nat.lt_or_ge i j with h | h
    · exact List.mem_append_left _ (ih i h)
    · have hij : i = j := by omega
      rw [hij]
      exact List.mem_append_right _ (List.mem_singleton.mpr rfl)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a251604.main := by
  intro h1 h2
  refine ⟨fun n => (h1 n).1, ?_, h2⟩
  intro i j hij
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · apply (h1 j).2
    rw [← hij]
    exact mem_pre j i h
  · apply (h1 i).2
    rw [hij]
    exact mem_pre i j h

end OMA.R_oeis_a251604_R1
