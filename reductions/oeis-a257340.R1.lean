import OMAStatements.S_oeis_a257340

-- Reduction oeis-a257340.R1 of A257340: Arrange numbers in a single clockwise spiral so that each number is relatively prime to its four (N,S,E,W) neighbors.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Split the existence of the greedy spiral from the permutation property.

* `H1` (provable): the greedy sequence exists. Every eligible set is nonempty, because a prime
  above all earlier terms is unused and coprime to all of them.
* `H2` (open, equivalent to the conjecture given `H1`): if `v` has not appeared before time `N`,
  then some later cell `n ≥ N` has all of its placed neighbours coprime to `v`. If `v` appears at
  time `n ≥ N`, it was eligible there, so the conjecture implies `H2`.

`main` runs the mex induction. Once every `u < v` has been used and `v` is still unused at the
cell given by `H2`, `v` is eligible there and no smaller value is, so the greedy choice is `v`.
-/

namespace OMA.R_oeis_a257340_R1

open OMA.S_oeis_a257340

/-- The greedy spiral sequence exists. -/
def H1 : Prop :=
  ∃ a : ℕ → ℕ, a 0 = 1 ∧ ∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n)

/-- A value still missing at time `N` later meets a cell whose placed neighbours are all coprime
to it. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, a 0 = 1 → (∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n)) →
    ∀ v : ℕ, 0 < v → ∀ N : ℕ, (∀ j < N, a j ≠ v) →
      ∃ n : ℕ, N ≤ n ∧ ∀ j < n, Adjacent (position j) (position n) → Nat.Coprime v (a j)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a257340.main := by
  rintro ⟨a, ha0, hg⟩ h2
  refine ⟨a, ha0, hg, ?_⟩
  have key : ∀ v : ℕ, ∃ N : ℕ, ∀ u : ℕ, 0 < u → u ≤ v → ∃ n < N, a n = u := by
    intro v
    induction v with
    | zero => exact ⟨0, fun u hu hu0 => by omega⟩
    | succ v ih =>
      obtain ⟨N, hN⟩ := ih
      have hold : ∀ M, N ≤ M → ∀ u, 0 < u → u < v + 1 → ∃ n < M, a n = u := by
        intro M hM u hu huv
        obtain ⟨n, hn, hnu⟩ := hN u hu (by omega)
        exact ⟨n, by omega, hnu⟩
      by_cases hused : ∃ j < N + 1, a j = v + 1
      · refine ⟨N + 1, fun u hu huv => ?_⟩
        rcases Nat.lt_or_ge u (v + 1) with h | h
        · exact hold (N + 1) (by omega) u hu h
        · obtain rfl : u = v + 1 := by omega
          exact hused
      · push_neg at hused
        obtain ⟨n, hNn, hcop⟩ := h2 a ha0 hg (v + 1) (by omega) (N + 1) hused
        by_cases hused2 : ∃ j < n, a j = v + 1
        · refine ⟨n, fun u hu huv => ?_⟩
          rcases Nat.lt_or_ge u (v + 1) with h | h
          · exact hold n (by omega) u hu h
          · obtain rfl : u = v + 1 := by omega
            exact hused2
        · push_neg at hused2
          have helig : Eligible a n (v + 1) := ⟨by omega, hused2, hcop⟩
          obtain ⟨hmem, hlow⟩ := hg n (by omega)
          have hle : a n ≤ v + 1 := hlow helig
          have hpos : 0 < a n := hmem.1
          have han : a n = v + 1 := by
            by_contra hne
            obtain ⟨m, hm, hmu⟩ := hN (a n) hpos (by omega)
            exact hmem.2.1 m (by omega) hmu
          refine ⟨n + 1, fun u hu huv => ?_⟩
          rcases Nat.lt_or_ge u (v + 1) with h | h
          · exact hold (n + 1) (by omega) u hu h
          · obtain rfl : u = v + 1 := by omega
            exact ⟨n, by omega, han⟩
  intro v hv
  obtain ⟨N, hN⟩ := key v
  obtain ⟨n, -, hn⟩ := hN v hv le_rfl
  exact ⟨n, hn⟩

end OMA.R_oeis_a257340_R1
