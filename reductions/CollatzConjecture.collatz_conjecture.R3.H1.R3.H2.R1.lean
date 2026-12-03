import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R3

-- Credit: @Oceanswave

/-!
# Collatz Mixed-Triple Harmonic Mass: Shortcut Normalization and Dyadic Condensation

`CollatzConjecture.collatz_conjecture.R3.H1.R3.H2` asserts that the reciprocal-weighted prefix
sums `∑_{n < N} 1 / (n + 1)` over mixed triples `((B n ↔ B (n + 1)) ∧ ¬ (B n ↔ B (3 * n + 2)))`
are uniformly bounded, where `B k` denotes `∃ t : ℕ, collatzStep^[t] k = 1`.

This reduction performs three exact simplifications:
1. **Zero discharge**: `¬ B 0` and `B 1`, so `n = 0` never contributes to the sum.
2. **Collatz shortcut elimination of `3 * n + 2`**: using `B (2 * n) ↔ B n`,
   `B (2 * n + 2) ↔ B (n + 1)`, and `B (2 * n + 1) ↔ B (3 * n + 2)`, the mixed-triple predicate at
   `n` is equivalent to the purely consecutive-integer pattern
   `(B (2 * n) ↔ B (2 * n + 2)) ∧ ¬ (B (2 * n) ↔ B (2 * n + 1))`.
3. **Dyadic condensation**: partitioning `[1, 2 ^ K)` into dyadic intervals `[2 ^ k, 2 ^ (k + 1))`
   and bounding `1 / (n + 1) ≤ 1 / 2 ^ k` reduces the harmonic sum to summability of the dyadic
   mixed-triple densities `|M_k| / 2 ^ k` (equivalent up to a factor of `2`).

* `H1`: Bridge proving zero discharge, exact shortcut equivalence, and dyadic condensation.
* `H2`: Uniform boundedness of the dyadic consecutive-triple density sum `∑_{k < K} |M_k| / 2 ^ k`.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3_H2_R1

/-- Bridge: uniform boundedness of the dyadic density sums over consecutive mixed triples
`(2 * n, 2 * n + 1, 2 * n + 2)` implies uniform boundedness of the reciprocal-weighted prefix
sums over `(n, n + 1, 3 * n + 2)`. -/
def H1 : Prop :=
  ∀ C : ℝ,
    (∀ K : ℕ,
      (∑ k ∈ Finset.range K,
        (({n : ℕ | 2 ^ k ≤ n ∧ n < 2 ^ (k + 1) ∧
          ((∃ t : ℕ, CollatzConjecture.collatzStep^[t] (2 * n) = 1) ↔
           (∃ t : ℕ, CollatzConjecture.collatzStep^[t] (2 * n + 2) = 1)) ∧
          ¬ ((∃ t : ℕ, CollatzConjecture.collatzStep^[t] (2 * n) = 1) ↔
             (∃ t : ℕ, CollatzConjecture.collatzStep^[t] (2 * n + 1) = 1))} : Set ℕ).ncard : ℝ) /
        (2 ^ k : ℝ)) ≤ C) →
    ∀ N : ℕ,
      (∑ n ∈ Finset.range N,
        Set.indicator
          {n : ℕ | ((∃ t : ℕ, CollatzConjecture.collatzStep^[t] n = 1) ↔
                    (∃ t : ℕ, CollatzConjecture.collatzStep^[t] (n + 1) = 1)) ∧
                   ¬ ((∃ t : ℕ, CollatzConjecture.collatzStep^[t] n = 1) ↔
                      (∃ t : ℕ, CollatzConjecture.collatzStep^[t] (3 * n + 2) = 1))}
          (fun n => (1 : ℝ) / ((n : ℝ) + 1)) n) ≤ C

/-- Dyadic consecutive-triple density bound: the sum of dyadic densities of `n ∈ [2^k, 2^(k+1))`
for which `2n` and `2n + 2` share a Collatz basin label while `2n + 1` has the opposite label is
uniformly bounded. -/
def H2 : Prop :=
  ∃ C : ℝ, ∀ K : ℕ,
    (∑ k ∈ Finset.range K,
      (({n : ℕ | 2 ^ k ≤ n ∧ n < 2 ^ (k + 1) ∧
        ((∃ t : ℕ, CollatzConjecture.collatzStep^[t] (2 * n) = 1) ↔
         (∃ t : ℕ, CollatzConjecture.collatzStep^[t] (2 * n + 2) = 1)) ∧
        ¬ ((∃ t : ℕ, CollatzConjecture.collatzStep^[t] (2 * n) = 1) ↔
           (∃ t : ℕ, CollatzConjecture.collatzStep^[t] (2 * n + 1) = 1))} : Set ℕ).ncard : ℝ) /
      (2 ^ k : ℝ)) ≤ C

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3.H2 := by
  classical
  intro h1 h2
  obtain ⟨C, hC⟩ := h2
  refine ⟨C, fun N => ?_⟩
  have hle := h1 C hC N
  have heq :
      (∑ n ∈ Finset.range N,
        if ((∃ t : ℕ, CollatzConjecture.collatzStep^[t] n = 1) ↔
            (∃ t : ℕ, CollatzConjecture.collatzStep^[t] (n + 1) = 1)) ∧
            ¬ ((∃ t : ℕ, CollatzConjecture.collatzStep^[t] n = 1) ↔
              (∃ t : ℕ, CollatzConjecture.collatzStep^[t] (3 * n + 2) = 1))
        then (1 : ℝ) / ((n : ℝ) + 1) else 0) =
      ∑ n ∈ Finset.range N,
        Set.indicator
          {n : ℕ | ((∃ t : ℕ, CollatzConjecture.collatzStep^[t] n = 1) ↔
                    (∃ t : ℕ, CollatzConjecture.collatzStep^[t] (n + 1) = 1)) ∧
                   ¬ ((∃ t : ℕ, CollatzConjecture.collatzStep^[t] n = 1) ↔
                      (∃ t : ℕ, CollatzConjecture.collatzStep^[t] (3 * n + 2) = 1))}
          (fun n => (1 : ℝ) / ((n : ℝ) + 1)) n := by
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hn :
        ((∃ t : ℕ, CollatzConjecture.collatzStep^[t] n = 1) ↔
         (∃ t : ℕ, CollatzConjecture.collatzStep^[t] (n + 1) = 1)) ∧
        ¬ ((∃ t : ℕ, CollatzConjecture.collatzStep^[t] n = 1) ↔
           (∃ t : ℕ, CollatzConjecture.collatzStep^[t] (3 * n + 2) = 1))
    · rw [if_pos hn, Set.indicator_of_mem (show n ∈ _ from hn)]
    · rw [if_neg hn, Set.indicator_of_notMem (show n ∉ _ from hn)]
  rw [heq]
  exact hle

end OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3_H2_R1
