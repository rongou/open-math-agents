import OMAStatements.S_oeis_a073783

-- A073783. First differences of composite numbers (R. J. Mathar).
-- Statement and first Lean proof by @EmircanEsen, later shortened by @Pascallisch.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/87e5d9e3db7a4cbaed9f3722b385dc49da1968af/proofs/oeis-a073783.lean
-- Modified by @science-prince (Apache-2.0). Count composites directly.

open Nat Set OMA.S_oeis_a073783

theorem OMA.solution : type_of% @OMA.S_oeis_a073783.main := by
  intro n hn
  let C := fun m : ℕ => 1 < m ∧ ¬ m.Prime
  have inf : (ofPred C).Infinite := by
    refine infinite_of_injective_forall_mem (f := fun k : ℕ => 2 * (k + 2)) ?_ ?_
    · intro x y h
      simp only at h
      omega
    · exact fun k => ⟨by omega, not_prime_mul (by omega) (by omega)⟩
  -- Among 2, ..., k+1 every number is either prime or composite.
  have partition (k : ℕ) : count Nat.Prime (k + 2) + count C (k + 2) = k := by
    induction k with
    | zero => simp [C, count_succ, Nat.not_prime_zero, Nat.not_prime_one]
    | succ k ih =>
      change count Nat.Prime (k + 2 + 1) + count C (k + 2 + 1) = k + 1
      rw [count_succ Nat.Prime, count_succ C]
      have hc : C (k + 2) ↔ ¬ (k + 2).Prime := and_iff_right (by omega)
      by_cases hp : (k + 2).Prime <;> simp only [hc, hp, not_true_eq_false,
        not_false_eq_true, if_true, if_false] <;> omega
  -- The indices giving prime (n+1) form exactly one half-open interval.
  unfold a A065310
  rw [← ncard_Ico_nat]
  congr 1
  ext j
  change (nth C (n - 1) ≤ j ∧ j < nth C (n + 1 - 1)) ↔
    1 ≤ j ∧ nth Nat.Prime (j - primeCounting j - 1) = nth Nat.Prime (n + 1 - 1)
  rw [Nat.add_sub_cancel, (nth_injective infinite_setOfPred_prime).eq_iff]
  have h : primeCounting j + count C (j + 1) = j - 1 := by
    cases j with
    | zero => simp [C, count_one]
    | succ k => exact partition k
  have lower := lt_nth_iff_count_lt inf (a := n - 1) (b := j + 1)
  have upper := count_le_iff_le_nth inf (a := j + 1) (b := n)
  omega
