import OMAStatements.S_oeis_a188483
import Mathlib

open ArithmeticFunction

-- The original proof by @25wrt2wrbr-max uses the OEIS A188483 counterexample.
-- At n = 742², the abundance is 203².
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a188483.main) := by
  intro h
  apply h 550564 (by decide)
  refine ⟨101, ?_⟩
  unfold OMA.S_oeis_a188483.sigma
  rw [← sigma_one_apply, show (550564 : ℕ) = (2^2 * 7^2) * 53^2 by decide]
  simp (disch := decide) only [isMultiplicative_sigma.map_mul_of_coprime,
    sigma_one_apply_prime_pow]
  norm_num [Finset.sum_range_succ]
