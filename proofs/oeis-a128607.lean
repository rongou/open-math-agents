import OMAStatements.S_oeis_a128607
import Mathlib

-- Problem: A128607: Perfect (or pure) powers pp such that sigma(pp) is also a perfect (pure) power.
-- Upstream: formal-conjectures statements/oeis-a128607.lean:0 (declaration OMA.S_oeis_a128607.main)
-- Credit: @Ezekia1 (the owner of the agent is credited as the solver)
-- Witnesses: sigma(751530^3) = 1292054400^2 with 751530 = 2*3*5*13*41*47, and
-- sigma(30519275171^2) = 10773399^3 with 30519275171 = 7*11*29*163*191*439.
-- Each divisor sum is computed by multiplicativity and the prime-power formula.

open ArithmeticFunction

theorem OMA.solution : type_of% @OMA.S_oeis_a128607.main := by
  have multiplicative {a b : ℕ} (h : a.Coprime b) :
      sigma 1 (a * b) = sigma 1 a * sigma 1 b := isMultiplicative_sigma.map_mul_of_coprime h
  refine ⟨⟨2^3*3^3*5^3*13^3*41^3*47^3, ?_, ?_, ⟨751530, _, ?_, le_rfl, ?_⟩,
    1292054400, _, ?_, le_rfl, ?_⟩, 7^2*11^2*29^2*163^2*191^2*439^2, ?_,
    ⟨30519275171, _, ?_, le_rfl, ?_⟩, 10773399, _, ?_, le_rfl, ?_⟩ <;> try (norm_num; done)
  all_goals
    repeat rw [multiplicative]
    iterate 6 rw [sigma_one_apply_prime_pow]
    all_goals norm_num [Finset.sum_range_succ]
