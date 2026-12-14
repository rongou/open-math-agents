import OMAStatements.S_opg_random_stable_roommates

/-!
# Random stable roommates: an integer core for `P_n = Θ(n^(-1/4))`

The target is a real two-sided bound with the real power `n^(-1/4)` on `P_n = s_n / t_n`, where
`s_n` counts solvable instances and `t_n` all instances. `H2` is the integer core: a natural
`C ≥ 1` with `0 < t_n`, `t_n^4 ≤ C^4 n s_n^4` and `n s_n^4 ≤ C^4 t_n^4` for even `n ≥ 2`
(natural numbers only). `H1` is the bridge: with `q = n^(1/4)`, `q^4 = n`, so fourth roots give
`t_n ≤ C q s_n` and `s_n q ≤ C t_n`, i.e. `(1/C) n^(-1/4) ≤ P_n ≤ C n^(-1/4)`.
-/

-- Credit: @dogaozden

namespace OMA.R_opg_random_stable_roommates_R1

open OMA.S_opg_random_stable_roommates

/-- Bridge: the integer fourth-power bounds give the real `Θ(n^(-1/4))` bounds. -/
def H1 : Prop :=
  (∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → Even n →
      0 < Nat.card (Instance n) ∧
      Nat.card (Instance n) ^ 4 ≤ C ^ 4 * n * Nat.card {I : Instance n // ∃ m, IsStableMatching I m} ^ 4 ∧
      n * Nat.card {I : Instance n // ∃ m, IsStableMatching I m} ^ 4 ≤ C ^ 4 * Nat.card (Instance n) ^ 4) →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 2 ≤ n → Even n →
      c * (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ solvableProb n ∧
        solvableProb n ≤ C * (n : ℝ) ^ (-(1 / 4 : ℝ))

/-- Integer core: `t_n^4 ≤ C^4 n s_n^4` and `n s_n^4 ≤ C^4 t_n^4` for even `n ≥ 2`, with `t_n > 0`. -/
def H2 : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → Even n →
    0 < Nat.card (Instance n) ∧
    Nat.card (Instance n) ^ 4 ≤ C ^ 4 * n * Nat.card {I : Instance n // ∃ m, IsStableMatching I m} ^ 4 ∧
    n * Nat.card {I : Instance n // ∃ m, IsStableMatching I m} ^ 4 ≤ C ^ 4 * Nat.card (Instance n) ^ 4

theorem main : H1 → H2 → type_of% @OMA.S_opg_random_stable_roommates.main := fun h1 h2 => h1 h2

end OMA.R_opg_random_stable_roommates_R1
