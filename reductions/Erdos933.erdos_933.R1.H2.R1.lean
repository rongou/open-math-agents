import OMAReductions.R_Erdos933_erdos_933_R1

-- Reduction Erdos933.erdos_933.R1.H2.R1 of step Erdos933.erdos_933.R1.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` `Nat.log 3`/`Nat.log 2` Amplification Reduction of Erdős Problem 933 (`R1.H2.R1`)

Reduces `OMA.R_Erdos933_erdos_933_R1.H2` completely out of `C : ℝ`, `Set.Infinite`, `Real.log`,
and `ℝ`: setting `M = Nat.floor C` (so `M ≤ C < M + 1` and `C + 1 < M + 2`), the two-sided
discrete logarithm sandwich `Nat.log 3 n ≤ Real.log n ≤ Nat.log 2 n + 1` (for `n ≥ 2`, from
`2 < Real.exp 1 < 3`) reduces the real amplification step losslessly to the pure-`ℕ` cofinal
amplification from `M * n * Nat.log 3 n < 2 ^ k n * 3 ^ l n` to
`(M + 2) * n * (Nat.log 2 n + 1) < 2 ^ k n * 3 ^ l n`.
-/

namespace OMA.R_Erdos933_erdos_933_R1_H2_R1

def H1 : Prop :=
  (∀ M : ℕ,
    (∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ M * n * Nat.log 3 n < 2 ^ Erdos933.k n * 3 ^ Erdos933.l n) →
    (∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      (M + 2) * n * (Nat.log 2 n + 1) < 2 ^ Erdos933.k n * 3 ^ Erdos933.l n)) →
  (
    ∀ C : ℝ, 0 < C →
      Set.Infinite {n : ℕ | C * (n : ℝ) * Real.log (n : ℝ) <
        ((2 ^ Erdos933.k n * 3 ^ Erdos933.l n : ℕ) : ℝ)} →
      Set.Infinite {n : ℕ | (C + 1) * (n : ℝ) * Real.log (n : ℝ) <
        ((2 ^ Erdos933.k n * 3 ^ Erdos933.l n : ℕ) : ℝ)}
  )

def H2 : Prop :=
  ∀ M : ℕ,
    (∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ M * n * Nat.log 3 n < 2 ^ Erdos933.k n * 3 ^ Erdos933.l n) →
    (∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      (M + 2) * n * (Nat.log 2 n + 1) < 2 ^ Erdos933.k n * 3 ^ Erdos933.l n)

theorem main : H1 → H2 → OMA.R_Erdos933_erdos_933_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos933_erdos_933_R1_H2_R1
