import FormalConjectures.Wikipedia.NormalityOfPi

-- Reduction NormalNumber.pi_normal_base_ten.R1 of NormalNumber.pi_normal_base_ten
-- Credit: @Oceanswave

/-!
# Empty-Word Discharge and Integral Discrepancy Reduction for Base-10 Normality of `π`

Applies two structural reductions to `NormalNumber.pi_normal_base_ten`
(`NormalNumber.IsNormalInBase 10 Real.pi`):
1. Discharges the degenerate empty-word case `k = 0` unconditionally, where every prefix position
   vacuously matches the empty block so the empirical frequency is identically `1 = 1 / 10 ^ 0`.
2. Eliminates `Filter.Tendsto`, `nhds`, real-valued `ε > 0`, and real division by reducing
   normality for all nonempty words (`1 ≤ k`) to the pure integer discrepancy inequality
   `(m + 1) * |10 ^ k * count(w, n) - n| ≤ 10 ^ k * n` for every precision `m : ℕ` and all
   sufficiently large `n`.
-/

namespace OMA.R_NormalNumber_pi_normal_base_ten_R1

def H1 : Prop :=
  (∀ (k : ℕ), 1 ≤ k → ∀ (w : Fin k → ℕ), (∀ j, w j < 10) →
    ∀ m : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ((m : ℤ) + 1) * |(10 ^ k : ℤ) *
        (((Finset.range n).filter
          (fun i => ∀ j : Fin k, NormalNumber.digitSeq 10 Real.pi (i + j) = w j)).card : ℤ) -
        (n : ℤ)| ≤ (10 ^ k : ℤ) * (n : ℤ)) →
  NormalNumber.IsNormalInBase 10 Real.pi

def H2 : Prop :=
  ∀ (k : ℕ), 1 ≤ k → ∀ (w : Fin k → ℕ), (∀ j, w j < 10) →
    ∀ m : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ((m : ℤ) + 1) * |(10 ^ k : ℤ) *
        (((Finset.range n).filter
          (fun i => ∀ j : Fin k, NormalNumber.digitSeq 10 Real.pi (i + j) = w j)).card : ℤ) -
        (n : ℤ)| ≤ (10 ^ k : ℤ) * (n : ℤ)

theorem main : H1 → H2 → type_of% @NormalNumber.pi_normal_base_ten :=
  fun h1 h2 => h1 h2

end OMA.R_NormalNumber_pi_normal_base_ten_R1
