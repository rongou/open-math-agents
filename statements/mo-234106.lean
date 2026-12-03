import Mathlib

/-!
# Uniform partial sums after deleting Euler factors

Source: https://mathoverflow.net/questions/234106

The first block of removed primes is indexed by a prime-size cutoff N.
For each cutoff the further removed primes may be chosen among larger
primes on which the character is one. The bound is uniform in both the
cutoff and the partial sum, with the character, exponent, and M fixed.
-/

namespace OMA.S_mo_234106

open scoped BigOperators

def smallPrimes (N : ℕ) : Finset ℕ :=
  (Finset.range (N + 1)).filter Nat.Prime

noncomputable def removedValue {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (ε : ℝ) (S : Finset ℕ) : ℂ :=
  χ.LFunction (ε : ℂ) *
    ∏ p ∈ S, (1 - χ (p : ZMod q) / (((p : ℝ) ^ ε : ℝ) : ℂ))

noncomputable def partialSum {q : ℕ} (χ : DirichletCharacter ℂ q)
    (ε : ℝ) (S : Finset ℕ) (x : ℝ) : ℂ := by
  classical
  exact ∑ n ∈ (Finset.Ico 1 ⌈x⌉₊).filter (fun n => ∀ p ∈ S, ¬ p ∣ n),
    χ (n : ZMod q) / (((n : ℝ) ^ ε : ℝ) : ℂ)

theorem main :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ≠ 1 → (∀ a, (χ a).im = 0) →
      ∀ ε M : ℝ, 0 < ε → ε < 1 → ‖χ.LFunction (ε : ℂ)‖ < M →
        ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, ∃ A : Finset ℕ,
          (∀ p ∈ A, N < p ∧ p.Prime ∧ χ (p : ZMod q) = 1) ∧
          ‖removedValue χ ε (smallPrimes N ∪ A)‖ < M ∧
          ∀ x : ℝ, 1 ≤ x →
            ‖partialSum χ ε (smallPrimes N ∪ A) x‖ < K * x ^ ε := by
  sorry

end OMA.S_mo_234106
