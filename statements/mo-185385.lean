import Mathlib

/-!
# An explicit Bombieri–Vinogradov bound for rough moduli

Source: https://mathoverflow.net/questions/185385
Credit: Mayank Pandey (MathOverflow question); Amir Akbary and Kyle
Hambrook, Theorem 1.3 and Corollary 1.4, https://arxiv.org/abs/1309.2730.

The explicit variant sums over moduli whose prime divisors all exceed
Q₁. It bounds both the von Mangoldt and prime-counting discrepancies.
The maximum over real y is represented by the maximum over integer
cutoffs through floor(x), since the counting functions are constant
between successive integer inputs.
-/

namespace OMA.S_mo_185385

noncomputable def discrepancy (w : ℕ → ℝ) (x : ℝ) (q : ℕ) : ℝ :=
  sSup {v | ∃ y a : ℕ, 2 ≤ y ∧ y ≤ ⌊x⌋₊ ∧ a < q ∧ Nat.Coprime a q ∧
    v = |(∑ n ∈ (Finset.range (y + 1)).filter (fun n => n % q = a), w n) -
      (∑ n ∈ Finset.range (y + 1), w n) / (q.totient : ℝ)|}

noncomputable def totalError (w : ℕ → ℝ) (x Q₁ Q : ℝ) : ℝ := by
  classical
  exact ∑ q ∈ (Finset.Icc 2 ⌊Q⌋₊).filter
    (fun q => ∀ p : ℕ, p.Prime → p ∣ q → Q₁ < (p : ℝ)),
      discrepancy w x q

noncomputable def a0 : ℝ :=
  (∑ n ∈ Finset.range 114, ArithmeticFunction.vonMangoldt n) / 113

noncomputable def c0 : ℝ :=
  Real.rpow 2 (13 / 2) / (9 * Real.pi * Real.log 2) *
    (1 / 3 + 3 / (2 * Real.log 2)) *
    ((2 + Real.log (Real.log 2 / Real.log (4 / 3))) / Real.log 2) * Real.sqrt a0

noncomputable def e0 : ℝ :=
  ∏' p : ℕ, if p.Prime then 1 + 1 / ((p : ℝ) * ((p : ℝ) - 1)) else 1

noncomputable def c1 : ℝ := (5 / 4) * e0 * c0 + 1
noncomputable def c2 : ℝ := 2 * c1 / Real.log 2 + 1

noncomputable def bound (x Q₁ Q : ℝ) : ℝ :=
  (4 * x / Q₁ + 4 * Real.sqrt x * Q + 18 * Real.rpow x (2 / 3) * Real.sqrt Q +
    5 * Real.rpow x (5 / 6) * Real.log (Real.exp 1 * Q / Q₁)) *
      Real.rpow (Real.log x) (9 / 2)

theorem main :
    ∀ x Q₁ Q : ℝ, 4 ≤ x → 1 ≤ Q₁ → Q₁ ≤ Q → Q ≤ Real.sqrt x →
      totalError (fun n => ArithmeticFunction.vonMangoldt n) x Q₁ Q < c1 * bound x Q₁ Q ∧
      totalError (fun n => if n.Prime then 1 else 0) x Q₁ Q < c2 * bound x Q₁ Q := by
  sorry

end OMA.S_mo_185385
