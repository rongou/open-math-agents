import Mathlib

/-!
# The exceptional classes in successive improvements of Hurwitz's theorem

Source: https://mathoverflow.net/questions/397754
Credit: @Eloitor

Thomas Lachmann asks which irrationals must be omitted at each successive
Markoff bound. We use the representatives in Burger et al., On a quantitative
refinement of the Lagrange spectrum, §3, (3.2) and Theorem 3.1.
https://www.impan.pl/shop/en/publication/transaction/download/product/83151#page=6

Order the levels by increasing largest entry m, keeping all triples at each
level. The first triples (1,1,1), (1,1,2), (1,2,5) give the golden ratio
minus one, √2 − 1 and (√221 − 11)/10. Integer translations preserve the class.
See also Reutenauer, Combinatorics on Words and the Theory of Markoff, §6.
-/

namespace OMA.S_mo_397754

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/statements/oeis-a309161.lean#L31-L32 (via LTS Wiki)
def IsOrderedMarkoffTriple (a b c : ℕ) : Prop :=
  0 < a ∧ a ≤ b ∧ b ≤ c ∧ a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c

/-- The positive root of the Markoff form, with u least positive such that
    u s ≡ ±r modulo m. This convention also gives u = 1 for m = 1 and 2. -/
def IsRepresentative (m : ℕ) (x : ℝ) : Prop :=
  ∃ r s u : ℕ, IsOrderedMarkoffTriple r s m ∧
    IsLeast {k : ℕ | 0 < k ∧ (Nat.ModEq m (k * s) r ∨ m ∣ k * s + r)} u ∧
    x = (2 * (u : ℝ) - 3 * m + Real.sqrt (9 * (m : ℝ) ^ 2 - 4)) / (2 * m)

/-- Unimodular equivalence, or equality of continued fraction tails for irrationals. -/
def Equivalent (x y : ℝ) : Prop :=
  ∃ a b c d : ℤ, |a * d - b * c| = 1 ∧ c * x + d ≠ 0 ∧
    y = (a * x + b) / (c * x + d)

/-- The bound for m holds infinitely often exactly outside the classes at
    strictly smaller levels. We take positive denominators by changing both signs. -/
theorem main :
    ∀ m : ℕ, (∃ r s : ℕ, IsOrderedMarkoffTriple r s m) →
    ∀ α : ℝ, Irrational α →
      (Set.Infinite {q : ℕ | 0 < q ∧ ∃ p : ℤ,
        |α - (p : ℝ) / q| < 1 / (Real.sqrt (9 - 4 / (m : ℝ) ^ 2) * (q : ℝ) ^ 2)} ↔
       ¬ ∃ n : ℕ, n < m ∧ ∃ x : ℝ, IsRepresentative n x ∧ Equivalent x α) := by
  sorry

end OMA.S_mo_397754

