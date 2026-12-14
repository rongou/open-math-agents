import Mathlib

/-! Arseniy Sheydvasser, *The Ulam Sequence of the Integer Polynomial Ring*,
arXiv:1910.00109, Conjecture 1.6 (Conjecture 6 in the journal version). -/

namespace OMA.S_arxiv_1910_00109

/-- The integer pair `(a,b)` represents the polynomial `aX+b`. -/
abbrev LinearForm := ℤ × ℤ

/-- The order induced by the leading coefficient of the difference. -/
def precedes (p q : LinearForm) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

def closedInterval (p q : LinearForm) : Set LinearForm :=
  {r | ¬ precedes r p ∧ ¬ precedes q r}

/-- Possible next terms beyond the part of `U` strictly below `p`.
Ordering the summands counts each representation once. -/
def candidate (U : Set LinearForm) (p q : LinearForm) : Prop :=
  (∀ r ∈ U, precedes r p → precedes r q) ∧
    ∃! v : LinearForm × LinearForm,
      v.1 ∈ U ∧ v.2 ∈ U ∧ precedes v.1 v.2 ∧ v.1 + v.2 = q

/-- Definition 2.1 with initial terms `1` and `X`. Extrema are required
when the intersection with a closed interval is nonempty. -/
def isUlam (U : Set LinearForm) : Prop :=
  (∀ p, ¬ precedes (1, 0) p → (p ∈ U ↔ p = (0, 1) ∨ p = (1, 0))) ∧
  (∀ p q, precedes p q →
    let S := U ∩ closedInterval p q
    S.Nonempty → ∃ l ∈ S, ∃ r ∈ S, S ⊆ closedInterval l r) ∧
  ∀ p, precedes (1, 0) p →
    (p ∈ U ↔ candidate U p p ∧ ∀ q, candidate U p q → ¬ precedes q p)

/-- The standard form lists nonempty, separated intervals in order. -/
def standardForm (U : Set LinearForm) (left right : ℕ → LinearForm) : Prop :=
  (∀ i, ¬ precedes (right i) (left i)) ∧
  (∀ i, precedes (right i + (0, 1)) (left (i+1))) ∧
  U = ⋃ i, closedInterval (left i) (right i)

/-- For leading coefficient congruent to 1 or 2 modulo 3, subtracting
`⌊a/3⌋ (3X+λ')` gives the nonnegative polynomial remainder. -/
def inBands (period upper lower ε : ℝ) (p : LinearForm) : Prop :=
  let remainder := (p.2 : ℝ) - (↑(p.1 / 3) : ℝ) * period
  (p.1 % 3 = 1 ∧ period / 3 - ε < remainder ∧ remainder < upper + ε) ∨
  (p.1 % 3 = 2 ∧ lower - ε < remainder ∧ remainder < 2 * period / 3 + ε)

/-- Conjecture 1.6. The paper estimates the period correction and the two
cutoffs at 0.417031, 1.86 and −1.3, respectively, without specifying
error bounds for those estimates. -/
theorem main :
    ∀ (U : Set LinearForm) (left right : ℕ → LinearForm), isUlam U →
      standardForm U left right →
      ∃ period upper lower : ℝ, 0 < period ∧
        ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i ≥ N,
          inBands period upper lower ε (left i) ∧
          inBands period upper lower ε (right i) := by
  sorry

end OMA.S_arxiv_1910_00109
