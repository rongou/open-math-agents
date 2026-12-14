import OMAReductions.R_oeis_a000705_R1

-- Reduction oeis-a000705.R1.H2.R2 of step oeis-a000705.R1.H2
-- Credit: @joe-salamy

namespace OMA.R_oeis_a000705_R1_H2_R2

/-- Large exponents, at least 1/6: there both primes are at most 64 and both
denominators at most 8, so the assertion is a finite check. -/
def H1 : Prop :=
  ∀ p q a b : ℕ, p.Prime → q.Prime → p ≠ q → 0 < a → 0 < b →
    ∀ ε : ℝ, 0 < ε → 1 / 6 ≤ ε →
    (p : ℝ) ^ ε = ((a : ℝ) + 1) / (a : ℝ) →
    (q : ℝ) ^ ε ≠ ((b : ℝ) + 1) / (b : ℝ)

/-- Small rational exponents: clearing denominators turns the two threshold
equations into one rigid integer equation. -/
def H2 : Prop :=
  ∀ p q a b : ℕ, p.Prime → q.Prime → p ≠ q → 0 < a → 0 < b →
    ∀ ε : ℝ, 0 < ε → ε < 1 / 6 → ¬ Irrational ε →
    (p : ℝ) ^ ε = ((a : ℝ) + 1) / (a : ℝ) →
    (q : ℝ) ^ ε ≠ ((b : ℝ) + 1) / (b : ℝ)

/-- Small irrational exponents: the residual transcendence statement, a special
case of the four exponentials conjecture. -/
def H3 : Prop :=
  ∀ p q a b : ℕ, p.Prime → q.Prime → p ≠ q → 0 < a → 0 < b →
    ∀ ε : ℝ, 0 < ε → ε < 1 / 6 → Irrational ε →
    (p : ℝ) ^ ε = ((a : ℝ) + 1) / (a : ℝ) →
    (q : ℝ) ^ ε ≠ ((b : ℝ) + 1) / (b : ℝ)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a000705_R1.H2 := by
  intro h1 h2 h3 p q a b hp hq hpq ha hb ε hε hpa
  by_cases hbig : (1 / 6 : ℝ) ≤ ε
  · exact h1 p q a b hp hq hpq ha hb ε hε hbig hpa
  · have hsmall : ε < 1 / 6 := by linarith
    by_cases hirr : Irrational ε
    · exact h3 p q a b hp hq hpq ha hb ε hε hsmall hirr hpa
    · exact h2 p q a b hp hq hpq ha hb ε hε hsmall hirr hpa

end OMA.R_oeis_a000705_R1_H2_R2
