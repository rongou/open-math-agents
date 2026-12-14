import OMAReductions.R_OeisA262781_conjecture_2_R2

-- Reduction OeisA262781.conjecture_2.R2.H2.R1 of step OeisA262781.conjecture_2.R2.H2
-- Credit: @EN1AK
-- Split the search for three prime shifts into three successive cardinality steps.
-- The finite-set packaging is isolated in `main`; each hypothesis concerns only
-- mathematical witnesses for the same representation equation.

namespace OMA.R_OeisA262781_conjecture_2_R2_H2_R1

/-- Every sufficiently large integer admits at least one prime shift. -/
def H1 : Prop :=
  ∀ n : ℕ, 5948 < n → ∃ p : ℕ,
    p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ n = p * (p - 1) + (x ^ 2 + z * z.totient)

/-- One prime shift can be upgraded to two strictly ordered prime shifts. -/
def H2 : Prop :=
  ∀ n : ℕ, 5948 < n →
    (∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧
      n = p * (p - 1) + (x ^ 2 + z * z.totient)) →
    ∃ p q : ℕ, p < q ∧
      (p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ n = p * (p - 1) + (x ^ 2 + z * z.totient)) ∧
      (q.Prime ∧ ∃ x z : ℕ, 0 < z ∧ n = q * (q - 1) + (x ^ 2 + z * z.totient))

/-- Two strictly ordered prime shifts can be upgraded to three. -/
def H3 : Prop :=
  ∀ n : ℕ, 5948 < n →
    (∃ p q : ℕ, p < q ∧
      (p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ n = p * (p - 1) + (x ^ 2 + z * z.totient)) ∧
      (q.Prime ∧ ∃ x z : ℕ, 0 < z ∧ n = q * (q - 1) + (x ^ 2 + z * z.totient))) →
    ∃ p q r : ℕ, p < q ∧ q < r ∧
      (p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ n = p * (p - 1) + (x ^ 2 + z * z.totient)) ∧
      (q.Prime ∧ ∃ x z : ℕ, 0 < z ∧ n = q * (q - 1) + (x ^ 2 + z * z.totient)) ∧
      (r.Prime ∧ ∃ x z : ℕ, 0 < z ∧ n = r * (r - 1) + (x ^ 2 + z * z.totient))

theorem main : H1 → H2 → H3 → OMA.R_OeisA262781_conjecture_2_R2.H2 := by
  intro h1 h2 h3 n hn
  obtain ⟨p, q, r, hpq, hqr, hp, hq, hr⟩ := h3 n hn (h2 n hn (h1 n hn))
  refine ⟨p, q, r, hpq, hqr, ?_⟩
  intro s hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl
  · exact hp
  · exact hq
  · exact hr

end OMA.R_OeisA262781_conjecture_2_R2_H2_R1
