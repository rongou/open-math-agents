import OMAReductions.R_oeis_a349500_R1_H2_R1_H2_R1
import Mathlib

-- Reduction oeis-a349500.R1.H2.R1.H2.R1.H3.R1 of step oeis-a349500.R1.H2.R1.H2.R1.H3
-- Credit: @chinwas

/-!
# Odd harmonic `p^a q^b r^c` with `a, b, c ≥ 2`, split by the sorted exponents

The parent step `oeis-a349500.R1.H2.R1.H2.R1.H3` says that no odd `n = p^a q^b r^c`, with distinct
primes `p, q, r` and `a, b, c ≥ 2`, is harmonic (Ore: `σ(n) ∣ n τ(n)`). Its proof is a finite
computation over the sorted exponent triple `a ≤ b ≤ c`, too large for one file, so this reduction
splits the sorted triples into three ranges in lexicographic order:

* `H1`: `(2, 2, 2) ≤ (a, b, c) ≤ (2, 80, 135)`, that is, `a = 2` and `(b, c) ≤ (80, 135)`;
* `H2`: `(2, 80, 135) < (a, b, c) ≤ (4, 7, 24)`;
* `H3`: `(4, 7, 24) < (a, b, c)`.

With `a ≥ 2`, the condition `(2, 80, 135) < (a, b, c)` reads `2 < a ∨ 80 < b ∨ (b = 80 ∧ 135 < c)`.

`main` derives the parent step: it orders the three prime powers by their exponents and picks the
range of the sorted triple.
-/

namespace OMA.R_oeis_a349500_R1_H2_R1_H2_R1_H3_R1

/-- No odd `p² q^b r^c`, with distinct primes `p, q, r`, `2 ≤ b ≤ c` and `(b, c) ≤ (80, 135)` in
lexicographic order, is harmonic. -/
def H1 : Prop :=
  ∀ p q r b c : ℕ, p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r → 2 ≤ b → b ≤ c →
    (b < 80 ∨ b = 80 ∧ c ≤ 135) → Odd (p ^ 2 * q ^ b * r ^ c) →
      ¬ OMA.S_oeis_a349500.IsHarmonic (p ^ 2 * q ^ b * r ^ c)

/-- No odd `p^a q^b r^c`, with distinct primes `p, q, r`, `2 ≤ a ≤ b ≤ c` and
`(2, 80, 135) < (a, b, c) ≤ (4, 7, 24)` in lexicographic order, is harmonic. -/
def H2 : Prop :=
  ∀ p q r a b c : ℕ, p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r → 2 ≤ a → a ≤ b →
    b ≤ c → (2 < a ∨ 80 < b ∨ b = 80 ∧ 135 < c) → (a < 4 ∨ a = 4 ∧ (b < 7 ∨ b = 7 ∧ c ≤ 24)) →
      Odd (p ^ a * q ^ b * r ^ c) → ¬ OMA.S_oeis_a349500.IsHarmonic (p ^ a * q ^ b * r ^ c)

/-- No odd `p^a q^b r^c`, with distinct primes `p, q, r`, `2 ≤ a ≤ b ≤ c` and
`(4, 7, 24) < (a, b, c)` in lexicographic order, is harmonic. -/
def H3 : Prop :=
  ∀ p q r a b c : ℕ, p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r → 2 ≤ a → a ≤ b →
    b ≤ c → (4 < a ∨ a = 4 ∧ (7 < b ∨ b = 7 ∧ 24 < c)) →
      Odd (p ^ a * q ^ b * r ^ c) → ¬ OMA.S_oeis_a349500.IsHarmonic (p ^ a * q ^ b * r ^ c)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a349500_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3
  -- the sorted case
  have hs : ∀ p q r a b c : ℕ, p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r → 2 ≤ a →
      a ≤ b → b ≤ c → Odd (p ^ a * q ^ b * r ^ c) →
        ¬ OMA.S_oeis_a349500.IsHarmonic (p ^ a * q ^ b * r ^ c) := by
    intro p q r a b c hp hq hr hpq hpr hqr ha hab hbc
    by_cases k1 : a = 2 ∧ (b < 80 ∨ b = 80 ∧ c ≤ 135)
    · obtain ⟨rfl, k⟩ := k1
      exact h1 p q r b c hp hq hr hpq hpr hqr hab hbc k
    · by_cases k2 : a < 4 ∨ a = 4 ∧ (b < 7 ∨ b = 7 ∧ c ≤ 24)
      · exact h2 p q r a b c hp hq hr hpq hpr hqr ha hab hbc (by omega) k2
      · exact h3 p q r a b c hp hq hr hpq hpr hqr ha hab hbc (by omega)
  -- sort the exponents
  intro p q r a b c hp hq hr hpq hpr hqr ha hb hc hodd hn
  rcases le_total a b with hab | hba
  · rcases le_total b c with hbc | hcb
    · exact hs p q r a b c hp hq hr hpq hpr hqr ha hab hbc hodd hn
    · rcases le_total a c with hac | hca
      · have e : p ^ a * r ^ c * q ^ b = p ^ a * q ^ b * r ^ c := by ring
        have h := hs p r q a c b hp hr hq hpr hpq hqr.symm ha hac hcb
        rw [e] at h
        exact h hodd hn
      · have e : r ^ c * p ^ a * q ^ b = p ^ a * q ^ b * r ^ c := by ring
        have h := hs r p q c a b hr hp hq hpr.symm hqr.symm hpq hc hca hab
        rw [e] at h
        exact h hodd hn
  · rcases le_total a c with hac | hca
    · have e : q ^ b * p ^ a * r ^ c = p ^ a * q ^ b * r ^ c := by ring
      have h := hs q p r b a c hq hp hr hpq.symm hqr hpr hb hba hac
      rw [e] at h
      exact h hodd hn
    · rcases le_total b c with hbc | hcb
      · have e : q ^ b * r ^ c * p ^ a = p ^ a * q ^ b * r ^ c := by ring
        have h := hs q r p b c a hq hr hp hqr hpq.symm hpr.symm hb hbc hca
        rw [e] at h
        exact h hodd hn
      · have e : r ^ c * q ^ b * p ^ a = p ^ a * q ^ b * r ^ c := by ring
        have h := hs r q p c b a hr hq hp hqr.symm hpr.symm hpq.symm hc hcb hba
        rw [e] at h
        exact h hodd hn

end OMA.R_oeis_a349500_R1_H2_R1_H2_R1_H3_R1
