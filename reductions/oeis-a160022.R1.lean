import OMAStatements.S_oeis_a160022
import Mathlib

-- Reduction oeis-a160022.R1 of A160022: Primes p such that p^4 + 5^4 + 3^4 is prime.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A160022 reduced to Schinzel's Hypothesis H for the pair (X, X^4 + 706)

A160022 conjectures that infinitely many primes `p` have `p ^ 4 + 5 ^ 4 + 3 ^ 4 = p ^ 4 + 706` prime.
No elementary congruence can produce such primes: a residue class can only *exclude* a prime divisor.
The natural input is therefore a prime-values-of-polynomials theorem for the pair `(X, X^4 + 706)`:
`n` is a solution exactly when both `n` and `n ^ 4 + 706` are prime, which is what Schinzel's
Hypothesis H (Schinzel and Sierpiński 1958) predicts.

* `H1` is the `k = 2` case of Schinzel's Hypothesis H for monic integer polynomials: a standard
  named conjecture, not in Mathlib.
* `H2` is the irreducibility of `X ^ 4 + 706` over `Z`; it is Eisenstein at the prime `2`
  (`2 | 706`, `4 ∤ 706`), so it is a concrete, immediately provable step.

Proved here: `707 = 7 * 101` and the resulting no-fixed-prime-divisor condition; the transfer from
integer values to `Nat.Prime`; and the final implication. The second polynomial is monic with
positive leading coefficient and takes positive values at natural arguments, so `H1` applies.
-/

namespace OMA.R_oeis_a160022_R1

open Polynomial

/-- The `k = 2` case of Schinzel's Hypothesis H: two monic, irreducible integer polynomials with
no fixed prime divisor take prime values at infinitely many natural arguments simultaneously. -/
def H1 : Prop :=
  ∀ f g : ℤ[X], f.Monic → g.Monic → Irreducible f → Irreducible g →
    (∀ q : ℕ, q.Prime → ∃ n : ℕ,
      ¬ (q : ℤ) ∣ f.eval (n : ℤ) ∧ ¬ (q : ℤ) ∣ g.eval (n : ℤ)) →
    Set.Infinite {n : ℕ | Nat.Prime (f.eval (n : ℤ)).natAbs ∧
      Nat.Prime (g.eval (n : ℤ)).natAbs}

/-- `X ^ 4 + 706` is irreducible over `Z` (Eisenstein's criterion at the prime `2`). -/
def H2 : Prop := Irreducible (X ^ 4 + C (706 : ℤ) : ℤ[X])

/-- A prime dividing `707 = 7 * 101` is `7` or `101`. -/
lemma prime_dvd_707 {q : ℕ} (hq : q.Prime) (h : q ∣ 707) : q = 7 ∨ q = 101 := by
  have h707 : (707 : ℕ) = 7 * 101 := by norm_num
  rw [h707] at h
  rcases (Nat.Prime.dvd_mul hq).mp h with h7 | h101
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h7)
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h101)

/-- No prime divides both `n` and `n ^ 4 + 706` for every natural `n`. -/
lemma no_fixed_divisor (q : ℕ) (hq : q.Prime) :
    ∃ n : ℕ, ¬ q ∣ n ∧ ¬ q ∣ n ^ 4 + 706 := by
  by_cases h : q ∣ 707
  · have hq' : q = 7 ∨ q = 101 := prime_dvd_707 hq h
    rcases hq' with rfl | rfl
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨1, hq.not_dvd_one, by simpa using h⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a160022.main := by
  intro h1 h2
  have hm1 : Monic (X : ℤ[X]) := monic_X
  have hm2 : Monic ((X ^ 4 + C (706 : ℤ)) : ℤ[X]) := monic_X_pow_add_C 706 (by norm_num)
  have hadm : ∀ q : ℕ, q.Prime → ∃ n : ℕ,
      ¬ (q : ℤ) ∣ (X : ℤ[X]).eval (n : ℤ) ∧
      ¬ (q : ℤ) ∣ ((X ^ 4 + C (706 : ℤ)) : ℤ[X]).eval (n : ℤ) := by
    intro q hq
    obtain ⟨n, hn1, hn2⟩ := no_fixed_divisor q hq
    refine ⟨n, ?_, ?_⟩
    · simpa using (Int.ofNat_dvd.not.mpr hn1)
    · have e : ((X ^ 4 + C (706 : ℤ)) : ℤ[X]).eval (n : ℤ) = ((n ^ 4 + 706 : ℕ) : ℤ) := by
        simp only [eval_add, eval_pow, eval_X, eval_C]
        push_cast
        ring
      rw [e]
      exact Int.ofNat_dvd.not.mpr hn2
  have hinf := h1 X (X ^ 4 + C (706 : ℤ)) hm1 hm2 irreducible_X h2 hadm
  refine Set.Infinite.mono ?_ hinf
  rintro n ⟨hn1, hn2⟩
  have e1 : (X : ℤ[X]).eval (n : ℤ) = (n : ℤ) := by simp
  rw [e1, Int.natAbs_natCast] at hn1
  have e2 : ((X ^ 4 + C (706 : ℤ)) : ℤ[X]).eval (n : ℤ) = ((n ^ 4 + 5 ^ 4 + 3 ^ 4 : ℕ) : ℤ) := by
    simp only [eval_add, eval_pow, eval_X, eval_C]
    push_cast
    ring
  rw [e2, Int.natAbs_natCast] at hn2
  exact ⟨hn1, hn2⟩

end OMA.R_oeis_a160022_R1
