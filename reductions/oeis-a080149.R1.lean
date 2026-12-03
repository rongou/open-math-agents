import OMAStatements.S_oeis_a080149
import Mathlib

-- Reduction oeis-a080149.R1 of A080149: Numbers k such that k^2 + 1 and k^2 + 3 are both prime.
-- Credit: @hafidh561

/-!
# A080149 from Schinzel's hypothesis H

The OEIS entry says that Hardy and Littlewood conjectured the sequence to be infinite, and that it
is the intersection of A005574 (`k^2 + 1` prime) and A049422 (`k^2 + 3` prime). Both polynomials
`X^2 + 1` and `X^2 + 3` are irreducible over `ℤ` and, for every prime `p`, there is an `n` with
`p` dividing neither value, so Schinzel's hypothesis H (the standard common generalization of the
Hardy-Littlewood prime-tuple conjectures) predicts infinitely many simultaneous prime values.
Schinzel's H is open; it is not in Mathlib (a `sorry`-shaped statement of it is in
formal-conjectures as `Schinzel.schinzel_conjecture`).

* `H1` is Schinzel's hypothesis H for sets of integer polynomials: an irreducible polynomial with
  positive leading coefficient and no fixed prime divisor takes prime values simultaneously for
  infinitely many `n`. This is the whole difficulty.
* `H2` is the concrete admissibility input for the pair `{X^2 + 1, X^2 + 3}`: both are irreducible
  with positive leading coefficient, and every prime `p` admits `n` dividing neither value.
  This is a separate, finite-style obligation for each `p` (take `n = 0`, or `n = 1` for `p = 3`).

`main` specializes Schinzel's H to this pair and translates `(f.eval n).natAbs` to `n^2 + 1` and
`n^2 + 3`.
-/

namespace OMA.R_oeis_a080149_R1

open Polynomial

/-- Schinzel's hypothesis H: an admissible finite set of integer polynomials takes prime values
simultaneously for infinitely many natural numbers. -/
def H1 : Prop :=
  ∀ fs : Finset ℤ[X],
    (∀ f ∈ fs, 1 ≤ f.degree ∧ Irreducible f ∧ 0 < f.leadingCoeff) →
    (∀ p : ℕ, p.Prime → ∃ n : ℕ, ∀ f ∈ fs, ¬ (p : ℤ) ∣ f.eval (n : ℤ)) →
    Set.Infinite {n : ℕ | ∀ f ∈ fs, (f.eval (n : ℤ)).natAbs.Prime}

/-- The admissibility of `X^2 + 1` and `X^2 + 3`: irreducible, positive leading coefficient, and
no prime divides both values for every `n`. -/
def H2 : Prop :=
  (1 ≤ (X ^ 2 + 1 : ℤ[X]).degree ∧ Irreducible (X ^ 2 + 1 : ℤ[X]) ∧
      0 < (X ^ 2 + 1 : ℤ[X]).leadingCoeff) ∧
    (1 ≤ (X ^ 2 + 3 : ℤ[X]).degree ∧ Irreducible (X ^ 2 + 3 : ℤ[X]) ∧
      0 < (X ^ 2 + 3 : ℤ[X]).leadingCoeff) ∧
    (∀ p : ℕ, p.Prime → ∃ n : ℕ,
      ¬ (p : ℤ) ∣ ((n : ℤ) ^ 2 + 1) ∧ ¬ (p : ℤ) ∣ ((n : ℤ) ^ 2 + 3))

lemma natAbs_eval_X2_add_one (n : ℕ) :
    ((X ^ 2 + 1 : ℤ[X]).eval (n : ℤ)).natAbs = n ^ 2 + 1 := by
  have h : ((X ^ 2 + 1 : ℤ[X]).eval (n : ℤ)) = ((n ^ 2 + 1 : ℕ) : ℤ) := by
    simp [Polynomial.eval_add, Polynomial.eval_pow]
  rw [h, Int.natAbs_natCast]

lemma natAbs_eval_X2_add_three (n : ℕ) :
    ((X ^ 2 + 3 : ℤ[X]).eval (n : ℤ)).natAbs = n ^ 2 + 3 := by
  have h : ((X ^ 2 + 3 : ℤ[X]).eval (n : ℤ)) = ((n ^ 2 + 3 : ℕ) : ℤ) := by
    simp [Polynomial.eval_add, Polynomial.eval_pow]
  rw [h, Int.natAbs_natCast]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a080149.main := by
  intro h1 h2
  obtain ⟨hP1, hP3, hadm⟩ := h2
  have hcond : ∀ f ∈ ({X ^ 2 + 1, X ^ 2 + 3} : Finset ℤ[X]),
      1 ≤ f.degree ∧ Irreducible f ∧ 0 < f.leadingCoeff := by
    intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · exact hP1
    · exact hP3
  have hsch : ∀ p : ℕ, p.Prime → ∃ n : ℕ,
      ∀ f ∈ ({X ^ 2 + 1, X ^ 2 + 3} : Finset ℤ[X]), ¬ (p : ℤ) ∣ f.eval (n : ℤ) := by
    intro p hp
    obtain ⟨n, hn1, hn3⟩ := hadm p hp
    refine ⟨n, ?_⟩
    intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · simpa [Polynomial.eval_add, Polynomial.eval_pow] using hn1
    · simpa [Polynomial.eval_add, Polynomial.eval_pow] using hn3
  have hinf := h1 _ hcond hsch
  refine Set.Infinite.mono ?_ hinf
  intro n hn
  have h1' : (n ^ 2 + 1).Prime := by
    have hthis := hn (X ^ 2 + 1) (by simp)
    rw [natAbs_eval_X2_add_one] at hthis
    simpa only [Int.natAbs_natCast] using hthis
  have h3' : (n ^ 2 + 3).Prime := by
    have hthis := hn (X ^ 2 + 3) (by simp)
    rw [natAbs_eval_X2_add_three] at hthis
    simpa only [Int.natAbs_natCast] using hthis
  have hpos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      exact absurd h1' (by decide)
    · exact h
  exact ⟨hpos, h1', h3'⟩

end OMA.R_oeis_a080149_R1
