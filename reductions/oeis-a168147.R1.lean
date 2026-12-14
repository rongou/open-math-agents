import OMAStatements.S_oeis_a168147

-- Reduction oeis-a168147.R1 of A168147: Primes of the form 10*n^3 + 1.
-- Credit: @hafidh561
--
-- The target is Bunyakovsky's conjecture for the cubic f(n) = 10 n^3 + 1, which is open: no
-- polynomial of degree at least two is known to take infinitely many prime values.  This
-- reduction isolates the two inputs that an eventual proof needs, and proves everything else
-- in this file (the no-fixed-divisor condition, positivity of the values, and injectivity of
-- n |-> 10 n^3 + 1).
--
--   H1: Bunyakovsky's conjecture for binomial cubics a n^3 + b with a > 0, irreducible over Q
--       and no fixed prime divisor.  This is the standard open conjecture, in the smallest
--       shape that contains f.
--   H2: 10 X^3 + 1 is irreducible over Q.  A concrete lemma Mathlib does not have; it can be
--       proved independently (e.g. via the rational root theorem: a root c has c^3 = -1/10).

namespace OMA.R_oeis_a168147_R1

open Polynomial

/-- Bunyakovsky's conjecture for binomial cubics: if `a * X ^ 3 + b` is irreducible over `Q`
with `a > 0` and no prime divides all values `a * n ^ 3 + b`, then infinitely many `n` give a
prime value. -/
def H1 : Prop :=
  ∀ a b : ℕ, 0 < a →
    Irreducible ((C (a : ℚ)) * X ^ 3 + C (b : ℚ)) →
    (∀ q : ℕ, q.Prime → ∃ n : ℕ, ¬ q ∣ a * n ^ 3 + b) →
    {n : ℕ | (a * n ^ 3 + b).Prime}.Infinite

/-- The polynomial `10 X ^ 3 + 1` is irreducible over `Q`. -/
def H2 : Prop :=
  Irreducible ((C (10 : ℚ)) * X ^ 3 + C (1 : ℚ))

/-- No prime divides all values of `10 n ^ 3 + 1`: at `n = q` the value is `1` modulo `q`. -/
lemma no_fixed_divisor : ∀ q : ℕ, q.Prime → ∃ n : ℕ, ¬ q ∣ 10 * n ^ 3 + 1 := by
  intro q hq
  refine ⟨q, ?_⟩
  intro hdvd
  have hZ : ((q : ℤ)) ∣ 10 * (q : ℤ) ^ 3 + 1 := by exact_mod_cast hdvd
  have hZ3 : ((q : ℤ)) ∣ 10 * (q : ℤ) ^ 3 := ⟨10 * (q : ℤ) ^ 2, by ring⟩
  have hone : ((q : ℤ)) ∣ 1 := by
    have h := Int.dvd_sub hZ hZ3
    simpa using h
  have hle : (q : ℤ) ≤ 1 := Int.le_of_dvd (by norm_num) hone
  have hq2 : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq.two_le
  omega

/-- The map `n |-> 10 * n ^ 3 + 1` is injective on the natural numbers. -/
lemma injective_formula : Function.Injective (fun n : ℕ => 10 * n ^ 3 + 1) := by
  intro x y hxy
  have h1 : 10 * x ^ 3 = 10 * y ^ 3 := Nat.add_right_cancel hxy
  have h2 : x ^ 3 = y ^ 3 := Nat.mul_left_cancel (by norm_num) h1
  exact Nat.pow_left_injective (by norm_num) h2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a168147.main := by
  intro h1 h2
  have hInf : {n : ℕ | (10 * n ^ 3 + 1).Prime}.Infinite :=
    h1 10 1 (by norm_num) h2 no_fixed_divisor
  have himg : ((fun n : ℕ => 10 * n ^ 3 + 1) '' {n : ℕ | (10 * n ^ 3 + 1).Prime}).Infinite :=
    (Set.infinite_image_iff injective_formula.injOn).mpr hInf
  refine Set.Infinite.mono ?_ himg
  rintro p ⟨n, hn, rfl⟩
  exact ⟨hn, n, rfl⟩

end OMA.R_oeis_a168147_R1
