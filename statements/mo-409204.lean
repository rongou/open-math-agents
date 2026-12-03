import Mathlib

/-!
# Jordan decomposition of a rank-one discriminant form

Source: https://mathoverflow.net/questions/409204

Exercise 14.18 asks for the Jordan decomposition of the discriminant form of
the integer lattice with quadratic form 3x². The final question also asks
for the decompositions for coefficients p and pq, with p and q odd primes.

Formalization notes:
* For Q(x) = ax² the pairing is 2axy. For positive a the dual of the integer
  lattice is (1/(2a))ℤ. The residue of the numerator identifies its quotient
  by ℤ with `ZMod (a * 2)`, and its quadratic value is the numerator squared
  divided by 4a, taken modulo ℤ. The form uses the least nonnegative numerator
  representative and takes values in `AddCircle (1 : ℚ)`, the group ℚ/ℤ.
* Each decomposition gives an additive isomorphism from the primary
  summands to the discriminant group and specifies the quadratic value.
  The map and value are stated for all integer representatives.
* At a = 3 the primary quadratic values are x²/3 and 3y²/4, the components
  A₃¹ and A₂³ in the exercise. When the primes coincide the odd primary
  summand has order p². When they differ it splits into orders p and q.
-/

namespace OMA.S_mo_409204

def discriminantValue (a : ℕ) (x : ZMod (a * 2)) : AddCircle (1 : ℚ) :=
  (((x.val : ℚ) ^ 2 / (4 * (a : ℚ))) : ℚ)

def TwoSummands (a : ℕ) : Prop :=
  ∃ e : ZMod a × ZMod 2 ≃+ ZMod (a * 2), ∀ x y : ℤ,
    e ((x : ZMod a), (y : ZMod 2)) = (2 * x + (a : ℤ) * y : ℤ) ∧
    discriminantValue a (e ((x : ZMod a), (y : ZMod 2))) =
      (((x : ℚ) ^ 2 / (a : ℚ) + (a : ℚ) * (y : ℚ) ^ 2 / 4 : ℚ) :
        AddCircle (1 : ℚ))

def ThreeSummands (p q : ℕ) : Prop :=
  ∃ e : (ZMod p × ZMod q) × ZMod 2 ≃+ ZMod ((p * q) * 2), ∀ x y z : ℤ,
    e (((x : ZMod p), (y : ZMod q)), (z : ZMod 2)) =
      (2 * ((q : ℤ) * x + (p : ℤ) * y) + (p : ℤ) * (q : ℤ) * z : ℤ) ∧
    discriminantValue (p * q) (e (((x : ZMod p), (y : ZMod q)), (z : ZMod 2))) =
      (((q : ℚ) * (x : ℚ) ^ 2 / (p : ℚ) + (p : ℚ) * (y : ℚ) ^ 2 / (q : ℚ) +
        (p : ℚ) * (q : ℚ) * (z : ℚ) ^ 2 / 4 : ℚ) : AddCircle (1 : ℚ))

theorem main :
    TwoSummands 3 ∧
    (∀ p : ℕ, p.Prime → Odd p → TwoSummands p) ∧
    (∀ p q : ℕ, p.Prime → q.Prime → Odd p → Odd q →
      if p = q then TwoSummands (p * q) else ThreeSummands p q) := by
  sorry

end OMA.S_mo_409204
