import Mathlib

/-!
# Coordinates of quadratic forms on finite abelian groups

Azat M. Gainutdinov, Simon Lentner, and Tobias Ohrmann,
*Modularization of small quantum groups*, Proposition 2.13(1).
https://arxiv.org/abs/1809.02116

On a product of finite cyclic groups, a quadratic form is determined by its values on
the cyclic generators and by the off-diagonal values of its polarization. Each of
these values has a unique exponent in the indicated range for a complex root of unity.
The multiplicative target of the paper is written additively using complex units.
-/

namespace OMA.S_arxiv_1809_02116

abbrev CyclicProduct {n : ℕ} (m : Fin n → ℕ) := (i : Fin n) → ZMod (m i)
abbrev Values := Additive ℂˣ

def generator {n : ℕ} (m : Fin n → ℕ) (i : Fin n) : CyclicProduct m := Pi.single i 1

def asComplex (z : Values) : ℂ := ((Additive.toMul z : ℂˣ) : ℂ)

noncomputable def root (k : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / k)

theorem main : ∀ (n : ℕ) (m : Fin n → ℕ), (∀ i, 0 < m i) →
    ∀ Q : QuadraticMap ℤ (CyclicProduct m) Values,
    (∀ i, ∃! r : ℕ, r < Nat.gcd 2 (m i) * m i ∧
      asComplex (Q (generator m i)) = root (Nat.gcd 2 (m i) * m i) ^ r) ∧
    (∀ i j, i < j → ∃! r : ℕ, r < Nat.gcd (m i) (m j) ∧
      asComplex (QuadraticMap.polar Q (generator m i) (generator m j)) =
        root (Nat.gcd (m i) (m j)) ^ r) ∧
    (∀ Q' : QuadraticMap ℤ (CyclicProduct m) Values,
      (∀ i, Q (generator m i) = Q' (generator m i)) →
      (∀ i j, i < j →
        QuadraticMap.polar Q (generator m i) (generator m j) =
        QuadraticMap.polar Q' (generator m i) (generator m j)) → Q = Q') := by
  sorry

end OMA.S_arxiv_1809_02116
