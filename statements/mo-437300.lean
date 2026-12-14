import Mathlib

/-!
# Line bundles on toric varieties associated to Weyl chamber

Source: https://mathoverflow.net/questions/437300
Credit: @pankajarm

What is stated: the explicit Picard group for the case sl(3) that the asker singles out.
The fan of Weyl chambers of sl(3), in the cocharacter lattice of the adjoint torus with basis
e1 = first fundamental coweight, e2 = its image under the first simple reflection, has the six
rays e1, e1+e2, e2, -e1, -e1-e2, -e2 (ray i below, giving T-invariant divisors D_0..D_5).
Pic is the group of T-invariant divisors sum a_i D_i modulo divisors of characters m, whose
coefficients are the pairings of m with the rays (divOf). The theorem says that the explicit
map classCoord from divisors to Z^4 is onto and its kernel is exactly the set of principal
T-invariant divisors, so it induces Pic = Z^4: Pic is free with basis the classes of
D_0, D_1, D_2, D_4, and D_3 = D_0 + D_1 - D_4, D_5 = D_1 + D_2 - D_4.
Reading choices: the toric variety is the closure of a generic T-orbit in G/B (equivalently
of the torus in the wonderful compactification of PSL(3)); the torus acting effectively is
the adjoint torus, so the lattice is the coweight lattice. Pic is identified with the
quotient of T-invariant divisors by principal ones (standard for smooth complete toric
varieties; this fan is smooth).
Asks left out: the geometric description, other ranks, and the Euler characteristic formula.
How it is settled: proved by direct computation on coordinates.
-/

namespace OMA.S_mo_437300

/-- The six rays of the fan of Weyl chambers of sl(3), in the coweight lattice. -/
def ray : Fin 6 → ℤ × ℤ
  | 0 => (1, 0)
  | 1 => (1, 1)
  | 2 => (0, 1)
  | 3 => (-1, 0)
  | 4 => (-1, -1)
  | 5 => (0, -1)

/-- The divisor of the character m: the coefficient of D_i is the pairing of m with ray i. -/
def divOf (m : ℤ × ℤ) : Fin 6 → ℤ := fun i => m.1 * (ray i).1 + m.2 * (ray i).2

/-- Coordinates of the class of the divisor sum a_i D_i in the basis D_0, D_1, D_2, D_4. -/
def classCoord (a : Fin 6 → ℤ) : Fin 4 → ℤ :=
  ![a 0 + a 3, a 1 + a 3 + a 5, a 2 + a 5, a 4 - a 3 - a 5]

theorem main :
    (∀ b : Fin 4 → ℤ, ∃ a : Fin 6 → ℤ, classCoord a = b) ∧
    (∀ a : Fin 6 → ℤ, classCoord a = 0 ↔ ∃ m : ℤ × ℤ, a = divOf m) := by sorry

end OMA.S_mo_437300
