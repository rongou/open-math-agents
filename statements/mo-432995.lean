import Mathlib

/-!
# Sharp two-dimensional cross-polytope example
MathOverflow question 432995 asks whether the upper bound in Minkowski's
second theorem can improve for the ℓ¹ unit ball and sublattices of ℤᵗ. For
t=2 consider the index-two lattice of points with even coordinate sum.
We show that its two independent vectors (1,1) and (1,-1) have ℓ¹ norm 2,
and every nonzero lattice point has norm at least 2. Their determinant has
absolute value 2. Thus both successive minima are 2, and because the ℓ¹
unit ball has area 2, the upper bound is attained. We formalize the lattice
arithmetic; the volume computation and Minkowski theorem are not formalized.

Source: https://mathoverflow.net/questions/432995
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_432995

theorem main :
    (∀ x y : ℤ, (2:ℤ) ∣ x+y → (x ≠ 0 ∨ y ≠ 0) → 2 ≤ |x|+|y|) ∧
    (|(1:ℤ)|+|1|=2 ∧ |(1:ℤ)|+|-1|=2 ∧ |(1:ℤ)*(-1)-1*1|=2) := by sorry

end OMA.S_mo_432995