import Mathlib.Algebra.Ring.Int.Defs

/-!
# MathOverflow 111708: Pointless Smooth Proper Z-Schemes of Low Dimension

Will Sawin asks for the smallest relative dimension d of a smooth proper nonempty
scheme X -> Spec Z without a Z-point (and notes that taking products with projective
space P^k_Z stabilizes any example to all dimensions >= d).

The problem notes the E_8 quadric in P^7_Z (relative dimension d = 6) and improves
the upper bound to d <= 5 via the E_7 quadric in P^6_Z, where the Gram matrix has
determinant 2 and the unique potential singular point over F_2 fails to lie on the
hypersurface. We also record the sharp d = 0 obstruction for smooth binary quadrics
in P^1_Z: any integral binary quadratic form with unimodular Hessian determinant
4ac - b^2 in {1, -1} must satisfy 4ac - b^2 = -1 and admits a nonzero Z-point.
-/

namespace OMA.S_mo_111708

/-- The E_7 root lattice quadratic form q_{E_7}(x) = (1/2) x^T A_{E_7} x in 7 variables,
defining the projective quadric hypersurface Q_{E_7} in P^6_Z of relative dimension 5. -/
def qE7 {R : Type} [CommRing R] (x : Fin 7 → R) : R :=
  x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3 + x 4 * x 4 + x 5 * x 5 + x 6 * x 6
    - x 0 * x 1 - x 1 * x 2 - x 2 * x 3 - x 3 * x 4 - x 4 * x 5 - x 2 * x 6

/-- The formal gradient (partial derivatives) of q_{E_7}, equal to A_{E_7} x. -/
def gradE7 {R : Type} [CommRing R] (x : Fin 7 → R) : Fin 7 → R
  | ⟨0, _⟩ => 2 * x 0 - x 1
  | ⟨1, _⟩ => -x 0 + 2 * x 1 - x 2
  | ⟨2, _⟩ => -x 1 + 2 * x 2 - x 3 - x 6
  | ⟨3, _⟩ => -x 2 + 2 * x 3 - x 4
  | ⟨4, _⟩ => -x 3 + 2 * x 4 - x 5
  | ⟨5, _⟩ => -x 4 + 2 * x 5
  | ⟨6, _⟩ => -x 2 + 2 * x 6

/-- The E_8 root lattice quadratic form q_{E_8}(x) = (1/2) x^T A_{E_8} x in 8 variables,
defining the projective quadric hypersurface Q_{E_8} in P^7_Z of relative dimension 6. -/
def qE8 {R : Type} [CommRing R] (x : Fin 8 → R) : R :=
  x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3 + x 4 * x 4 + x 5 * x 5 + x 6 * x 6 + x 7 * x 7
    - x 0 * x 1 - x 1 * x 2 - x 2 * x 3 - x 3 * x 4 - x 4 * x 5 - x 5 * x 6 - x 2 * x 7

/-- The formal gradient (partial derivatives) of q_{E_8}, equal to A_{E_8} x. -/
def gradE8 {R : Type} [CommRing R] (x : Fin 8 → R) : Fin 8 → R
  | ⟨0, _⟩ => 2 * x 0 - x 1
  | ⟨1, _⟩ => -x 0 + 2 * x 1 - x 2
  | ⟨2, _⟩ => -x 1 + 2 * x 2 - x 3 - x 7
  | ⟨3, _⟩ => -x 2 + 2 * x 3 - x 4
  | ⟨4, _⟩ => -x 3 + 2 * x 4 - x 5
  | ⟨5, _⟩ => -x 4 + 2 * x 5 - x 6
  | ⟨6, _⟩ => -x 5 + 2 * x 6
  | ⟨7, _⟩ => -x 2 + 2 * x 7

/-- A general binary quadratic form a x^2 + b x y + c y^2 defining a quadric in P^1_Z. -/
def qBin {R : Type} [CommRing R] (a b c x y : R) : R :=
  a * x * x + b * x * y + c * y * y

/--
Main theorem for MathOverflow 111708:
1. (Dimension d = 5, E_7 quadric Q_{E_7} in P^6_Z)
   (a) Smoothness over every integral domain (hence every field of every characteristic):
       q_{E_7}(x) = 0 and grad q_{E_7}(x) = 0 imply x = 0.
   (b) Characteristic-2 Jacobian kernel non-incidence: when 2 = 0 in R, the kernel of
       grad q_{E_7} is the line spanned by (0, 0, 0, 1, 0, 1, 1), on which q_{E_7}(x) = x_5^2.
   (c) Pointlessness over Z: q_{E_7}(x) = 0 over Z implies x = 0.
   (d) Geometric nonemptiness: Q_{E_7} has a point with x_0 = 1 over every ring with 2 = 0
       and over every ring with an element i satisfying i^2 + 1 = 0.
   (e) Stabilization to all dimensions d = 5 + k >= 5 via Q_{E_7} x P^k_Z: no Z-point,
       yet geometrically nonempty over every ring with i^2 + 1 = 0.
2. (Dimension d = 6, E_8 quadric Q_{E_8} in P^7_Z)
   (a) Unimodular smoothness over every commutative ring from the gradient alone.
   (b) Pointlessness over Z.
   (c) Geometric nonemptiness over every ring with 2 = 0 and every ring with i^2 + 1 = 0.
3. (Dimension d = 0 sharp obstruction for smooth binary quadrics in P^1_Z)
   Any integral binary quadratic form with unimodular Hessian determinant 4ac - b^2 in {1, -1}
   satisfies 4ac - b^2 = -1 and possesses a nonzero Z-point.
-/
theorem main :
    ((∀ (R : Type) [CommRing R] [NoZeroDivisors R] (x : Fin 7 → R),
        qE7 x = 0 → (∀ i, gradE7 x i = 0) → ∀ i, x i = 0) ∧
     (∀ (R : Type) [CommRing R], (2 : R) = 0 → ∀ (x : Fin 7 → R),
        ((∀ i, gradE7 x i = 0) ↔
          x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 4 = 0 ∧ x 3 = x 5 ∧ x 6 = x 5) ∧
        ((∀ i, gradE7 x i = 0) → qE7 x = x 5 * x 5)) ∧
     (∀ x : Fin 7 → Int, qE7 x = 0 → ∀ i, x i = 0) ∧
     ((∀ (R : Type) [CommRing R], (2 : R) = 0 → ∃ x : Fin 7 → R, x 0 = 1 ∧ qE7 x = 0) ∧
      (∀ (R : Type) [CommRing R] (i : R), i * i + 1 = 0 → ∃ x : Fin 7 → R, x 0 = 1 ∧ qE7 x = 0)) ∧
     (∀ k : Nat,
        (¬ ∃ (x : Fin 7 → Int) (y : Fin (k + 1) → Int),
            qE7 x = 0 ∧ (∃ i, x i ≠ 0) ∧ (∃ j, y j ≠ 0)) ∧
        (∀ (R : Type) [CommRing R] (i : R), i * i + 1 = 0 →
            ∃ (x : Fin 7 → R) (y : Fin (k + 1) → R), x 0 = 1 ∧ y 0 = 1 ∧ qE7 x = 0))) ∧
    ((∀ (R : Type) [CommRing R] (x : Fin 8 → R),
        (∀ i, gradE8 x i = 0) → ∀ i, x i = 0) ∧
     (∀ x : Fin 8 → Int, qE8 x = 0 → ∀ i, x i = 0) ∧
     ((∀ (R : Type) [CommRing R], (2 : R) = 0 → ∃ x : Fin 8 → R, x 0 = 1 ∧ qE8 x = 0) ∧
      (∀ (R : Type) [CommRing R] (i : R), i * i + 1 = 0 → ∃ x : Fin 8 → R, x 0 = 1 ∧ qE8 x = 0))) ∧
    (∀ a b c : Int, (4 * a * c - b * b = 1 ∨ 4 * a * c - b * b = -1) →
        4 * a * c - b * b = -1 ∧ ∃ x y : Int, (x ≠ 0 ∨ y ≠ 0) ∧ qBin a b c x y = 0) := by
  sorry

end OMA.S_mo_111708
