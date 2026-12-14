import Mathlib.Algebra.Ring.Int.Defs

namespace OMA.S_mo_180217

/-!
# MathOverflow 180217: Degree of an affine variety

Is there a definition of degree for affine varieties, and if an affine variety V has
dimension k, what upper and lower bounds govern the number of intersection points
with a general linear space of codimension k?

This formalization establishes:
1. Embedding-dependence (no intrinsic upper bound): for every d >= 1, the affine line
   A^1 admits a polynomial isomorphism t |-> (t, fallingPoly d t) onto the closed curve
   C_d = V(y - prod_{i=0}^{d-1} (x - i)) subset A^2, whose intersection with the line
   y = 0 consists of exactly d distinct integer points {(0,0), ..., (d-1, 0)}.
2. Sharp minimal-degree lower bound (Del Pezzo-Bertini): the affine rational normal
   curve nu_n(t) = (t, t^2, ..., t^n) subset A^n (dim k = 1, codim = n - 1) is
   affinely non-degenerate over Z for every n >= 1, and meets the explicit hyperplane
   defined by the coefficients of prod_{j=0}^{n-1} (t - j) in exactly n = (n - 1) + 1
   distinct points.
3. Escape-to-infinity and strict Bezout drop:
   - The plane hyperbola V(x * y - 1) subset A^2 (degree 2) meets the general line
     y = x in exactly 2 points, the horizontal line y = 1 in exactly 1 point (1 point
     escapes to infinity), and the asymptote y = 0 in 0 points over any ring with 1 != 0.
   - The affine twisted cubic V(y - x^2, z - x * y) subset A^3 (cut out by two quadrics,
     Bezout product 2 * 2 = 4) coincides with {(x, x^2, x^3)}, meets the plane
     z - 3 * y + 2 * x = 0 in exactly 3 < 4 points, while the homogenized quadrics
     Y * Z0 - X^2 = 0 and Z * Z0 - X * Y = 0 in P^3 contain the entire line
     {X = 0, Z0 = 0} at infinity (accounting for the missing degree 4 - 3 = 1).
-/

/-- Falling factorial polynomial prod_{i=0}^{d-1} (x - i) over a commutative ring R. -/
def fallingPoly {R : Type} [CommRing R] : Nat → R → R
  | 0, _ => 1
  | d + 1, x => fallingPoly d x * (x - (d : R))

/-- Closed affine curve C_d = V(y - fallingPoly d x) subset A^2. -/
def fallingCurve {R : Type} [CommRing R] (d : Nat) (p : R × R) : Prop :=
  p.2 = fallingPoly d p.1

/-- Polynomial embedding A^1 -> A^2 onto C_d. -/
def fallingEmbed {R : Type} [CommRing R] (d : Nat) (t : R) : R × R :=
  (t, fallingPoly d t)

/-- Affine rational normal curve nu_n : A^1 -> A^n, t |-> (t, t^2, ..., t^n). -/
def ratNormalEmbed {R : Type} [CommRing R] (n : Nat) (t : R) : Fin n → R :=
  fun i => t ^ (i.1 + 1)

/-- Evaluation of an affine linear form c0 + sum_{i=0}^{n-1} c_i * p_i at p in A^n. -/
def affineLinearEval {R : Type} [CommRing R] (n : Nat) (c0 : R) (c : Fin n → R)
    (p : Fin n → R) : R :=
  (List.finRange n).foldl (fun acc i => acc + c i * p i) c0

/-- Non-degeneracy of a subset V subset A^n: no nonzero affine linear form vanishes on V. -/
def IsAffineNonDegenerate {R : Type} [CommRing R] (n : Nat) (V : (Fin n → R) → Prop) : Prop :=
  ∀ (c0 : R) (c : Fin n → R),
    (∀ p : Fin n → R, V p → affineLinearEval n c0 c p = 0) →
    c0 = 0 ∧ ∀ i : Fin n, c i = 0

/-- Plane hyperbola V(x * y - 1) subset A^2. -/
def planeHyperbola {R : Type} [CommRing R] (p : R × R) : Prop :=
  p.1 * p.2 = 1

/-- Affine twisted cubic V(y - x^2, z - x * y) subset A^3 cut out by two quadrics. -/
def twistedCubicEqs {R : Type} [CommRing R] (p : R × R × R) : Prop :=
  p.2.1 = p.1 ^ 2 ∧ p.2.2 = p.1 * p.2.1

/-- First homogenized quadric Y * Z0 - X^2 = 0 in P^3 (coordinates (Z0, X, Y, Z)). -/
def homogQuadric1 {R : Type} [CommRing R] (q : R × R × R × R) : Prop :=
  q.2.2.1 * q.1 = q.2.1 ^ 2

/-- Second homogenized quadric Z * Z0 - X * Y = 0 in P^3 (coordinates (Z0, X, Y, Z)). -/
def homogQuadric2 {R : Type} [CommRing R] (q : R × R × R × R) : Prop :=
  q.2.2.2 * q.1 = q.2.1 * q.2.2.1

theorem main :
    -- Part 1: Embedding-dependence of affine degree via polynomial isomorphisms A^1 ~= C_d subset A^2
    (∀ (R : Type) [CommRing R] (d : Nat),
      (∀ t : R, fallingCurve d (fallingEmbed d t)) ∧
      (∀ t : R, (fallingEmbed d t).1 = t) ∧
      (∀ p : R × R, fallingCurve d p → fallingEmbed d p.1 = p)) ∧
    (∀ (d : Nat) (p : Int × Int),
      (fallingCurve d p ∧ p.2 = 0) ↔
      ∃ k : Nat, k < d ∧ p = ((k : Int), 0)) ∧
    -- Part 2: Sharp minimal-degree lower bound via affine rational normal curve nu_n(A^1) subset A^n
    (∀ (n : Nat), 1 ≤ n →
      IsAffineNonDegenerate n (fun p : Fin n → Int => ∃ t : Int, ratNormalEmbed n t = p) ∧
      (∃ (c0 : Int) (c : Fin n → Int),
        (c0 ≠ 0 ∨ ∃ i : Fin n, c i ≠ 0) ∧
        ∀ t : Int,
          affineLinearEval n c0 c (ratNormalEmbed n t) = 0 ↔
          ∃ k : Nat, k < n ∧ t = (k : Int))) ∧
    -- Part 3: Escape to infinity on the plane hyperbola V(x * y - 1) subset A^2
    (∀ (p : Int × Int),
      ((planeHyperbola p ∧ p.2 = p.1) ↔ (p = (1, 1) ∨ p = (-1, -1))) ∧
      ((planeHyperbola p ∧ p.2 = 1) ↔ p = (1, 1))) ∧
    (∀ (R : Type) [CommRing R], (1 : R) ≠ 0 →
      ∀ p : R × R, ¬ (planeHyperbola p ∧ p.2 = 0)) ∧
    -- Part 4: Strict Bezout drop on the twisted cubic V(y - x^2, z - x*y) subset A^3 (deg 3 < 2*2)
    (∀ (R : Type) [CommRing R] (p : R × R × R),
      twistedCubicEqs p ↔ p = (p.1, p.1 ^ 2, p.1 ^ 3)) ∧
    (∀ (p : Int × Int × Int),
      (twistedCubicEqs p ∧ p.2.2 - 3 * p.2.1 + 2 * p.1 = 0) ↔
      (p = (0, 0, 0) ∨ p = (1, 1, 1) ∨ p = (2, 4, 8))) ∧
    (∀ (R : Type) [CommRing R] (y z : R),
      homogQuadric1 (0, 0, y, z) ∧ homogQuadric2 (0, 0, y, z)) := by
  sorry

end OMA.S_mo_180217
