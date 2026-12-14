import Mathlib

/-!
MathOverflow 225030. An affine atlas counterexample over the complex numbers.
Take S = P¹ × A¹, C the zero section, E trivial of rank two, F = O(1).
On either chart of C the map to the direct image first specializes the normal
variable to zero. A point of the projective bundle over C is a quotient row x.
The two rows x and y below are normalized in charts i and j respectively.

We use Cartier data directly. On a change of normalized rows x' = a x,
y' = b y, local section coordinates of the two hyperplane bundles transform
by a and b. These are regular units on the overlap: the old pivot read in
the new row gives the multiplier and the new pivot in the old row its inverse.
For a divisor with equations f, the basis of O(div f) is 1/f, hence section
coordinates transform by f'/f. We check the equation identities over arbitrary
rings, including the zero loci, and nonvanishing in each affine coordinate ring.
An isomorphism in these frames is multiplication on each affine plane by
a polynomial unit intertwining the transitions. Even compatibility just at
complex points will be impossible for the proposed identification.
-/
namespace OMA.S_mo_225030
open Polynomial
noncomputable section

variable {R : Type} [CommRing R]

def row (i : Bool) (t : R) (k : Bool) : R := if k = i then 1 else t

def q (y v : Bool → R) : R := y false * v false + y true * v true

def directImage (y : Bool → R) (v : Bool → R[X]) : R :=
  q y (fun k => (v k).eval 0)

def detRow (x y : Bool → R) : R := x false * y true - x true * y false

/-- Changes of the two normalized representatives in the product atlas. -/
def change (x x' : Bool → R) (a : Rˣ) : Prop := ∀ k, x' k = (a : R) * x k

abbrev Plane := ℂ[X][X]

/-- The coordinate multiplier from a chart to another for a line bundle. -/
abbrev Transition := ℂˣ → ℂˣ → ℂ

def first : Transition := fun a _ => a
def second : Transition := fun _ b => b
def tensor (L M : Transition) : Transition := fun a b => L a b * M a b

/-- In homogeneous frames the multiplier of the Cartier line is characterized
by transporting the canonical section. The identity is imposed without
dividing by its equation, so it holds on the divisor as well. -/
def associated (f : (Bool → ℂ) → (Bool → ℂ) → ℂ) (L : Transition) : Prop :=
  ∀ (x y : Bool → ℂ) (a b : ℂˣ),
    f (fun k => (a : ℂ) * x k) (fun k => (b : ℂ) * y k) = L a b * f x y

def compatible (L M : Transition) : Prop :=
  ∃ u : Bool → Bool → Planeˣ,
    ∀ (i j i' j' : Bool) (s t s' t' : ℂ) (a b : ℂˣ),
      change (row i s) (row i' s') a → change (row j t) (row j' t') b →
      (((u i' j' : Plane).eval (C s')).eval t') * L a b =
        M a b * (((u i j : Plane).eval (C s)).eval t)

/-- The graph quotient gives D a point, not the trivial divisor class. -/
theorem main :
    (∀ (R : Type) [CommRing R] (j : Bool) (t : R),
      Function.Surjective (directImage (row j t)) ∧
      ∀ (i : Bool) (s : R),
        (detRow (row i s) (row j t) = 0 ↔
          ∃ c : R, ∀ v : Bool → R, q (row i s) v = c * q (row j t) v) ∧
        (detRow (row i s) (row j t) = 0 ↔
          ∃ c : Rˣ, change (row j t) (row i s) c)) ∧
    (∀ (R : Type) [CommRing R] (x x' y y' : Bool → R) (a b : Rˣ),
      change x x' a → change y y' b →
      (∀ v, directImage y' v = (b : R) * directImage y v) ∧
      x' true = (a : R) * x true ∧ y' true = (b : R) * y true ∧
      detRow x' y' = (a : R) * (b : R) * detRow x y) ∧
    (∀ i j : Bool, (row i (X : Plane) true ≠ 0) ∧
      (row j (C (X : ℂ[X]) : Plane) true ≠ 0) ∧
      detRow (row i (X : Plane)) (row j (C (X : ℂ[X]))) ≠ 0) ∧
    (∀ (R : Type) [CommRing R] (i k : Bool) (s t : R) (a : Rˣ),
      change (row i s) (row k t) a ↔
        row k t i = (a : R) ∧ row i s k = (↑a⁻¹ : R) ∧ (i = k → s = t)) ∧
    (∀ (R : Type) [CommRing R] (x : Bool → R),
      detRow x (row false 0) = -x true) ∧
    (∀ (R : Type) [CommRing R] (y : Bool → R) (v w : Bool → R[X]) (p : R[X]),
      directImage y (v + w) = directImage y v + directImage y w ∧
      directImage y (fun k => p * v k) = p.eval 0 * directImage y v) ∧
    (∀ L, (associated detRow L ↔ L = tensor first second) ∧
      (associated (fun x _ => x true) L ↔ L = first) ∧
      (associated (fun _ y => y true) L ↔ L = second)) ∧
    ¬ compatible (tensor first second) first ∧
    ¬ compatible second (fun _ _ => 1) := by sorry

end
end OMA.S_mo_225030
