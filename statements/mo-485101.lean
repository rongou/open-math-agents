import Mathlib

namespace OMA.S_mo_485101

universe u

open scoped BigOperators

structure CDGA where
  carrier : Type u
  [ring : Ring carrier]
  [algebra : Algebra ℚ carrier]
  grade : ℕ → Submodule ℚ carrier
  directSum : DirectSum.IsInternal grade
  one_mem : (1 : carrier) ∈ grade 0
  mul_mem : ∀ {i j : ℕ} {a b : carrier},
    a ∈ grade i → b ∈ grade j → a * b ∈ grade (i + j)
  graded_comm : ∀ {i j : ℕ} {a b : carrier},
    a ∈ grade i → b ∈ grade j → a * b = (-1 : ℚ) ^ (i * j) • (b * a)
  d : carrier →ₗ[ℚ] carrier
  d_mem : ∀ {i : ℕ} {a : carrier}, a ∈ grade i → d a ∈ grade (i + 1)
  d_sq : ∀ a : carrier, d (d a) = 0
  leibniz : ∀ {i : ℕ} {a : carrier}, a ∈ grade i → ∀ b : carrier,
    d (a * b) = d a * b + (-1 : ℚ) ^ i • (a * d b)

instance (A : CDGA) : Ring A.carrier := A.ring
instance (A : CDGA) : Algebra ℚ A.carrier := A.algebra

def PreservesGrade {A B : CDGA} (f : A.carrier →ₐ[ℚ] B.carrier) : Prop :=
  ∀ (n : ℕ) (a : A.carrier), a ∈ A.grade n → f a ∈ B.grade n

structure Hom (A B : CDGA) where
  alg : A.carrier →ₐ[ℚ] B.carrier
  graded : PreservesGrade alg
  comm_d : ∀ a : A.carrier, alg (A.d a) = B.d (alg a)

def IsBoundary (A : CDGA) (n : ℕ) (x : A.carrier) : Prop :=
  x = 0 ∨ ∃ (m : ℕ) (y : A.carrier), m + 1 = n ∧ y ∈ A.grade m ∧ A.d y = x

def QuasiIso {A B : CDGA} (f : Hom A B) : Prop :=
  (∀ (n : ℕ) (a : A.carrier), a ∈ A.grade n → A.d a = 0 →
    IsBoundary B n (f.alg a) → IsBoundary A n a) ∧
  (∀ (n : ℕ) (b : B.carrier), b ∈ B.grade n → B.d b = 0 →
    ∃ a : A.carrier, a ∈ A.grade n ∧ A.d a = 0 ∧ IsBoundary B n (b - f.alg a))

def IsSullivanExtension {A S : CDGA.{u}} (i : Hom A S) : Prop :=
  ∃ (J : Type u) (precedes : J → J → Prop) (degree : J → ℕ) (v : J → S.carrier),
    IsWellOrder J precedes ∧
    (∀ j : J, v j ∈ S.grade (degree j)) ∧
    (∀ j : J, S.d (v j) ∈ Algebra.adjoin ℚ
      (Set.range i.alg ∪ {x | ∃ k : J, precedes k j ∧ v k = x})) ∧
    (∀ (C : CDGA.{u}) (g : A.carrier →ₐ[ℚ] C.carrier) (w : J → C.carrier),
      PreservesGrade g → (∀ j : J, w j ∈ C.grade (degree j)) →
      ∃! h : S.carrier →ₐ[ℚ] C.carrier,
        PreservesGrade h ∧ h.comp i.alg = g ∧ ∀ j : J, h (v j) = w j)

def HasModelRetraction {A B : CDGA.{u}} (f : Hom A B) : Prop :=
  ∃ (S : CDGA.{u}) (i : Hom A S) (p : Hom S B) (s : Hom S A),
    IsSullivanExtension i ∧ QuasiIso p ∧ p.alg.comp i.alg = f.alg ∧
      s.alg.comp i.alg = AlgHom.id ℚ A.carrier

/-- Coefficients of H in the form p(t) + q(t) dt, with dt on the right. -/
structure PathHomotopy {X Y : CDGA} (f g : X.carrier →ₐ[ℚ] Y.carrier) where
  p : X.carrier →ₗ[ℚ] (ℕ →₀ Y.carrier)
  q : X.carrier →ₗ[ℚ] (ℕ →₀ Y.carrier)
  p_grade : ∀ (i n : ℕ) (x : X.carrier), x ∈ X.grade i → p x n ∈ Y.grade i
  q_grade : ∀ (i n : ℕ) (x : X.carrier), x ∈ X.grade (i + 1) → q x n ∈ Y.grade i
  q_degree_zero : ∀ x : X.carrier, x ∈ X.grade 0 → q x = 0
  p_one : p 1 = Finsupp.single 0 1
  q_one : q 1 = 0
  p_mul : ∀ (i j n : ℕ) (x y : X.carrier), x ∈ X.grade i → y ∈ X.grade j →
    p (x * y) n = ∑ a ∈ Finset.range (n + 1), p x a * p y (n - a)
  q_mul : ∀ (i j n : ℕ) (x y : X.carrier), x ∈ X.grade i → y ∈ X.grade j →
    q (x * y) n = ∑ a ∈ Finset.range (n + 1),
      (p x a * q y (n - a) + (-1 : ℚ) ^ j • (q x a * p y (n - a)))
  p_d : ∀ (n : ℕ) (x : X.carrier), p (X.d x) n = Y.d (p x n)
  q_d : ∀ (i n : ℕ) (x : X.carrier), x ∈ X.grade i →
    q (X.d x) n = Y.d (q x n) + ((-1 : ℚ) ^ i * (n + 1 : ℚ)) • p x (n + 1)
  at_zero : ∀ x : X.carrier, p x 0 = f x
  at_one : ∀ x : X.carrier, (p x).sum (fun _ a => a) = g x

def HasPathRetraction {A B : CDGA} (f : Hom A B) : Prop :=
  ∃ r : Hom B A,
    Nonempty (PathHomotopy (r.alg.comp f.alg) (AlgHom.id ℚ A.carrier))

/--
https://mathoverflow.net/questions/485101, asked by hgnis kb.

A CDGA morphism admits a strict left inverse of its relative Sullivan
inclusion if and only if there is a CDGA map back from its target whose
composite with the original morphism is Sullivan-homotopic to the identity.

The cited paper uses rational commutative cochain algebras, represented
here with nonnegative cohomological degrees and differential of degree one.
The sentence about a retraction of the relative Sullivan model is expressed
by factoring through a free graded-commutative extension with well-ordered
generators whose differentials use earlier generators, followed by a
quasi-isomorphism. Freeness is expressed by the graded algebra universal
property, which uses only the underlying graded algebras of test CDGAs.
The sentence defining H into the tensor product with Λ(t,dt) gives the
polynomial coefficients p and q with t of degree zero, dt of degree one,
and evaluations at 0 and 1 killing dt. The sentence about r from B to A fixes
the use of the original source and target for this second condition.

Not stated here: the alternative request for a reference is bibliographic.

Sanity checks by hand. For an identity both retractions are identities,
with an empty generator set and a constant polynomial path. For the model
projection from ℚ[x] ⊗ Λ(y) to ℚ[x]/(x²), with x of degree two, y of degree
three, and dy = x², the cohomology is ℚ in degrees zero and two and vanishes
elsewhere. A monomial computation in degrees zero through twelve confirmed
that the projection takes a cohomology basis to a cohomology basis in each
degree. The projection has a relative model with empty generator set.
Any map back kills the class of x because its square is zero in the quotient
and x² is nonzero in the source algebra. A polynomial homotopy on x has
zero q part in degree one and constant p part by the coefficient equation
for d, so the two endpoint values on x must coincide.
-/
theorem main :
    ∀ {A B : CDGA.{u}} (f : Hom A B), HasModelRetraction f ↔ HasPathRetraction f := by
  sorry

end OMA.S_mo_485101
