import Mathlib

/-!
# A polynomial realization of hyperelliptic descent

Source: https://mathoverflow.net/questions/356010.
Bhargava's construction is in Sections 2 and 3.1 of
https://arxiv.org/abs/1308.0395. The branch-point value for the `x - θ`
convention is given in Bruin--Stoll, Section 2,
https://arxiv.org/abs/0803.2052.

The entries of the two forms come from one polynomial multiplication table.
Writing `a = θ - x` and `q(T) = (f(T) - f(x))/(T-x)`, its first entry is
`-q(θ)`, its first row away from the diagonal is `y a^j`, and its remaining
entries are powers of `a`. These are the entries from Section 2 in the
shifted power basis, before applying the two coefficient functionals. For
monic `f`, the shifted `ζ`-vectors in Section 2 differ from the shifted powers
by a triangular basis change with diagonal one and with zero constant
terms. It fixes the first vector of the multiplication table and applies
also at a branch point. The functionals in `polynomialPencil` use the
original coordinate after undoing the translation.

At a rational root the two components of the descent unit are
`(-f'(x), θ-x)` for the convention in the cited paper. In the convention
`x - θ`, both components and both forms are negated. In even degree the
projective descent class also identifies scalar multiples of the unit.
-/

open Module Polynomial
open scoped Matrix

namespace OMA.S_mo_356010

noncomputable section

variable {k : Type*} [Field k]

/-- A divided difference in two variables. The outer variable is the argument
of `f`, and the inner variable is the point of the curve. -/
def universalQuotient (f : k[X]) : (k[X])[X] :=
  f.map C /ₘ (X - C X)

def quotientAt (f : k[X]) (x : k) : k[X] :=
  f /ₘ (X - C x)

/-- The multiplication table with entries in the two-variable polynomial
ring over the fixed algebra `k[θ]`. The outer variable is `y`. -/
def table (f : k[X]) (m : ℕ) :
    Fin (m + 1) → Fin (m + 1) → ((AdjoinRoot f)[X])[X] :=
  let a : (AdjoinRoot f)[X] := C (AdjoinRoot.root f) - X
  let q : (AdjoinRoot f)[X] :=
    (universalQuotient f).eval₂ (Polynomial.mapRingHom (AdjoinRoot.of f))
      (C (AdjoinRoot.root f))
  Fin.cases
    (Fin.cases (C (-q)) (fun j => X * C (a ^ (j : ℕ))))
    (fun i => Fin.cases (X * C (a ^ (i : ℕ)))
      (fun j => C (a ^ ((i : ℕ) + (j : ℕ) + 1))))

/-- Specialize the polynomial entries at the affine point `(x,y)`. -/
def specialize {f : k[X]} (x y : k) (p : ((AdjoinRoot f)[X])[X]) :
    AdjoinRoot f :=
  (p.eval (C (AdjoinRoot.of f y))).eval (AdjoinRoot.of f x)

/-- Coefficients in the monic polynomial quotient. -/
def coeffFunctional {f : k[X]} (hf : f.Monic) (d : ℕ) : AdjoinRoot f →ₗ[k] k :=
  (Polynomial.lcoeff k d).comp (AdjoinRoot.modByMonicHom hf)

/-- Write a bivariate polynomial with algebra coefficients in scalar coordinates. -/
def scalarPolynomial {f : k[X]} (ℓ : AdjoinRoot f →ₗ[k] k)
    (p : ((AdjoinRoot f)[X])[X]) : (k[X])[X] :=
  p.sum fun i a => monomial i (a.sum fun j v => monomial j (ℓ v))

/-- The two symmetric forms, with scalar polynomial entries in `x` and `y`.
The second coordinate uses the next-to-last vector in the `ζ`-basis. -/
def polynomialPencil {f : k[X]} (hf : f.Monic) (m : ℕ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ((k[X])[X]) ×
      Matrix (Fin (m + 1)) (Fin (m + 1)) ((k[X])[X]) :=
  let ℓA := coeffFunctional hf m
  let ℓB := coeffFunctional hf (m-1) - f.coeff m • ℓA
  (Matrix.of fun i j => scalarPolynomial ℓA (table f m i j),
    Matrix.of fun i j => scalarPolynomial ℓB (table f m i j))

/-- The square-class representative, with the convention `θ - x` used by
Bhargava. At a simple root the correction is supported on the linear factor. -/
def descentUnit (f : k[X]) (x y : k) : AdjoinRoot f := by
  classical
  exact AdjoinRoot.root f - AdjoinRoot.of f x -
    if y = 0 then AdjoinRoot.mk f (quotientAt f x) else 0

/-- The standard power basis in the monic quotient. -/
def powerCoordinates (f : k[X]) (hf : f.Monic) (m : ℕ)
    (hd : f.natDegree = m + 1) : Basis (Fin (m + 1)) k (AdjoinRoot f) :=
  (AdjoinRoot.powerBasis' hf).basis.reindex (finCongr hd)

abbrev Pencil (k : Type*) (m : ℕ) :=
  Matrix (Fin (m + 1)) (Fin (m + 1)) k × Matrix (Fin (m + 1)) (Fin (m + 1)) k

/-- The matrix of the pairing obtained by multiplying in the quotient ring
and extracting the highest power-basis coefficient. -/
def gram {f : k[X]} (hf : f.Monic) {m : ℕ} (r : AdjoinRoot f)
    (v : Basis (Fin (m + 1)) k (AdjoinRoot f)) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) k :=
  Matrix.of fun i j => coeffFunctional hf m (r * v i * v j)

/-- The two forms attached to a unit and a basis in the monic case of
Bhargava's orbit parametrization. -/
def modelPencil {f : k[X]} (hf : f.Monic) {m : ℕ} (u : (AdjoinRoot f)ˣ)
    (v : Basis (Fin (m + 1)) k (AdjoinRoot f)) : Pencil k m :=
  (gram hf (↑u⁻¹) v, gram hf (AdjoinRoot.root f * ↑u⁻¹) v)

/-- A presentation of a normalized pencil by a unit of square norm. -/
def Represents {f : k[X]} (hf : f.Monic) {m : ℕ} (hd : f.natDegree = m + 1)
    (P : Pencil k m) (u : (AdjoinRoot f)ˣ) : Prop :=
  ∃ v : Basis (Fin (m + 1)) k (AdjoinRoot f),
    (powerCoordinates f hf m hd).det v ^ 2 = Algebra.norm k (u : AdjoinRoot f) ∧
    P = modelPencil hf u v

/-- Congruence of both forms by a change of coordinates of determinant ±1. -/
def PencilCongruent {m : ℕ} (P Q : Pencil k m) : Prop :=
  ∃ S : Matrix (Fin (m + 1)) (Fin (m + 1)) k, S.det ^ 2 = 1 ∧
    Q.1 = S.transpose * P.1 * S ∧ Q.2 = S.transpose * P.2 * S

/-- The determinant of the pencil dehomogenized in the second variable. -/
def pencilDeterminant {m : ℕ} (P : Pencil k m) : k[X] :=
  ((X : k[X]) • P.1.map C - P.2.map C).det

/-- The algebraic fibre of symmetric pencils with the prescribed binary
invariant, normalized by the determinant of the standard coefficient pairing. -/
def InvariantFiber {f : k[X]} (hf : f.Monic) {m : ℕ} (hd : f.natDegree = m + 1)
    (P : Pencil k m) : Prop :=
  P.1.IsSymm ∧ P.2.IsSymm ∧ (gram hf 1 (powerCoordinates f hf m hd)).det ≠ 0 ∧
    pencilDeterminant P = C (gram hf 1 (powerCoordinates f hf m hd)).det * f

def evalPencil {m : ℕ}
    (P : Matrix (Fin (m + 1)) (Fin (m + 1)) ((k[X])[X]) ×
      Matrix (Fin (m + 1)) (Fin (m + 1)) ((k[X])[X])) (x y : k) : Pencil k m :=
  (P.1.map fun p => (p.eval (C y)).eval x, P.2.map fun p => (p.eval (C y)).eval x)

def negPencil {m : ℕ} (P : Pencil k m) : Pencil k m := (-P.1, -P.2)

/-- The scalars map to units of the monic quotient algebra. -/
def scalarUnit (f : k[X]) : kˣ →* (AdjoinRoot f)ˣ :=
  Units.map (AdjoinRoot.of f).toMonoidHom

def squareUnits (f : k[X]) : Subgroup (AdjoinRoot f)ˣ :=
  (powMonoidHom 2).range

def projectiveUnits (f : k[X]) : Subgroup (AdjoinRoot f)ˣ :=
  ((scalarUnit f).comp (MonoidHom.fst kˣ (AdjoinRoot f)ˣ) *
    (powMonoidHom 2).comp (MonoidHom.snd kˣ (AdjoinRoot f)ˣ)).range

def squareClass {f : k[X]} (u : (AdjoinRoot f)ˣ) : (AdjoinRoot f)ˣ ⧸ squareUnits f :=
  QuotientGroup.mk u

def projectiveClass {f : k[X]} (u : (AdjoinRoot f)ˣ) :
    (AdjoinRoot f)ˣ ⧸ projectiveUnits f :=
  QuotientGroup.mk u

/-- An orbit containing a normalized presentation recovers a square class.
Independence of the presentation and of the orbit representative is part of
the theorem. -/
def OrbitRecovers {f : k[X]} (hf : f.Monic) {m : ℕ} (hd : f.natDegree = m + 1)
    (P : Pencil k m) (c : (AdjoinRoot f)ˣ ⧸ squareUnits f) : Prop :=
  ∃ Q : Pencil k m, PencilCongruent P Q ∧
    ∃ u : (AdjoinRoot f)ˣ, Represents hf hd Q u ∧ squareClass u = c

/-- A polynomial pencil realizes the Cassels map on the entire affine curve.
The original pencil uses the sign convention of Bhargava. In even degree it
has the same projective descent class as its negative. -/
theorem main :
    ∀ [CharZero k], ∀ (f : k[X]) (hf : f.Monic) (hs : f.Separable)
      (m : ℕ) (hd : f.natDegree = m + 1) (hm : 3 ≤ m),
    (∀ P : Pencil k m, ∀ u : (AdjoinRoot f)ˣ, Represents hf hd P u →
      InvariantFiber hf hd P ∧ ∀ c, OrbitRecovers hf hd P c ↔ c = squareClass u) ∧
    (∀ u v : (AdjoinRoot f)ˣ, projectiveClass u = projectiveClass v ↔
      ∃ a : kˣ, ∃ t : (AdjoinRoot f)ˣ, v = scalarUnit f a * t ^ 2 * u) ∧
    (Even (m + 1) → ∀ (a : kˣ) (u : (AdjoinRoot f)ˣ),
      (∃ z : k, Algebra.norm k (u : AdjoinRoot f) = z ^ 2) ↔
      ∃ z : k, Algebra.norm k ((scalarUnit f a * u : (AdjoinRoot f)ˣ) : AdjoinRoot f) =
        z ^ 2) ∧
    ∀ (x y : k), y ^ 2 = f.eval x →
    let P := evalPencil (polynomialPencil hf m) x y
    ∃ u : (AdjoinRoot f)ˣ,
      InvariantFiber hf hd (negPencil P) ∧ OrbitRecovers hf hd (negPencil P) (squareClass u) ∧
      (∀ c, OrbitRecovers hf hd (negPencil P) c → c = squareClass u) ∧
      (y ≠ 0 → (u : AdjoinRoot f) = AdjoinRoot.of f x - AdjoinRoot.root f) ∧
      (y = 0 → ∃ e : AdjoinRoot f ≃ₐ[k] k × AdjoinRoot (quotientAt f x),
        e (AdjoinRoot.root f) = (x, AdjoinRoot.root (quotientAt f x)) ∧
        e u = (f.derivative.eval x,
          AdjoinRoot.of (quotientAt f x) x - AdjoinRoot.root (quotientAt f x))) ∧
      (Even (m + 1) → InvariantFiber hf hd P ∧
        ∃ v : (AdjoinRoot f)ˣ, OrbitRecovers hf hd P (squareClass v) ∧
          (∀ c, OrbitRecovers hf hd P c → c = squareClass v) ∧
          projectiveClass v = projectiveClass u) := by
  sorry

end

end OMA.S_mo_356010
