import Mathlib.Algebra.Field.Defs

/-!
# Explicit Polynomial Invariants of Cubic Surfaces in Sylvester Standard Form

A generic quaternary cubic form $F(x, y, z, w)$ can be placed by a $\mathrm{GL}_4$-substitution
into Sylvester pentahedral standard form
$$F_a(x, y, z, w) = a_4 x^3 + a_3 y^3 + a_2 z^3 + a_1 w^3 - a_0 (x + y + z + w)^3$$
with five pentahedral coefficients $a = (a_0, a_1, a_2, a_3, a_4)$. In terms of the elementary
symmetric polynomials $\sigma_1, \sigma_2, \sigma_3, \sigma_4, \sigma_5$ of $(a_0, \dots, a_4)$
and the Vandermonde product $\Delta(a) = \prod_{0 \le i < j \le 4} (a_i - a_j)$, the six
Salmon--Clebsch generators of the ring of invariants of quaternary cubic forms are given
explicitly by
$$I_8 = \sigma_4^2 - 4\sigma_3\sigma_5, \quad I_{16} = \sigma_1\sigma_5^3, \quad
  I_{24} = \sigma_4\sigma_5^4, \quad I_{32} = \sigma_2\sigma_5^6, \quad
  I_{40} = \sigma_5^8, \quad I_{100} = \sigma_5^{18}\Delta(a).$$

We formalize:
1. The Sylvester standard form $F_a(x, y, z, w)$ and the exact realization of all four generating
   adjacent transpositions of $S_5$ on $a$ via explicit $\mathrm{GL}_4$-substitutions on $(x,y,z,w)$.
2. Exact weighted homogeneity of degrees $8, 16, 24, 32, 40, 100$ for $(I_8, \dots, I_{100})$.
3. Exact $S_5$-invariance of $(I_8, I_{16}, I_{24}, I_{32}, I_{40})$ and $I_{100}^2$, together with
   exact skew-invariance of $I_{100}$ under the generating transpositions of $S_5$.
4. Universal polynomial recovery of $(\sigma_1, \dots, \sigma_5)$ from $(I_8, \dots, I_{40})$ and
   exact bijectivity (algebraic independence) of the primary Salmon--Clebsch map on the
   non-degenerate locus $\sigma_5 \ne 0$ over any field of characteristic $\ne 2$.
5. Exact non-vanishing characterization of the skew invariant $I_{100}$ over any field (vanishing
   precisely on the degenerate locus $\sigma_5 = 0$ or the Eckardt/coincident-coefficient locus),
   together with explicit evaluations on the Clebsch diagonal surface $(1,1,1,1,1)$ and a generic
   Sylvester surface $(-2,-1,1,2,3)$.
-/

namespace OMA.S_mo_294393

/-- Five pentahedral coefficients $(a_0, a_1, a_2, a_3, a_4)$ of a cubic surface in
Sylvester standard form. -/
structure SylvesterCoeffs (R : Type) where
  a0 : R
  a1 : R
  a2 : R
  a3 : R
  a4 : R

/-- Scalar scaling of Sylvester coefficients. -/
def SylvesterCoeffs.smul {R : Type} [Mul R] (t : R) (a : SylvesterCoeffs R) :
    SylvesterCoeffs R :=
  ⟨t * a.a0, t * a.a1, t * a.a2, t * a.a3, t * a.a4⟩

/-- The four generating adjacent transpositions of $S_5$ acting on Sylvester coefficients. -/
def swap01 {R : Type} (a : SylvesterCoeffs R) : SylvesterCoeffs R :=
  ⟨a.a1, a.a0, a.a2, a.a3, a.a4⟩

def swap12 {R : Type} (a : SylvesterCoeffs R) : SylvesterCoeffs R :=
  ⟨a.a0, a.a2, a.a1, a.a3, a.a4⟩

def swap23 {R : Type} (a : SylvesterCoeffs R) : SylvesterCoeffs R :=
  ⟨a.a0, a.a1, a.a3, a.a2, a.a4⟩

def swap34 {R : Type} (a : SylvesterCoeffs R) : SylvesterCoeffs R :=
  ⟨a.a0, a.a1, a.a2, a.a4, a.a3⟩

/-- The quaternary cubic form in Sylvester standard form:
$F_a(x, y, z, w) = a_4 x^3 + a_3 y^3 + a_2 z^3 + a_1 w^3 - a_0 (x + y + z + w)^3$. -/
def sylvesterCubic {R : Type} [CommRing R] (a : SylvesterCoeffs R) (x y z w : R) : R :=
  a.a4 * x ^ 3 + a.a3 * y ^ 3 + a.a2 * z ^ 3 + a.a1 * w ^ 3 - a.a0 * (x + y + z + w) ^ 3

/-- Elementary symmetric polynomials $\sigma_1, \dots, \sigma_5$ of $(a_0, a_1, a_2, a_3, a_4)$. -/
def sigma1 {R : Type} [CommRing R] (a : SylvesterCoeffs R) : R :=
  a.a0 + a.a1 + a.a2 + a.a3 + a.a4

def sigma2 {R : Type} [CommRing R] (a : SylvesterCoeffs R) : R :=
  a.a0 * a.a1 + a.a0 * a.a2 + a.a0 * a.a3 + a.a0 * a.a4 +
  a.a1 * a.a2 + a.a1 * a.a3 + a.a1 * a.a4 +
  a.a2 * a.a3 + a.a2 * a.a4 + a.a3 * a.a4

def sigma3 {R : Type} [CommRing R] (a : SylvesterCoeffs R) : R :=
  a.a0 * a.a1 * a.a2 + a.a0 * a.a1 * a.a3 + a.a0 * a.a1 * a.a4 +
  a.a0 * a.a2 * a.a3 + a.a0 * a.a2 * a.a4 + a.a0 * a.a3 * a.a4 +
  a.a1 * a.a2 * a.a3 + a.a1 * a.a2 * a.a4 + a.a1 * a.a3 * a.a4 +
  a.a2 * a.a3 * a.a4

def sigma4 {R : Type} [CommRing R] (a : SylvesterCoeffs R) : R :=
  a.a1 * a.a2 * a.a3 * a.a4 + a.a0 * a.a2 * a.a3 * a.a4 +
  a.a0 * a.a1 * a.a3 * a.a4 + a.a0 * a.a1 * a.a2 * a.a4 +
  a.a0 * a.a1 * a.a2 * a.a3

def sigma5 {R : Type} [CommRing R] (a : SylvesterCoeffs R) : R :=
  a.a0 * a.a1 * a.a2 * a.a3 * a.a4

/-- Vandermonde alternating product $\Delta(a) = \prod_{0 \le i < j \le 4} (a_i - a_j)$. -/
def vandermonde5 {R : Type} [CommRing R] (a : SylvesterCoeffs R) : R :=
  (a.a0 - a.a1) * (a.a0 - a.a2) * (a.a0 - a.a3) * (a.a0 - a.a4) *
  (a.a1 - a.a2) * (a.a1 - a.a3) * (a.a1 - a.a4) *
  (a.a2 - a.a3) * (a.a2 - a.a4) * (a.a3 - a.a4)

/-- The five primary Salmon--Clebsch invariants as functions of $(\sigma_1, \dots, \sigma_5)$. -/
def salmonPrimary {R : Type} [CommRing R] (s1 s2 s3 s4 s5 : R) : R × R × R × R × R :=
  (s4 ^ 2 - 4 * s3 * s5, s1 * s5 ^ 3, s4 * s5 ^ 4, s2 * s5 ^ 6, s5 ^ 8)

/-- Explicit Salmon--Clebsch invariants $I_8, I_{16}, I_{24}, I_{32}, I_{40}, I_{100}$
of a cubic surface in Sylvester standard form. -/
def I8 {R : Type} [CommRing R] (a : SylvesterCoeffs R) : R :=
  sigma4 a ^ 2 - 4 * sigma3 a * sigma5 a

def I16 {R : Type} [CommRing R] (a : SylvesterCoeffs R) : R :=
  sigma1 a * sigma5 a ^ 3

def I24 {R : Type} [CommRing R] (a : SylvesterCoeffs R) : R :=
  sigma4 a * sigma5 a ^ 4

def I32 {R : Type} [CommRing R] (a : SylvesterCoeffs R) : R :=
  sigma2 a * sigma5 a ^ 6

def I40 {R : Type} [CommRing R] (a : SylvesterCoeffs R) : R :=
  sigma5 a ^ 8

def I100 {R : Type} [CommRing R] (a : SylvesterCoeffs R) : R :=
  sigma5 a ^ 18 * vandermonde5 a

/-- Invariance of the five primary invariants and skew-invariance of $I_{100}$ under a
coefficient transformation $\tau$. -/
def IsPrimaryInvariantSkew100 {R : Type} [CommRing R]
    (τ : SylvesterCoeffs R → SylvesterCoeffs R) : Prop :=
  ∀ a : SylvesterCoeffs R,
    I8 (τ a) = I8 a ∧
    I16 (τ a) = I16 a ∧
    I24 (τ a) = I24 a ∧
    I32 (τ a) = I32 a ∧
    I40 (τ a) = I40 a ∧
    I100 (τ a) = -I100 a ∧
    I100 (τ a) ^ 2 = I100 a ^ 2

/-- Pairwise distinctness of all five Sylvester coefficients. -/
def AllDistinct5 {R : Type} (a : SylvesterCoeffs R) : Prop :=
  a.a0 ≠ a.a1 ∧ a.a0 ≠ a.a2 ∧ a.a0 ≠ a.a3 ∧ a.a0 ≠ a.a4 ∧
  a.a1 ≠ a.a2 ∧ a.a1 ≠ a.a3 ∧ a.a1 ≠ a.a4 ∧
  a.a2 ≠ a.a3 ∧ a.a2 ≠ a.a4 ∧ a.a3 ≠ a.a4

/-- Complete algebraic theory of the explicit Salmon--Clebsch polynomial invariants
$(I_8, I_{16}, I_{24}, I_{32}, I_{40}, I_{100})$ of cubic surfaces in Sylvester standard form. -/
theorem main :
    -- (1) Explicit GL_4-substitutions on Sylvester standard form realize the S_5 generators.
    (∀ (R : Type) [CommRing R] (a : SylvesterCoeffs R) (x y z w : R),
      sylvesterCubic a x y z (-(x + y + z + w)) = sylvesterCubic (swap01 a) x y z w ∧
      sylvesterCubic a x y w z = sylvesterCubic (swap12 a) x y z w ∧
      sylvesterCubic a x z y w = sylvesterCubic (swap23 a) x y z w ∧
      sylvesterCubic a y x z w = sylvesterCubic (swap34 a) x y z w) ∧
    -- (2) Exact homogeneity of degrees 8, 16, 24, 32, 40, 100.
    (∀ (R : Type) [CommRing R] (t : R) (a : SylvesterCoeffs R),
      I8 (a.smul t) = t ^ 8 * I8 a ∧
      I16 (a.smul t) = t ^ 16 * I16 a ∧
      I24 (a.smul t) = t ^ 24 * I24 a ∧
      I32 (a.smul t) = t ^ 32 * I32 a ∧
      I40 (a.smul t) = t ^ 40 * I40 a ∧
      I100 (a.smul t) = t ^ 100 * I100 a) ∧
    -- (3) Exact S_5-invariance of I_8..I_40 and I_100^2, and skew-invariance of I_100.
    (∀ (R : Type) [CommRing R],
      IsPrimaryInvariantSkew100 (R := R) swap01 ∧
      IsPrimaryInvariantSkew100 (R := R) swap12 ∧
      IsPrimaryInvariantSkew100 (R := R) swap23 ∧
      IsPrimaryInvariantSkew100 (R := R) swap34) ∧
    -- (4) Universal recovery of sigma_1..sigma_5 and bijectivity (algebraic independence)
    -- of the primary Salmon--Clebsch map on sigma_5 != 0 over any field of char != 2.
    (∀ (R : Type) [CommRing R] (a : SylvesterCoeffs R),
      sigma5 a ^ 8 = I40 a ∧
      sigma1 a * sigma5 a ^ 3 = I16 a ∧
      sigma2 a * sigma5 a ^ 6 = I32 a ∧
      sigma4 a * sigma5 a ^ 4 = I24 a ∧
      4 * sigma3 a * sigma5 a ^ 9 = I24 a ^ 2 - I8 a * I40 a) ∧
    (∀ (K : Type) [Field K], (2 : K) ≠ 0 →
      ∀ (s v8 v16 v24 v32 : K), s ≠ 0 →
        ∃ q : K × K × K × K,
          salmonPrimary q.1 q.2.1 q.2.2.1 q.2.2.2 s = (v8, v16, v24, v32, s ^ 8) ∧
          ∀ q' : K × K × K × K,
            salmonPrimary q'.1 q'.2.1 q'.2.2.1 q'.2.2.2 s = (v8, v16, v24, v32, s ^ 8) →
              q' = q) ∧
    -- (5) Exact non-vanishing characterization of I_100 over any field, plus explicit
    -- evaluations on the Clebsch diagonal surface and a generic Sylvester surface.
    (∀ (K : Type) [Field K] (a : SylvesterCoeffs K),
      I100 a ≠ 0 ↔ sigma5 a ≠ 0 ∧ AllDistinct5 a) ∧
    (∀ (R : Type) [CommRing R],
      let clebsch : SylvesterCoeffs R := ⟨1, 1, 1, 1, 1⟩
      let generic : SylvesterCoeffs R := ⟨-2, -1, 1, 2, 3⟩
      I8 clebsch = -15 ∧ I16 clebsch = 5 ∧ I24 clebsch = 5 ∧
      I32 clebsch = 10 ∧ I40 clebsch = 1 ∧ I100 clebsch = 0 ∧
      I8 generic = 736 ∧ I40 generic = 12 ^ 8 ∧ I100 generic = 12 ^ 18 * 2880) := by
  sorry

end OMA.S_mo_294393
