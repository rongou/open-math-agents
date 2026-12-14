import Mathlib

/-!
# A two-component Springer fibre in exceptional type
Source: https://mathoverflow.net/questions/446398

Use the split octonion model of the complex G₂ flag variety. A point is
a line in a null two-plane of imaginary octonions. We work on its frame
space, with the first vector spanning the line. The geometric equations
are over ℂ. The question asks for an example where the ring can reasonably
be calculated. We give a full atlas and the exact gluing, including topology.
The example is the short-root orbit (tilde A₁). A subregular centralizer
in type G₂ has dimension rank + 2 = 4. Here six independent directions
are exhibited, and the nilpotence index is three.

Write F = P(O ⊕ O(-1)) over the projective line, with P parametrizing
lines. The atlas below is the union in F ×_{P¹} F of the following loci:
* l = 0: the first F with the second coordinate fixed at the O section,
* a = 0: the second F with the first coordinate fixed at the O(-1) section.
Thus this is a two-component analogue of a two-block fibre. Both surfaces
are Hirzebruch surfaces F₁, glued along opposite sections. The two loci
are intrinsically distinguished by the plane being killed and the line
lying in the lower transverse plane. Changing the representative of the
base rescales both tautological coordinates as recorded in transition.

Here is how the geometry gives the integral ring by standard topology.
The projective bundle formula on either surface gives t² = 0 and x² = tx,
where t is the base hyperplane class and x is the dual tautological class.
On the common section x restricts to t on the first surface and to zero
on the second. Take u = t - x on the first surface and v = x on the
second, extending each by zero. Section inclusions are cofibrations and
restriction onto the section is surjective in all degrees by pullback
from the base. Mayer-Vietoris therefore identifies cohomology with the
fibre product. The last conjunct computes that fibre product over ℤ.
The projective bundle and Mayer-Vietoris theorems are used in this
explanation only. The formal geometric answer is independent of them.
-/
namespace OMA.S_mo_446398
noncomputable section

/-- Coordinates of the Zorn matrix with diagonal t, -t. -/
structure V where
  t : ℂ
  a : ℂ
  b : ℂ
  c : ℂ
  d : ℂ
  e : ℂ
  f : ℂ

def zeroV : V := ⟨0,0,0,0,0,0,0⟩

def sm (k : ℂ) (x : V) : V :=
  ⟨k*x.t,k*x.a,k*x.b,k*x.c,k*x.d,k*x.e,k*x.f⟩

def sqZero (x : V) : Prop := x.t^2 + x.a*x.d + x.b*x.e + x.c*x.f = 0

/-- All eight entries of the Zorn product vanish. -/
def annihilate (x y : V) : Prop :=
  x.t*y.t + x.a*y.d + x.b*y.e + x.c*y.f = 0 ∧
  x.t*y.t + x.d*y.a + x.e*y.b + x.f*y.c = 0 ∧
  x.t*y.a - y.t*x.a - (x.e*y.f - x.f*y.e) = 0 ∧
  x.t*y.b - y.t*x.b - (x.f*y.d - x.d*y.f) = 0 ∧
  x.t*y.c - y.t*x.c - (x.d*y.e - x.e*y.d) = 0 ∧
  y.t*x.d - x.t*y.d + (x.b*y.c - x.c*y.b) = 0 ∧
  y.t*x.e - x.t*y.e + (x.c*y.a - x.a*y.c) = 0 ∧
  y.t*x.f - x.t*y.f + (x.a*y.b - x.b*y.a) = 0

/-- Short-root derivation D of weight ε₁ for the diagonal SL₃ torus. -/
def D (x : V) : V := ⟨x.d,-2*x.t,0,0,0,x.c,-x.b⟩

def frame (x y : V) : Prop := x ≠ zeroV ∧ ∀ k : ℂ, y ≠ sm k x

/-- The Springer condition in an adapted basis of the null plane. -/
def springer (x y : V) : Prop :=
  frame x y ∧ sqZero x ∧ sqZero y ∧ annihilate x y ∧
  D x = zeroV ∧ ∃ k : ℂ, D y = sm k x

/-- For w = (m,n), use the ordered vectors p, v(w), u(w) in the
upper first, lower transverse and upper transverse coordinates respectively. -/
def vec (m n a r l : ℂ) : V := ⟨0,a,-l*n,l*m,0,r*m,r*n⟩

def nz (a b : ℂ) : Prop := a ≠ 0 ∨ b ≠ 0

def ruled (x y : V) (m n a r A h l : ℂ) : Prop :=
  nz m n ∧ x = vec m n a r 0 ∧ y = vec m n A h l ∧
  nz (a*h-r*A) (r*l)


def lin (s t : ℂ) (x y : V) : V :=
  ⟨s*x.t+t*y.t,s*x.a+t*y.a,s*x.b+t*y.b,s*x.c+t*y.c,
   s*x.d+t*y.d,s*x.e+t*y.e,s*x.f+t*y.f⟩

def line (x : V) : Set V := {z | ∃ s, z = sm s x}
def plane (x y : V) : Set V := {z | ∃ s t, z = lin s t x y}

/-- The actual flag, forgetting the choice of adapted basis. -/
def fibre (L P : Set V) : Prop :=
  ∃ x y, springer x y ∧ L = line x ∧ P = plane x y

/-- Homogeneous coordinates over [m:n]. Each of [a:r] and [b:l] is
a point of the projectivization of O ⊕ O(-1), in the frame (m,n) of O(-1).
There are two branches: l = 0 and a = 0. -/
def atlas (m n a r b l : ℂ) : Prop :=
  nz m n ∧ nz a r ∧ nz b l ∧ (l = 0 ∨ a = 0)

def flag (m n a r b l : ℂ) : Set V × Set V :=
  (line (vec m n a r 0), plane (vec m n 0 1 0) (vec m n b 0 l))

def proportional (a r A R : ℂ) : Prop :=
  ∃ s : ℂ, s ≠ 0 ∧ A = s*a ∧ R = s*r

def transition (m n a r b l M N A R B K : ℂ) : Prop :=
  ∃ z : ℂ, z ≠ 0 ∧ M = z*m ∧ N = z*n ∧
    proportional a r A (R*z) ∧ proportional b l B (K*z)

open Filter Topology

def tends (x : ℕ → V) (v : V) : Prop :=
  Tendsto (fun i => (x i).t) atTop (𝓝 v.t) ∧
  Tendsto (fun i => (x i).a) atTop (𝓝 v.a) ∧
  Tendsto (fun i => (x i).b) atTop (𝓝 v.b) ∧
  Tendsto (fun i => (x i).c) atTop (𝓝 v.c) ∧
  Tendsto (fun i => (x i).d) atTop (𝓝 v.d) ∧
  Tendsto (fun i => (x i).e) atTop (𝓝 v.e) ∧
  Tendsto (fun i => (x i).f) atTop (𝓝 v.f)

/-- Quotient topology from the space of adapted frames. Openness of
a preimage in finite-dimensional coordinates is tested by sequences. -/
def frameOpen (U : Set (Set V × Set V)) : Prop :=
  ∀ x y, springer x y → (line x,plane x y) ∈ U →
    ∀ X Y, tends X x → tends Y y → (∀ᶠ i in atTop, springer (X i) (Y i)) →
    ∀ᶠ i in atTop, (line (X i),plane (X i) (Y i)) ∈ U

/-- The same test on the homogeneous coordinates of the two ruled surfaces. -/
def atlasOpen (U : Set (Set V × Set V)) : Prop :=
  ∀ m n a r b l, atlas m n a r b l → flag m n a r b l ∈ U →
    ∀ M N A R B K : ℕ → ℂ,
      Tendsto M atTop (𝓝 m) → Tendsto N atTop (𝓝 n) →
      Tendsto A atTop (𝓝 a) → Tendsto R atTop (𝓝 r) →
      Tendsto B atTop (𝓝 b) → Tendsto K atTop (𝓝 l) →
      (∀ᶠ i in atTop, atlas (M i) (N i) (A i) (R i) (B i) (K i)) →
      ∀ᶠ i in atTop, flag (M i) (N i) (A i) (R i) (B i) (K i) ∈ U

/-- Twice the scalar and imaginary parts of the octonion product. -/
def scalarPart (x y : V) : ℂ :=
  2*x.t*y.t + x.a*y.d + x.b*y.e + x.c*y.f + x.d*y.a + x.e*y.b + x.f*y.c

def crossPart (x y : V) : V :=
  ⟨x.a*y.d + x.b*y.e + x.c*y.f - (x.d*y.a + x.e*y.b + x.f*y.c),
   2*(x.t*y.a - y.t*x.a - (x.e*y.f - x.f*y.e)),
   2*(x.t*y.b - y.t*x.b - (x.f*y.d - x.d*y.f)),
   2*(x.t*y.c - y.t*x.c - (x.d*y.e - x.e*y.d)),
   2*(y.t*x.d - x.t*y.d + (x.b*y.c - x.c*y.b)),
   2*(y.t*x.e - x.t*y.e + (x.c*y.a - x.a*y.c)),
   2*(y.t*x.f - x.t*y.f + (x.a*y.b - x.b*y.a))⟩

/-- Lie algebra of G₂ in the octonion model. Extend by zero on scalars. -/
def derivation (T : V → V) : Prop :=
  (∀ s t x y, T (lin s t x y) = lin s t (T x) (T y)) ∧
  (∀ x y, scalarPart (T x) y + scalarPart x (T y) = 0) ∧
  (∀ x y, T (crossPart x y) = lin 1 1 (crossPart (T x) y) (crossPart x (T y)))

/-- A linear family in the centralizer. The first five parameters are
the stabilizer of the first basis vector in sl₃. -/
def central (p q r s u w : ℂ) (x : V) : V :=
  ⟨w*x.d,p*x.b+q*x.c-2*w*x.t,r*x.b+s*x.c,u*x.b-r*x.c,0,
   -p*x.d-r*x.e-u*x.f+w*x.c,-q*x.d-s*x.e+r*x.f-w*x.b⟩

def exceptionalExample : Prop :=
  derivation D ∧ (∀ x, D (D (D x)) = zeroV) ∧ (∃ x, D (D x) ≠ zeroV) ∧
  (∀ p q r s u w, derivation (central p q r s u w) ∧
    ∀ x, D (central p q r s u w x) = central p q r s u w (D x)) ∧
  (∀ p q r s u w, (∀ x, central p q r s u w x = zeroV) →
    p = 0 ∧ q = 0 ∧ r = 0 ∧ s = 0 ∧ u = 0 ∧ w = 0)

/-- Integral presentation in cohomological degree two for all three variables. -/
abbrev Poly := MvPolynomial (Fin 3) ℤ
def base : Poly := MvPolynomial.X 0
def u : Poly := MvPolynomial.X 1
def v : Poly := MvPolynomial.X 2

def surfaceA : Ideal Poly := Ideal.span {base^2, u^2-base*u, v}
def surfaceB : Ideal Poly := Ideal.span {base^2, v^2-base*v, u}
def sectionIdeal : Ideal Poly := Ideal.span {base^2, u, v}
def totalIdeal : Ideal Poly := Ideal.span {base^2, u^2-base*u, v^2-base*v, u*v}

/-- The map from the proposed presentation to the two projective bundle
rings is injective with image precisely the pairs agreeing on the section. -/
def gluing : Prop :=
  ∃ f : (Poly ⧸ totalIdeal) →+* ((Poly ⧸ surfaceA) × (Poly ⧸ surfaceB)),
    (∀ p, f (Ideal.Quotient.mk totalIdeal p) =
      (Ideal.Quotient.mk surfaceA p, Ideal.Quotient.mk surfaceB p)) ∧
    Function.Injective f ∧
    ∀ p q, (Ideal.Quotient.mk surfaceA p, Ideal.Quotient.mk surfaceB q) ∈ Set.range f ↔
      Ideal.Quotient.mk sectionIdeal p = Ideal.Quotient.mk sectionIdeal q

/-- Intrinsic incidence model of the Springer fibre: D preserves a line
and a plane containing it, and the octonion product vanishes on the plane. -/
def stableFlag (L P : Set V) : Prop :=
  (∃ x y, frame x y ∧ L = line x ∧ P = plane x y) ∧
  (∀ z ∈ P, ∀ w ∈ P, annihilate z w) ∧
  (∀ z ∈ L, D z ∈ L) ∧ (∀ z ∈ P, D z ∈ P)

def killed (P : Set V) : Prop := ∀ z ∈ P, D z = zeroV
def lowerLine (L : Set V) : Prop := ∀ z ∈ L, z.a = 0

/-- An explicit non-subregular example with two ruled surfaces, their
common section, the full coordinate identifications, the quotient topology
and the integral algebra for gluing the two projective bundle presentations. -/
theorem main :
    exceptionalExample ∧
    (∀ L P, stableFlag L P ↔ fibre L P) ∧
    (∀ L P, stableFlag L P ↔
      ∃ m n a r b l, atlas m n a r b l ∧ (L,P) = flag m n a r b l) ∧
    (∀ m n a r b l M N A R B K, atlas m n a r b l → atlas M N A R B K →
      (flag m n a r b l = flag M N A R B K ↔ transition m n a r b l M N A R B K)) ∧
    (∀ m n a r b l, atlas m n a r b l →
      (killed (flag m n a r b l).2 ↔ l = 0) ∧
      (lowerLine (flag m n a r b l).1 ↔ a = 0)) ∧
    (∀ L P, stableFlag L P ∧ killed P ∧ lowerLine L ↔
      ∃ m n, nz m n ∧ (L,P) = flag m n 0 1 1 0) ∧
    (∀ U, frameOpen U ↔ atlasOpen U) ∧ gluing := by sorry

end
end OMA.S_mo_446398
