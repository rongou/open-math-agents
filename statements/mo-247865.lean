import Mathlib

namespace OMA.S_mo_247865

open AlgebraicGeometry CategoryTheory

universe u

section Suslin

variable (A : Type u) [CommRing A]

/-- Barycentric variables before imposing the simplex equation. -/
abbrev Bary (d : ℤ) := MvPolynomial (Fin (d.toNat + 1)) A

/-- The two variables for each multiplicative coordinate represent it and its inverse. -/
abbrev Ambient (s : ℕ) (d : ℤ) := MvPolynomial (Fin s × Bool) (Bary A d)

open MvPolynomial

/-- An elementary finite correspondence from Spec A times the d-simplex
to the s-fold torus, surviving the quotient by all basepoint insertions. -/
structure Generator (s : ℕ) (d : ℤ) where
  nonneg : 0 ≤ d
  prime : Ideal (Ambient A s d)
  isPrime : prime.IsPrime
  torus : ∀ j : Fin s, X (j, true) * X (j, false) - 1 ∈ prime
  dominant : Ideal.comap C prime ∈
    (Ideal.span ({(∑ j : Fin (d.toNat + 1), X j) - 1} : Set (Bary A d))).minimalPrimes
  finite : Module.Finite (Bary A d) (Ambient A s d ⧸ prime)
  reduced : ∀ j : Fin s, X (j, true) - 1 ∉ prime

/-- Integral Suslin chains. Negative dimensions have no generators. -/
abbrev Chains (s : ℕ) (d : ℤ) := Generator A s d →₀ ℤ

/-- Pullback of functions along the i-th face from dimension d to dimension e = d + 1.
The surviving coordinates retain their order. -/
noncomputable def faceRing (s : ℕ) (d e : ℤ) (i : Fin (e.toNat + 1)) :
    Ambient A s e →+* Ambient A s d :=
  MvPolynomial.map (eval₂Hom C fun j : Fin (e.toNat + 1) =>
    if j = i then 0 else
      X (Fin.ofNat (d.toNat + 1) (if j < i then j.val else j.val - 1)))

variable {A} {s : ℕ} {d e : ℤ}

/-- Length of a quotient of a local ring, for the finite lengths below. -/
noncomputable def quotientLength {R : Type u} [CommRing R] (J : Ideal R) : ℤ :=
  (Module.length R (R ⧸ J)).toNat

/-- Multiplicity at a generic point of a face section, computed by local length. -/
noncomputable def multiplicity (p : Generator A s d) (I : Ideal (Ambient A s d)) : ℤ :=
  letI := p.isPrime
  quotientLength (Ideal.map (algebraMap (Ambient A s d) (Localization.AtPrime p.prime)) I)

/-- Coefficient of p in the alternating face differential, used for e = d + 1.
The factor (-1)^s accounts for the shift by -s. -/
noncomputable def boundary (z : Chains A s e) (p : Generator A s d) : ℤ :=
  z.sum fun q a => a * ∑ i : Fin (e.toNat + 1),
    (-1 : ℤ) ^ (i.val + s) * multiplicity p (Ideal.map (faceRing A s d e i) q.prime)

/-- Restriction to an affine open along the ring map f, given coefficientwise. -/
noncomputable def restriction {B : Type u} [CommRing B] (f : A →+* B)
    (z : Chains A s d) (p : Generator B s d) : ℤ := by
  classical
  exact z.sum fun q a =>
    if Ideal.comap (MvPolynomial.map (MvPolynomial.map f)) p.prime = q.prime then a else 0

end Suslin

variable {X : Scheme.{u}} {U V : X.Opens}

/-- The affine basis of the small Zariski site of U. -/
abbrev Affines (U : X.Opens) := {W : X.Opens // W ≤ U ∧ IsAffineOpen W}

def inside (h : V ≤ U) (W : Affines V) : Affines U :=
  ⟨W.val, W.property.1.trans h, W.property.2⟩

abbrev Sections (W : Affines U) := ↥Γ(X, W.val)

noncomputable def restrictRing {W T : Affines U} (h : T ≤ W) :
    Sections W →+* Sections T :=
  (X.presheaf.map (homOfLE (show T.val ≤ W.val from h)).op).hom

/-- An augmented complex of presheaves, exact after sheafification. This is
the left side of a roof from the constant integers in cohomological degree r.
Term n is placed in cohomological degree r - n. -/
structure Resolution (U : X.Opens) where
  group : ℕ → Affines U → AddCommGrpCat.{u}
  res : ∀ (n : ℕ) {W T : Affines U}, T ≤ W → (group n W →+ group n T)
  res_id : ∀ n W (a : group n W), res n (le_refl W) a = a
  res_comp : ∀ n {W T S : Affines U} (h : T ≤ W) (k : S ≤ T) (a : group n W),
    res n k (res n h a) = res n (k.trans h) a
  diff : ∀ n W, group (n + 1) W →+ group n W
  natural_diff : ∀ n {W T : Affines U} (h : T ≤ W) (a : group (n + 1) W),
    res n h (diff n W a) = diff n T (res (n + 1) h a)
  square : ∀ n W (a : group (n + 2) W), diff n W (diff (n + 1) W a) = 0
  aug : ∀ W, group 0 W →+ ℤ
  natural_aug : ∀ {W T : Affines U} (h : T ≤ W) (a : group 0 W),
    aug T (res 0 h a) = aug W a
  aug_diff : ∀ W (a : group 1 W), aug W (diff 0 W a) = 0
  locally_onto : ∀ x : X, x ∈ U → ∀ m : ℤ, ∃ W : Affines U, x ∈ W.val ∧
    ∃ a : group 0 W, aug W a = m
  exact_aug : ∀ W (a : group 0 W), aug W a = 0 → ∀ x : X, x ∈ W.val →
    ∃ T : Affines U, ∃ h : T ≤ W, x ∈ T.val ∧ ∃ b : group 1 T, diff 0 T b = res 0 h a
  exact_diff : ∀ n W (a : group (n + 1) W), diff n W a = 0 → ∀ x : X, x ∈ W.val →
    ∃ T : Affines U, ∃ h : T ≤ W, x ∈ T.val ∧
      ∃ b : group (n + 2) T, diff (n + 1) T b = res (n + 1) h a

/-- A map of augmented resolutions on V to the restriction of E from U. -/
structure Refinement (h : V ≤ U) (F : Resolution V) (E : Resolution U) where
  app : ∀ n W, F.group n W →+ E.group n (inside h W)
  natural : ∀ n {W T : Affines V} (k : T ≤ W) (a : F.group n W),
    app n T (F.res n k a) = E.res n (show inside h T ≤ inside h W from k) (app n W a)
  chain : ∀ n W (a : F.group (n + 1) W),
    E.diff n (inside h W) (app (n + 1) W a) = app n W (F.diff n W a)
  augmented : ∀ W (a : F.group 0 W), E.aug (inside h W) (app 0 W a) = F.aug W a

/-- A graded morphism into the motivic complex, of degree minus t. -/
structure GradedMap (E : Resolution U) (r s t : ℕ) where
  app : ∀ n W, E.group n W →+ Chains (Sections W) s ((s : ℤ) + ↑(n + t) - r)
  natural : ∀ n {W T : Affines U} (h : T ≤ W) (a : E.group n W) p,
    app n T (E.res n h a) p = restriction (restrictRing h) (app n W a) p

/-- A representative of a class in H^r_Zar(U, ℤ(s)), as a roof
ℤ[-r] ← E → ℤ(s). The right arrow is a chain map. -/
structure MotivicRoof (U : X.Opens) (r s : ℕ) where
  E : Resolution U
  f : GradedMap E r s 0
  top : ∀ W (a : E.group 0 W) (p : Generator (Sections W) s ((s : ℤ) - r - 1)),
    boundary (f.app 0 W a) p = 0
  chain : ∀ n W (a : E.group (n + 1) W) p,
    boundary (f.app (n + 1) W a) p = f.app n W (E.diff n W a) p

/-- The restricted roof represents zero precisely when its right arrow
is null-homotopic after a refinement of its denominator. -/
def ZeroOn {r s : ℕ} (z : MotivicRoof U r s) (h : V ≤ U) : Prop :=
  ∃ (F : Resolution V) (g : Refinement h F z.E) (H : GradedMap F r s 1),
    (∀ W (a : F.group 0 W) p,
      z.f.app 0 (inside h W) (g.app 0 W a) p = boundary (H.app 0 W a) p) ∧
    (∀ n W (a : F.group (n + 1) W) p,
      z.f.app (n + 1) (inside h W) (g.app (n + 1) W a) p =
        boundary (H.app (n + 1) W a) p + H.app n W (F.diff n W a) p)

/-- The associated sheaf of abelian groups vanishes iff each section of
the presheaf becomes zero in a neighborhood of each point. -/
def MotivicSheafVanishes (X : Scheme.{u}) (r s : ℕ) : Prop :=
  ∀ (U : X.Opens) (z : MotivicRoof U r s) (x : X), x ∈ U →
    ∃ V : X.Opens, ∃ h : V ≤ U, x ∈ V ∧ ZeroOn z h

/--
MathOverflow 247865, user97464
https://mathoverflow.net/questions/247865

Does every integral motivic cohomology class of degree r and weight s on
an open U of X restrict to zero near each point of U when r > s ≥ 0?

* In ‘Let X be a smooth variety over a field’, variety means an integral
  separated scheme of finite type over the given field (Stacks, Tag 020C).
  Smoothness gives local finite type, so quasi-compactness supplies the
  rest of finite type. The field is arbitrary.
* In ‘if r > s ≥ 0’, both indices can be encoded by naturals, including
  weight zero. The condition imposes no upper bound on r.
* For ‘the sheaf associated to the presheaf on the Zariski site
  U ↦ H_M^r(U, ℤ(s))’, the site is the small Zariski site. Vanishing of
  the associated sheaf means that every presheaf section is locally zero.
  The open U is arbitrary. Its affine opens form a basis.

The notation H_M^r(U, ℤ(s)) uses the Zariski hypercohomology definition
in Mazza, Voevodsky and Weibel, Lecture Notes on Motivic Cohomology,
Definitions 2.12, 2.14, 3.1 and 3.4.
https://sites.math.rutgers.edu/~weibel/MVWnotes/xprova.pdf

In degree i the complex ℤ(s) has the integral Suslin chains of dimension
s - i for the s-fold smash power of the multiplicative group pointed at 1.
On affines the primes finite and dominant over a simplex component give
the elementary correspondences. The smash quotient removes generators
with any coordinate identically 1. A face is cut out by one barycentric
coordinate, a nonzerodivisor on a dominating integral correspondence.
Thus its multiplicities are the local lengths of the face section.
Restriction to an open retains the coefficients at the surviving primes.

Hypercohomology is Hom(ℤ[-r], ℤ(s)) in the derived category of sheaves.
MotivicRoof uses the calculus of fractions on complexes of presheaves
inverting maps that become quasi-isomorphisms on stalks. This gives the
same category by exact sheafification and the local isomorphism from
each presheaf to its sheafification. Good truncation of a denominator
above degree r gives precisely the augmented resolutions used here.
A class is zero on V iff its map to ℤ(s) becomes homotopic to zero after
precomposition with a local quasi-isomorphism on V. The composite
augmentation then makes the new denominator a refinement.

Numerical controls in Python checked the weight-zero alternating face
sums for dimensions 1 through 8 against 0,1,0,1,0,1,0,1. Over F₅ the
weight-one correspondence y² - (2 + t₁)y + 1 = 0 has double roots 4
and 1 on faces 0 and 1. Removing the basepoint and shifting gives
-2[4]. For (r,s) = (2,1) on the projective line over F₅, the units
description gives transition t. All 16 pairs of chart units gave
exponent 0, whereas t has exponent 1. On restriction to the two charts
the exponent pairs (0,1) and (-1,0) each gave difference 1, as required
for local triviality.
-/
theorem main : ∀ (k : Type u) [Field k] (X : Scheme.{u}) [IsIntegral X]
    (π : X ⟶ Spec (CommRingCat.of k)) [IsSeparated π] [QuasiCompact π] [Smooth π]
    (r s : ℕ), s < r → MotivicSheafVanishes X r s := by
  sorry

end OMA.S_mo_247865
