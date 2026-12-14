import Mathlib

/-!
# Morphism of varieties defined by the greatest common divisor

Source: https://mathoverflow.net/questions/300211
Asker: Vincenzo Zaccaro
Credit: @evnsnclr

The question explicitly asks why the map h in the proof of Hoyt's Lemma 2
is a morphism. On the locus U of projective tuples of forms whose gcd has
degree d, h pairs the input with the projective tuple of its gcd cofactors.

The question gives the Chow-variety application over ℂ. The displayed lemma
uses the base field of Hoyt's varieties, an algebraically closed field.
https://doi.org/10.2307/2373192

The opening sentence of the lemma gives t forms in a set of indeterminates
and the projective point with homogeneous coordinates given by their
coefficients. We use a finite set of indeterminates and one shared
projective scaling for the entire tuple. The requirement that at least
one form be nonzero is built into projectivization. As in condition (i),
a zero input component has zero cofactor. In particular, a slot of degree
dᵢ < d has no cofactor monomials. The gcd is specified by divisibility,
and the equality Aᵢ = a Bᵢ G from (iii) absorbs the common scalar a into G.

The last sentence of the first image describes coordinate ratios locally.
We express the projective morphism condition by local homogeneous
coordinate formulas of a common degree, on relative principal opens of U.
The first projection of h is the identity, so the formulas describe its
second projection.

Controls used exact rational arithmetic on four binary-form examples
with gcd degrees 0, 1 and 2. In each example the kernel of the linear
equations AᵢBⱼ = AⱼBᵢ agreed projectively with the tuple obtained by
division by the known gcd, both before and after scaling the inputs by
−3. The examples included unequal input degrees and zero components,
including a component whose prescribed degree is below the gcd degree.

Not stated here: the open and closed conditions and the resulting geometry
of U, which are separate questions. The subsequent maps h′ and g belong
to the lemma's application of h.
-/

namespace OMA.S_mo_300211

abbrev TupleCoordinate (σ : Type*) {t : ℕ} (degrees : Fin t → ℕ) (d : ℕ) :=
  Σ i : Fin t, {e : σ →₀ ℕ // e.degree + d = degrees i}

abbrev CoordinateSpace (K : Type*) [Field K] (ι : Type*) :=
  Projectivization K (ι →₀ K)

noncomputable def tupleForm {K σ : Type*} [Field K] {t d : ℕ}
    {degrees : Fin t → ℕ} (a : TupleCoordinate σ degrees d →₀ K) (i : Fin t) :
    MvPolynomial σ K :=
  a.sum fun e c => if e.1 = i then MvPolynomial.monomial e.2.val c else 0

def IsGCDOfDegree {K σ : Type*} [Field K] {t : ℕ}
    (A : Fin t → MvPolynomial σ K) (d : ℕ) (G : MvPolynomial σ K) : Prop :=
  G ≠ 0 ∧ G.totalDegree = d ∧
    (∀ i, G ∣ A i) ∧
    ∀ D : MvPolynomial σ K, (∀ i, D ∣ A i) → D ∣ G

def GCDStratum (K σ : Type*) [Field K] {t : ℕ} (degrees : Fin t → ℕ) (d : ℕ) :
    Set (CoordinateSpace K (TupleCoordinate σ degrees 0)) :=
  {x | ∃ G, IsGCDOfDegree (tupleForm x.rep) d G}

def IsProjectiveMorphism {K ι κ : Type*} [Field K]
    {U : Set (CoordinateSpace K ι)} (f : U → CoordinateSpace K κ) : Prop :=
  ∀ x : U, ∃ (m : ℕ) (F : κ → MvPolynomial ι K) (j : κ),
    (∀ k, (F k).IsHomogeneous m) ∧
    MvPolynomial.eval (↑x.val.rep) (F j) ≠ 0 ∧
    ∀ y : U, MvPolynomial.eval (↑y.val.rep) (F j) ≠ 0 →
      ∃ c : Kˣ, ∀ k, MvPolynomial.eval (↑y.val.rep) (F k) = (c : K) * (f y).rep k

theorem main :
    ∀ (K σ : Type*) [Field K] [IsAlgClosed K] [Fintype σ]
      (t : ℕ) (degrees : Fin t → ℕ) (d : ℕ),
      let U := GCDStratum K σ degrees d
      ∃ h : U → U × CoordinateSpace K (TupleCoordinate σ degrees d),
        IsProjectiveMorphism (fun x => (h x).2) ∧
        ∀ x : U, (h x).1 = x ∧
          ∃ G, IsGCDOfDegree (tupleForm x.val.rep) d G ∧
            ∀ i, tupleForm x.val.rep i = tupleForm (h x).2.rep i * G := by
  sorry

end OMA.S_mo_300211
