import Mathlib

/-!
# Higher dimensional Berkovich spaces

Source: https://mathoverflow.net/questions/32930
Credit: @Eloitor

The visualization of the affine plane in https://mathoverflow.net/a/95665 is
Payne's inverse limit of extended tropicalizations. The finite polyhedral
pictures occur on the strata of each tropicalization. The question's analogy
with a tree does not require the entire plane to be one simplicial complex.

See S. Payne, *Analytification is the limit of all tropicalizations*,
Theorem 1.1, Proposition 2.2 and §5. We use the polynomial description of tropicalization
over a complete nonarchimedean field, allowing even a trivial absolute value.
See also J. and N. Giansiracusa, *The universal tropicalization and the
Berkovich analytification*, Theorems A and C (arXiv:1410.4348).
For the finite polyhedral description apply the Bieri–Groves theorem
(W. Gubler, *A guide to tropicalizations*, Theorem 3.3) to the intersection
of the embedded plane with each coordinate torus orbit.
-/

namespace OMA.S_mo_32930

universe u

variable (K : Type u) [NormedField K]

abbrev PlaneRing := MvPolynomial (Fin 2) K

/-- All multiplicative seminorms on K[X,Y] extending the given absolute value.
There is no unit-disc bound on either variable in affine space. -/
structure BerkovichPlane where
  seminorm : MulRingSeminorm (PlaneRing K)
  extends_norm : ∀ a : K, seminorm (MvPolynomial.C a) = ‖a‖

/-- The topology of pointwise convergence on polynomials. -/
noncomputable instance : TopologicalSpace (BerkovichPlane K) :=
  TopologicalSpace.induced
    (fun x : BerkovichPlane K => fun f : PlaneRing K => x.seminorm f) inferInstance

/-- A closed embedding of the plane into affine m-space, given contravariantly
by a surjection from the polynomial algebra on m generators. -/
structure AffineEmbedding where
  m : ℕ
  coord : Fin m → PlaneRing K
  generates : Function.Surjective (MvPolynomial.aeval (R := K) coord)

variable {K}

/-- Multiplicative tropical coordinates use exp(-v), so that infinity becomes
zero. This is the weight of the term with exponent vector d. -/
noncomputable def termWeight {m : ℕ} (p : MvPolynomial (Fin m) K)
    (t : Fin m → ℝ) (d : Fin m →₀ ℕ) : ℝ :=
  ‖MvPolynomial.coeff d p‖ * ∏ i, t i ^ d i

/-- For every polynomial relation among the embedding coordinates, no term
has strictly larger weight than all others unless its weight is zero.
In particular a relation all of whose terms vanish is allowed. -/
def tropicalization (e : AffineEmbedding K) : Set (Fin e.m → ℝ) :=
  {t | (∀ i, 0 ≤ t i) ∧
    ∀ p : MvPolynomial (Fin e.m) K, MvPolynomial.aeval e.coord p = 0 →
      ∀ d ∈ p.support, 0 < termWeight p t d →
        ∃ d' ∈ p.support, d' ≠ d ∧ termWeight p t d ≤ termWeight p t d'}

/-- The inverse limit, with the subspace topology from the product.
Each equivariant transition between affine spaces has coordinates given by
scalar multiples of monomials. This includes the coordinate projections. -/
def tropicalLimit (K : Type u) [NormedField K] :
    Set ((e : AffineEmbedding K) → Fin e.m → ℝ) :=
  {t | (∀ e, t e ∈ tropicalization e) ∧
    ∀ (e f : AffineEmbedding K) (c : Fin f.m → K) (d : Fin f.m → Fin e.m → ℕ),
      (∀ j, f.coord j = MvPolynomial.C (c j) * ∏ i, e.coord i ^ d j i) →
      ∀ j, t f j = ‖c j‖ * ∏ i, t e i ^ d j i}

/-- Fix exactly the nonzero coordinates before passing to additive coordinates. -/
def logStratum (e : AffineEmbedding K) (I : Set (Fin e.m)) : Set (I → ℝ) :=
  {w | ∃ t ∈ tropicalization e, (∀ i, i ∈ I ↔ 0 < t i) ∧
    ∀ i : I, w i = -Real.log (t i)}

/-- A polyhedron cut out by finitely many closed half-spaces, of affine
dimension at most two. The ambient coordinate set I will always be finite. -/
def planeCell {I : Type} (P : Set (I → ℝ)) : Prop :=
  (∃ (n : ℕ) (L : Fin n → ((I → ℝ) →ₗ[ℝ] ℝ)) (b : Fin n → ℝ),
    P = {w | ∀ j, L j w ≤ b j}) ∧
  Module.finrank ℝ (vectorSpan ℝ P) ≤ 2

/-- Each tropicalization is exactly the image of the plane by evaluation.
Its strata are finite unions of polyhedra of dimension at most two.
Simultaneous evaluation identifies the plane homeomorphically with the
inverse limit of these tropicalizations. -/
theorem main :
    ∀ (K : Type u) [NormedField K] [CompleteSpace K] [IsUltrametricDist K],
      (∀ e : AffineEmbedding K,
        Set.range (fun x : BerkovichPlane K => fun i => x.seminorm (e.coord i)) =
          tropicalization e) ∧
      (∀ (e : AffineEmbedding K) (I : Set (Fin e.m)),
        ∃ cells : Set (Set (I → ℝ)), cells.Finite ∧
          (∀ P ∈ cells, planeCell P) ∧ ⋃₀ cells = logStratum e I) ∧
      ∃ h : BerkovichPlane K ≃ₜ tropicalLimit K,
        ∀ (x : BerkovichPlane K) (e : AffineEmbedding K) (i : Fin e.m),
          (h x).val e i = x.seminorm (e.coord i) := by
  sorry

end OMA.S_mo_32930
