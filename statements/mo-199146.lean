import Mathlib

namespace OMA.S_mo_199146

open scoped TensorProduct

universe u

structure Chart (R P : Type u) [CommRing R] [Group P] [Fintype P] where
  ring : Type u
  [commRing : CommRing ring]
  [polynomialAlgebra : Algebra (Polynomial R) ring]
  [baseAlgebra : Algebra R ring]
  [scalarTower : IsScalarTower R (Polynomial R) ring]
  basis : Module.Basis (Fin (Fintype.card P)) (Polynomial R) ring
  smooth : Algebra.Smooth R ring
  action : P →* (ring ≃ₐ[Polynomial R] ring)
  invariants : ∀ a : ring, (∀ s : P, action s a = a) →
    a ∈ Set.range (algebraMap (Polynomial R) ring)

instance {R P : Type u} [CommRing R] [Group P] [Fintype P] (U : Chart R P) :
    CommRing U.ring := U.commRing

instance {R P : Type u} [CommRing R] [Group P] [Fintype P] (U : Chart R P) :
    Algebra (Polynomial R) U.ring := U.polynomialAlgebra

instance {R P : Type u} [CommRing R] [Group P] [Fintype P] (U : Chart R P) :
    Algebra R U.ring := U.baseAlgebra

instance {R P : Type u} [CommRing R] [Group P] [Fintype P] (U : Chart R P) :
    IsScalarTower R (Polynomial R) U.ring := U.scalarTower

noncomputable def Chart.coordinate {R P : Type u} [CommRing R] [Group P] [Fintype P]
    (U : Chart R P) : U.ring :=
  algebraMap (Polynomial R) U.ring Polynomial.X

noncomputable def Chart.discriminant {R P : Type u} [CommRing R] [Group P] [Fintype P]
    (U : Chart R P) : Ideal (Polynomial R) :=
  Ideal.span {Algebra.discr (Polynomial R) U.basis}

structure Cover (R P : Type u) [CommRing R] [Group P] [Fintype P] (g : ℕ) where
  affine : Chart R P
  infinity : Chart R P
  overlap : Type u
  [overlapRing : CommRing overlap]
  [affineAlgebra : Algebra affine.ring overlap]
  [infinityAlgebra : Algebra infinity.ring overlap]
  affineLocalization : IsLocalization.Away affine.coordinate overlap
  infinityLocalization : IsLocalization.Away infinity.coordinate overlap
  sameScalars : ∀ r : R,
    algebraMap affine.ring overlap (algebraMap R affine.ring r) =
      algebraMap infinity.ring overlap (algebraMap R infinity.ring r)
  inverseCoordinates :
    algebraMap affine.ring overlap affine.coordinate *
      algebraMap infinity.ring overlap infinity.coordinate = 1
  overlapAction : P →* (overlap ≃+* overlap)
  affineEquivariant : ∀ (s : P) (a : affine.ring),
    overlapAction s (algebraMap affine.ring overlap a) =
      algebraMap affine.ring overlap (affine.action s a)
  infinityEquivariant : ∀ (s : P) (a : infinity.ring),
    overlapAction s (algebraMap infinity.ring overlap a) =
      algebraMap infinity.ring overlap (infinity.action s a)
  affineDiscriminant : affine.discriminant = ⊤
  infinityDiscriminant :
    infinity.discriminant = Ideal.span {Polynomial.X ^ (2 * g + 2 * (Fintype.card P - 1))}
  affineFreeAction : ∀ (k : Type u) [Field k] (x : affine.ring →+* k) (s : P),
    (∀ a : affine.ring, x (affine.action s a) = x a) → s = 1
  geometricallyConnected : ∀ (k : Type u) [Field k] [Algebra R k],
    ConnectedSpace (PrimeSpectrum (k ⊗[R] affine.ring))

instance {R P : Type u} [CommRing R] [Group P] [Fintype P] {g : ℕ} (C : Cover R P g) :
    CommRing C.overlap := C.overlapRing

instance {R P : Type u} [CommRing R] [Group P] [Fintype P] {g : ℕ} (C : Cover R P g) :
    Algebra C.affine.ring C.overlap := C.affineAlgebra

instance {R P : Type u} [CommRing R] [Group P] [Fintype P] {g : ℕ} (C : Cover R P g) :
    Algebra C.infinity.ring C.overlap := C.infinityAlgebra

structure ChartReduction {S R P : Type u} [CommRing S] [CommRing R]
    [Group P] [Fintype P] (q : S →+* R) (U : Chart S P) (V : Chart R P) where
  map : U.ring →+* V.ring
  surjective : Function.Surjective map
  kernel : RingHom.ker map = Ideal.map (algebraMap S U.ring) (RingHom.ker q)
  scalars : ∀ r : S, map (algebraMap S U.ring r) = algebraMap R V.ring (q r)
  coordinate : map U.coordinate = V.coordinate
  equivariant : ∀ (s : P) (a : U.ring), map (U.action s a) = V.action s (map a)

structure Reduction {S R P : Type u} [CommRing S] [CommRing R]
    [Group P] [Fintype P] {g : ℕ} (q : S →+* R) (D : Cover S P g) (C : Cover R P g) where
  affine : ChartReduction q D.affine C.affine
  infinity : ChartReduction q D.infinity C.infinity
  overlap : D.overlap →+* C.overlap
  affineCompatibility : ∀ a : D.affine.ring,
    overlap (algebraMap D.affine.ring D.overlap a) =
      algebraMap C.affine.ring C.overlap (affine.map a)
  infinityCompatibility : ∀ a : D.infinity.ring,
    overlap (algebraMap D.infinity.ring D.overlap a) =
      algebraMap C.infinity.ring C.overlap (infinity.map a)

/--
Will Sawin, https://mathoverflow.net/questions/199146.

For every genus g, prime p and finite p-group P, the moduli stack of
smooth projective genus-g P-covers of the projective line with discriminant
divisor fixed at infinity is smooth over the field with p elements.

The isomorphism of the quotient with the projective line in the question
fixes the target and its coordinate. The two polynomial charts have
coordinates x and t with xt = 1 on their overlap. The cover has degree
the order of P, as in the sentence describing it as a finite Galois cover.
The invariant rings are the target chart rings, and freeness on geometric
points over the x-chart expresses the absence of stabilizers over the
affine line.
Over a local Artinian base R, the finite locally free chart algebras are
free over R[X]. Their reductions to the residue field have bases over a
polynomial ring in one variable over a field, and these bases lift across
the nilpotent maximal ideal of R. The chosen bases record this freeness.
Finiteness over the projective line gives projectivity. The question
constructs the stack from the moduli of smooth genus-g curves, so the
source fibers are geometrically connected. This is tested on the affine
chart because removing the finite fiber at infinity from a smooth
connected geometric curve preserves connectedness and every component
meets the affine chart.

The question's proposed polynomial equality for the discriminant fixes the
whole branch divisor. Its ideal is the unit ideal on the x-chart and the
ideal generated by t to the power 2g + 2(|P| - 1) on the t-chart, with the
exponent given by Riemann–Hurwitz on the geometric fibers. The trace
discriminant ideal is independent of the chosen basis and cuts out the
branch divisor of the finite flat map of smooth curves.
https://stacks.math.columbia.edu/tag/0BVH
https://stacks.math.columbia.edu/tag/0BWA
https://stacks.math.columbia.edu/tag/0C1B

The smoothness question for this Deligne–Mumford stack is expressed by the
infinitesimal criterion over the prime field. Every family over a local
Artinian ring of characteristic p lifts along every square-zero surjection
of such rings, with its reduction equivariantly isomorphic over the fixed
target. The Artinian criterion tests smoothness on an étale atlas of the
locally finitely presented branch fiber.
https://stacks.math.columbia.edu/tag/0DP0
https://stacks.math.columbia.edu/tag/02HY

Numerical control for genus two and the group of order two. With
characteristic two and e^2 = 0, the squares of the quadratic trace
polynomials 1 + e*x and t^3 + e*t^2 were compared with 1 and t^6,
respectively, and agreed. For all 256 lifts of the latter polynomial of
degree at most seven modulo e^3, the square had coefficient e^2 at t^4,
where membership in the ideal (t^6) requires coefficient zero.
-/
theorem main :
    ∀ (g p : ℕ), p.Prime → ∀ (P : Type u) [Group P] [Fintype P], IsPGroup p P →
      ∀ (S R : Type u) [CommRing S] [CommRing R] [CharP S p] [CharP R p]
        [IsLocalRing S] [IsArtinianRing S] [IsLocalRing R] [IsArtinianRing R]
        (q : S →+* R), Function.Surjective q → RingHom.ker q ^ 2 = ⊥ →
          ∀ C : Cover R P g, ∃ D : Cover S P g, Nonempty (Reduction q D C) := by
  sorry

end OMA.S_mo_199146
