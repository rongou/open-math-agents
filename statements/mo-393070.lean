import Mathlib

namespace OMA.S_mo_393070

open scoped Manifold ContDiff
open Set Topology

abbrev AffineSpace (n : ℕ) := Fin n → ℂ

noncomputable abbrev SurfaceModel := 𝓘(ℂ, ℂ × ℂ)

/-- A closed affine algebraic set over the complex numbers, in its usual analytic topology. -/
def IsAffineAlgebraicSet {ι : Type*} (A : Set (ι → ℂ)) : Prop :=
  ∃ equations : Set (MvPolynomial ι ℂ),
    A = {z | ∀ p ∈ equations, MvPolynomial.eval z p = 0}

/-- The transition from an affine chart on an overlap is regular in algebraic coordinates. -/
def IsRegularTransition {n : ℕ} {X : Type*}
    (U V : Set X) (a : U → AffineSpace n) (b : V → AffineSpace n) : Prop :=
  ∀ x : ↥(U ∩ V), ∀ j : Fin n, ∃ p q : MvPolynomial (Fin n) ℂ,
    MvPolynomial.eval (a ⟨x.val, x.property.1⟩) q ≠ 0 ∧
    ∀ y : ↥(U ∩ V), MvPolynomial.eval (a ⟨y.val, y.property.1⟩) q ≠ 0 →
      b ⟨y.val, y.property.2⟩ j =
        MvPolynomial.eval (a ⟨y.val, y.property.1⟩) p /
          MvPolynomial.eval (a ⟨y.val, y.property.1⟩) q

/-- Algebraizability by a separated complex variety of finite type, expressed by a finite
affine cover. The complements of overlaps are relatively Zariski closed in the charts.
The graphs of the overlap identifications are closed in the products, expressing separation. -/
def IsAlgebraizable (X : Type*) [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X] : Prop :=
  ∃ (m n : ℕ) (U : Fin m → TopologicalSpace.Opens X)
    (a : ∀ i, U i → AffineSpace n),
    (⋃ i, (U i : Set X)) = univ ∧
    (∀ i, Manifold.IsSmoothEmbedding SurfaceModel 𝓘(ℂ, AffineSpace n) ω (a i) ∧
      IsAffineAlgebraicSet (range (a i))) ∧
    (∀ i j, IsAffineAlgebraicSet (range (a i) ∩
      ((a i) '' {x : U i | x.val ∈ (U j : Set X)})ᶜ)) ∧
    (∀ i j, IsRegularTransition (U i : Set X) (U j : Set X) (a i) (a j)) ∧
    (∀ i j, IsAffineAlgebraicSet (range (fun x : ↥((U i : Set X) ∩ (U j : Set X)) =>
      Sum.elim (a i ⟨x.val, x.property.1⟩) (a j ⟨x.val, x.property.2⟩))))

/-- Projectivity via the standard affine charts of a homogeneous zero locus in projective
space. A vector in chart `j` is normalized to have coordinate `j` equal to one. -/
def IsProjective (X : Type*) [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X] : Prop :=
  ∃ (n : ℕ) (equations : Set (MvPolynomial (Fin (n + 1)) ℂ))
    (U : Fin (n + 1) → TopologicalSpace.Opens X)
    (a : ∀ j, U j → AffineSpace (n + 1)),
    (∀ p ∈ equations, ∃ d : ℕ, p.IsHomogeneous d) ∧
    (⋃ j, (U j : Set X)) = univ ∧
    (∀ j, Manifold.IsSmoothEmbedding SurfaceModel 𝓘(ℂ, AffineSpace (n + 1)) ω (a j) ∧
      range (a j) = {z | z j = 1 ∧ ∀ p ∈ equations, MvPolynomial.eval z p = 0}) ∧
    (∀ j k, ∀ x : U j, x.val ∈ (U k : Set X) ↔ a j x k ≠ 0) ∧
    (∀ j k, ∀ x : ↥((U j : Set X) ∩ (U k : Set X)),
      a j ⟨x.val, x.property.1⟩ =
        a j ⟨x.val, x.property.1⟩ k • a k ⟨x.val, x.property.2⟩)

abbrev Sphere := OnePoint ℂ

/-- The affine coordinate on the complement of infinity. -/
def finiteCoordinate (z : Sphere) : ℂ := z.elim 0 id

/-- The reciprocal coordinate on the complement of zero. -/
noncomputable def reciprocalCoordinate (z : Sphere) : ℂ := z.elim 0 (fun w => w⁻¹)

def IsHolomorphicToSphere {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] (f : M → Sphere) (U : Set M) : Prop :=
  ContinuousOn f U ∧
    ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ω (finiteCoordinate ∘ f) (U ∩ {x | f x ≠ OnePoint.infty}) ∧
    ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ω (reciprocalCoordinate ∘ f)
      (U ∩ {x | f x ≠ ((0 : ℂ) : Sphere)})

section Intersection

variable {X S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- A local meromorphic section has an order at a point if its germ is nonzero
and has only a finite-order pole when its value is infinity. -/
def HasOrder (s : S → Sphere) (x : S) (n : ℤ) : Prop := by
  classical
  let e := chartAt ℂ x
  exact if s x = OnePoint.infty then
    ∃ k : ℕ, analyticOrderAt (reciprocalCoordinate ∘ s ∘ e.symm) (e x) = k ∧ n = -(k : ℤ)
  else
    ∃ k : ℕ, analyticOrderAt (finiteCoordinate ∘ s ∘ e.symm) (e x) = k ∧ n = k

/-- The degree of the line bundle of the principal Cartier divisor of `f`,
restricted along `i`, computed using a nonzero meromorphic section.

The two opens are the complements of the poles and of the zeros of `f`. The
Cartier equations are the finite coordinate and the inverse of the reciprocal
coordinate, respectively. The corresponding local frames of the divisor line
bundle are the inverses of these equations. Their ratio on the overlap gives
the compatibility condition on the two local coefficients of the section. -/
def IntersectionNumbers (f : X → Sphere) (i : S → X) : Set ℤ :=
  let U := {x : S | f (i x) ≠ OnePoint.infty}
  let V := {x : S | f (i x) ≠ ((0 : ℂ) : Sphere)}
  {d | ∃ (s t : S → Sphere) (orders : S → ℤ),
    IsHolomorphicToSphere (E := ℂ) s U ∧ IsHolomorphicToSphere (E := ℂ) t V ∧
    (∀ x ∈ U ∩ V, s x =
      (t x).map (fun z => (finiteCoordinate (f (i x)) * reciprocalCoordinate (f (i x))) * z)) ∧
    (∀ x ∈ U, HasOrder s x (orders x)) ∧
    (∀ x ∈ V, HasOrder t x (orders x)) ∧
    (Function.support orders).Finite ∧ ∑ᶠ x, orders x = d}

end Intersection

/--
MathOverflow question by Smooth.manifold at https://mathoverflow.net/questions/393070.

Does the principal divisor of a meromorphic function on a noncompact,
nonprojective, nonalgebraic complex surface have intersection number zero with
every embedded compact Riemann surface?

The opening sentence uses the usual complex-manifold conventions for the surface
and the Riemann surface. They are connected, Hausdorff, second-countable and
without boundary, of complex dimensions two and one. The embedded Riemann
surface is a smooth complex subvariety with its reduced structure. In that same
sentence, algebraicity means biholomorphism to the analytification of a
separated complex algebraic variety of finite type. Projectivity means
biholomorphism to a closed complex projective subvariety.

The second sentence specifies a holomorphic map to the Riemann sphere. The third
sentence presupposes that the principal divisor exists, so the identically zero
and identically infinite maps are excluded. Other constant maps are allowed.

The third sentence asks for divisor intersection with a compact curve, so the
intersection is the degree of the restricted divisor line bundle, including when
the curve lies in the support. The set of degrees computed from nonzero
meromorphic sections must be the singleton consisting of zero. The local
coefficients of a meromorphic section of a line bundle on a smooth curve are
represented by holomorphic maps to the sphere in the two frames.

Not stated here: the request for a counterexample is conditional on a negative
answer. The comment asks about algebraic surfaces, outside the question's range.

Controls: for the two-chart model on the sphere, the section with affine
coordinate z to the power k has orders k and minus k at zero and infinity.
For k = 1, 2, 3, exact rational evaluation of the affine and reciprocal
expressions at 1/8 and 1/16 gave the expected ratio 2 to the power minus k.
For the constants 1, -2, and 3/4, the two affine coordinates gave product one
on the overlap, and the constant sections have order zero. These checks use
the sphere as a test curve for the degree calculation.
-/
theorem main :
    ∀ (X : Type*) (S : Type*) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ConnectedSpace X] [ChartedSpace (ℂ × ℂ) X] [IsManifold SurfaceModel ω X]
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ConnectedSpace S] [CompactSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    (hNoncompact : ¬ IsCompact (univ : Set X)) (hNonprojective : ¬ IsProjective X)
    (hNonalgebraic : ¬ IsAlgebraizable X)
    (i : S → X) (hi : Manifold.IsSmoothEmbedding 𝓘(ℂ) SurfaceModel ω i)
    (f : X → Sphere) (hf : IsHolomorphicToSphere (E := ℂ × ℂ) f univ)
    (hDivisor : ∃ x, f x ≠ OnePoint.infty ∧ f x ≠ ((0 : ℂ) : Sphere)),
    IntersectionNumbers f i = {0} := by
  sorry

end OMA.S_mo_393070
