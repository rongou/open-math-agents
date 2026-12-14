import Mathlib

/-!
# Reduction of prime-ideal torsion on CM elliptic curves

Source https://mathoverflow.net/questions/241779, asked by Hugo Chapdelaine.

S2 asks whether the identity is the only point over the residue field of
the prime of good reduction killed by all the specialized CM endomorphisms
in the chosen prime ideal of the CM field.

The question uses prime ideals of number fields and their residue fields, so
the primes here are nonzero primes of their rings of integers. The reference
to an ideal acting on E, and the split-prime comment using p O_K, give the
full-ring CM convention. In characteristic zero a faithful geometric action
of the full ring of integers is equivalent to that ring being the geometric
endomorphism ring. The sentence placing the prime of L above the contraction
to ℤ is expressed by equality of contractions to ℤ.

Good reduction is expressed by choosing a Weierstrass model over the local
ring with unit discriminant. Its generic fiber represents E and its residue
fiber represents the reduction over O_L modulo the chosen prime. An auxiliary
number field M and a prime above the chosen prime of L allow the CM maps to be
defined and specialized using integral projective charts. Rationality of both
the generic torsion and the points tested in S2 is measured over the original
field or residue field, respectively. Affine point types include the identity
at infinity. The displayed reduction map and the split-prime comment motivate
specializing the CM maps themselves to define the torsion on the residue fiber. Regularity
is checked on ring generators. The common kernel of generators of the ideal
is the ideal torsion because specialization respects sums and compositions.

Numerical control over 𝔽₅ on y² = x³ - 2x. Enumerating the ten points and using
the chord-and-tangent law gave four nonidentity zeros of 2 + i when i acts by
(x,y) ↦ (-x,2y), and zero when i acts by (x,y) ↦ (-x,3y). The first residue
choice is at the prime conjugate to (2 + i) in ℤ[i]. For a generic lift
with x² = u = 2i/(2 + i) and y² = x(u - 2), exact arithmetic in ℚ(i)
verified (3u - 2)² = 4u(u - 2) and 2u = -i(u - 2), the coordinate
conditions for doubling to give -[i](x,y). In that residue choice u maps to 1.

Not stated here: S1 and the implication from S2 to S1 are background. The
question asks for S2.
-/

namespace OMA.S_mo_241779

open NumberField IsDedekindDomain
open WeierstrassCurve.Projective.Point (toAffine)

noncomputable abbrev LocalIntegers {L : Type*} [Field L]
    (q : HeightOneSpectrum (𝓞 L)) :=
  Localization.AtPrime q.asIdeal

noncomputable def genericMap {L : Type*} [Field L] [NumberField L]
    (q : HeightOneSpectrum (𝓞 L)) : LocalIntegers q →+* L :=
  IsLocalization.lift (M := q.asIdeal.primeCompl) (g := algebraMap (𝓞 L) L)
    (fun d => isUnit_iff_ne_zero.mpr (fun h => d.2 (by
      have hd := RingOfIntegers.coe_injective (h.trans (map_zero _).symm)
      simp [hd])))

noncomputable def residueEmbedding {L M : Type*} [Field L] [Field M]
    [Algebra L M] (q : HeightOneSpectrum (𝓞 L)) (r : HeightOneSpectrum (𝓞 M))
    (h : q.asIdeal = r.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M))) :
    IsLocalRing.ResidueField (LocalIntegers q) →+*
      AlgebraicClosure (IsLocalRing.ResidueField (LocalIntegers r)) :=
  let f := Localization.localRingHom q.asIdeal r.asIdeal
    (algebraMap (𝓞 L) (𝓞 M)) h
  letI : IsLocalHom f := Localization.isLocalHom_localRingHom q.asIdeal r.asIdeal
    (algebraMap (𝓞 L) (𝓞 M)) h
  (algebraMap _ _).comp (IsLocalRing.ResidueField.map f)

def pointCoordinates {F : Type*} [Field F] {E : WeierstrassCurve F} :
    E.toAffine.Point → Fin 3 → F
  | .zero => ![0, 1, 0]
  | .some x y _ => ![x, y, 1]

/-- A triple of homogeneous polynomials of a common degree defines a projective
map on the open set where at least one output coordinate is nonzero. -/
structure ProjectiveChart (R : Type*) [CommRing R] where
  coordinates : Fin 3 → MvPolynomial (Fin 3) R
  degree : ℕ
  homogeneous : ∀ j, (coordinates j).IsHomogeneous degree

def ProjectiveChart.eval {R F : Type*} [CommRing R] [Field F]
    (c : ProjectiveChart R) (f : R →+* F) (v : Fin 3 → F) : Fin 3 → F :=
  fun j => MvPolynomial.eval₂ f v (c.coordinates j)

def ProjectiveChart.agrees {R F : Type*} [CommRing R] [Field F]
    (c : ProjectiveChart R) (f : R →+* F) (E : WeierstrassCurve F)
    (u : E.toAffine.Point → E.toAffine.Point) : Prop :=
  ∀ v, E.toProjective.Nonsingular v → c.eval f v ≠ 0 →
    E.toProjective.Nonsingular (c.eval f v) ∧
      toAffine E (c.eval f v) = u (toAffine E v)

def IsRegular {F : Type*} [Field F] (E : WeierstrassCurve F)
    (u : E.toAffine.Point → E.toAffine.Point) : Prop :=
  ∀ v, E.toProjective.Nonsingular v → ∃ c : ProjectiveChart F,
    c.eval (RingHom.id F) v ≠ 0 ∧ c.agrees (RingHom.id F) E u

/-- A specialized endomorphism kills a point when an integral chart for
the generic endomorphism is defined there and takes it to infinity. -/
def SpecializesToZero {R F k : Type*} [CommRing R] [Field F] [Field k]
    (f : R →+* F) (s : R →+* k) (E : WeierstrassCurve F)
    (Ebar : WeierstrassCurve k) (u : E.toAffine.Point → E.toAffine.Point)
    (v : Fin 3 → k) : Prop :=
  ∃ c : ProjectiveChart R, c.agrees f E u ∧
    Ebar.toProjective.Nonsingular (c.eval s v) ∧
    toAffine Ebar (c.eval s v) = 0

theorem main :
    ∀ (K L M : Type*) [Field K] [Field L] [Field M]
    [NumberField K] [NumberField L] [NumberField M] [Algebra L M]
    [IsTotallyComplex K] (_hQuadratic : Module.finrank ℚ K = 2)
    (p : HeightOneSpectrum (𝓞 K)) (q : HeightOneSpectrum (𝓞 L))
    (_hAbove : q.asIdeal.comap (algebraMap ℤ (𝓞 L)) =
      p.asIdeal.comap (algebraMap ℤ (𝓞 K)))
    (r : HeightOneSpectrum (𝓞 M))
    (hr : q.asIdeal = r.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)))
    (W : WeierstrassCurve (LocalIntegers q)) [W.IsElliptic],
    let f := (algebraMap M (AlgebraicClosure M)).comp (algebraMap L M)
    let g := (algebraMap M (AlgebraicClosure M)).comp (genericMap r)
    let s := IsLocalRing.residue (LocalIntegers q)
    let j := residueEmbedding q r hr
    let t := (algebraMap _ (AlgebraicClosure (IsLocalRing.ResidueField (LocalIntegers r)))).comp
      (IsLocalRing.residue (LocalIntegers r))
    let E := W.map (genericMap q)
    let Ebar := W.map s
    let Egeo := W.map (f.comp (genericMap q))
    let EbarGeo := W.map (j.comp s)
    letI : DecidableEq (AlgebraicClosure M) := Classical.decEq _
    ∀ (cm : 𝓞 K →+* AddMonoid.End Egeo.toAffine.Point),
      Function.Injective cm →
      (∃ generators : Set (𝓞 K), Subring.closure generators = ⊤ ∧
        ∀ a ∈ generators, IsRegular Egeo (cm a)) →
      (∀ P : Egeo.toAffine.Point, (∀ a ∈ p.asIdeal, cm a P = 0) →
        ∃ Q : E.toAffine.Point,
          toAffine Egeo (f ∘ pointCoordinates Q) = P) →
      ∀ P : Ebar.toAffine.Point,
        (∃ generators : Set (𝓞 K), Ideal.span generators = p.asIdeal ∧
          ∀ a ∈ generators,
            SpecializesToZero g t Egeo EbarGeo (cm a) (j ∘ pointCoordinates P)) →
        P = 0 := by
  sorry

end OMA.S_mo_241779
