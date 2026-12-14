import Mathlib

/-!
# Isogenous elliptic curves have same conductor

Source https://mathoverflow.net/questions/126926, asked by stl.

Elliptic curves over a number field have equal conductor ideals if there is a
nonconstant isogeny between them defined over that field.

The first sentence of the question gives the base number field and the two
elliptic curves. They are represented by nonsingular Weierstrass models with
their usual origins at infinity. The second sentence gives the isogeny over
that field. Its affine coordinate functions are rational functions with
coefficients in the base field. On geometric points the origin-preserving map
is a surjective additive homomorphism with finite kernel and commutes with
the base-field automorphisms. These are standard properties of a nonconstant
isogeny. The coordinate formulas agree with the map on the open set where both
denominators are nonzero. This affine description specifies the morphism on
the smooth projective models, since a rational map to a projective curve
extends across the missing points on a smooth curve.

The conductor uses the Artin conductor convention in Emerton's comments.
At each finite prime the curve is considered over the completion, and the
auxiliary prime is 3 in residue characteristic 2 and 2 otherwise, as permitted
by the auxiliary-prime independence described in the first comment. The
integral Tate module is written as additive maps from the quotient of the
auxiliary-prime-adic field by its integers to the geometric points. Evaluation
on the classes of successive inverse powers of the auxiliary prime gives
the usual compatible torsion points. Scalar extension gives the rational Tate
module with its action by the local absolute Galois group.

The local exponent is the codimension of the inertia invariants plus the
integral of the codimension of the upper ramification invariants over positive
indices. The finite lower groups use congruence modulo the maximal ideal to
the power one greater than the lower index. The Herbrand change of variable
uses the ceiling convention on real lower indices. The Artin exponent is a
nonnegative integer, so its natural-number floor gives the exponent in the
ideal product. The usual finite support of the exponents gives the conductor
ideal. See also Ulmer, Conductors of ell-adic representations, Theorem 1.
https://math.arizona.edu/~ulmer/research/papers/2016a.pdf

PARI/GP controls over the rationals compared the conductors and local
exponents of verified isogenous pairs. The 2-isogenous curves y² = x³ - x
and y² = x³ + 4x both have conductor 32, exponent 5 at 2 and exponent 0 at 3.
The 5-isogenous curves with Weierstrass coefficients (0,-1,1,-10,-20) and
(0,-1,1,-7820,-263580) both have conductor 11 and exponent 1 at 11.
After base change to the Gaussian rationals, the first pair both have conductor
ideal (8) and exponent 6 at the unique prime over 2.
-/

namespace OMA.S_mo_126926

open scoped Classical TensorProduct Padic
open NumberField IsDedekindDomain MeasureTheory

universe u

section Isogeny

variable {K : Type u} [Field K]

abbrev GeometricPoint (E : WeierstrassCurve K) (L : Type u) [Field L] [Algebra K L] :=
  (E.toAffine.baseChange L).Point

noncomputable def pointAction (E : WeierstrassCurve K) {L : Type u} [Field L] [Algebra K L]
    (g : L ≃ₐ[K] L) : GeometricPoint E L →+ GeometricPoint E L :=
  WeierstrassCurve.Affine.Point.map (W' := E.toAffine) g.toAlgHom

/-- Evaluation of a polynomial in the affine coordinates, with coefficients in the base field. -/
noncomputable def evalCoordinates {L : Type u} [Field L] [Algebra K L]
    (f : Polynomial (Polynomial K)) (x y : L) : L :=
  f.eval₂ (Polynomial.eval₂RingHom (algebraMap K L) x) y

/-- An isogeny in affine coordinates, together with its maps on geometric points. -/
structure Isogeny (E E' : WeierstrassCurve K) where
  xNumerator : Polynomial (Polynomial K)
  xDenominator : Polynomial (Polynomial K)
  yNumerator : Polynomial (Polynomial K)
  yDenominator : Polynomial (Polynomial K)
  points : ∀ (L : Type u) [Field L] [Algebra K L] [IsAlgClosed L],
    ∃ f : GeometricPoint E L →+ GeometricPoint E' L,
      Function.Surjective f ∧ Finite f.ker ∧
      (∀ (g : L ≃ₐ[K] L) (P : GeometricPoint E L),
        f (pointAction E g P) = pointAction E' g (f P)) ∧
      (∃ (x y : L), (E.toAffine.baseChange L).Nonsingular x y ∧
        evalCoordinates xDenominator x y ≠ 0 ∧ evalCoordinates yDenominator x y ≠ 0) ∧
      (∀ (x y : L) (h : (E.toAffine.baseChange L).Nonsingular x y),
        evalCoordinates xDenominator x y ≠ 0 → evalCoordinates yDenominator x y ≠ 0 →
        ∃ (h' : (E'.toAffine.baseChange L).Nonsingular
          (evalCoordinates xNumerator x y / evalCoordinates xDenominator x y)
          (evalCoordinates yNumerator x y / evalCoordinates yDenominator x y)),
          f (.some x y h) = .some _ _ h')

end Isogeny

section Tate

variable (ell : ℕ) [Fact ell.Prime]

/-- The divisible primary torsion module used to form the integral Tate module. -/
abbrev PadicTorsion := ℚ_[ell] ⧸ LinearMap.range (Algebra.linearMap ℤ_[ell] ℚ_[ell])

/-- Equivalently, the inverse limit of the groups of points killed by powers of ell. -/
abbrev TateModule (A : Type*) [AddCommGroup A] := PadicTorsion ell →+ A

noncomputable instance (A : Type*) [AddCommGroup A] : Module ℤ_[ell] (TateModule ell A) where
  smul a f :=
    f.comp ((DistribSMul.toAddMonoidHom (PadicTorsion ell) a) : PadicTorsion ell →+ PadicTorsion ell)
  one_smul f := by
    ext x
    change f (1 • x) = f x
    rw [one_smul]
  mul_smul a b f := by
    ext x
    change f ((a * b) • x) = f (b • a • x)
    rw [mul_comm a b, mul_smul]
  smul_zero a := by
    ext x
    rfl
  smul_add a f g := by
    ext x
    rfl
  add_smul a b f := by
    ext x
    change f ((a + b) • x) = f (a • x) + f (b • x)
    rw [add_smul, map_add]
  zero_smul f := by
    ext x
    change f (0 • x) = 0
    rw [zero_smul, map_zero]

abbrev RationalTateModule (A : Type*) [AddCommGroup A] :=
  ℚ_[ell] ⊗[ℤ_[ell]] TateModule ell A

/-- The linear map induced on rational Tate modules by an additive map on points. -/
noncomputable def rationalTateMap {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) : RationalTateModule ell A →ₗ[ℚ_[ell]] RationalTateModule ell B :=
  LinearMap.baseChange ℚ_[ell]
    ({ toFun := fun t ↦ f.comp t
       map_add' := by
         intro t s
         ext x
         exact map_add f _ _
       map_smul' := by
         intro a t
         ext x
         rfl } :
      TateModule ell A →ₗ[ℤ_[ell]] TateModule ell B)

end Tate

section Ramification

variable {F : Type u} [Field F] (R : Type u) [CommRing R] [Algebra R F]
variable {L : Type u} [Field L] [Algebra F L] [Algebra R L]

/-- For a finite extension of a complete discretely valued field, the ring of integers
is the integral closure of the base ring of integers, and its nonunits form its maximal ideal. -/
def extensionMaximalIdeal : Ideal (integralClosure R L) :=
  Ideal.span {x | ¬ IsUnit x}

/-- The lower ramification group at the integer index i, including inertia at zero. -/
def lowerRamification (i : ℕ) : Set (L ≃ₐ[F] L) :=
  {g | ∀ x : integralClosure R L,
    ∃ y : integralClosure R L, y ∈ extensionMaximalIdeal R (L := L) ^ (i + 1) ∧
      (y : L) = g (x : L) - (x : L)}

/-- The change from nonnegative lower indices to upper indices. -/
noncomputable def herbrand (t : ℝ) : ℝ :=
  ∫ s in Set.Ioc 0 t,
    ((lowerRamification R (F := F) (L := L) ⌈s⌉₊).ncard : ℝ) /
      ((lowerRamification R (F := F) (L := L) 0).ncard : ℝ)

/-- The absolute upper ramification set, by restriction to finite Galois subextensions. -/
def upperRamification (w : ℝ) : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :=
  {g | ∀ (M : IntermediateField F (AlgebraicClosure F))
    [FiniteDimensional F M] [IsGalois F M],
      letI : Algebra R M := ((algebraMap F M).comp (algebraMap R F)).toAlgebra
      ∃ t : ℝ, 0 ≤ t ∧ w ≤ herbrand R (F := F) (L := M) t ∧
        g.restrictNormal M ∈ lowerRamification R (F := F) (L := M) ⌈t⌉₊}

end Ramification

section Conductor

variable {K : Type u} [Field K] [NumberField K]

noncomputable def fixedCodimension {k V G : Type*} [Field k] [AddCommGroup V] [Module k V]
    (action : G → V →ₗ[k] V) (S : Set G) : ℕ :=
  Module.finrank k (V ⧸ ⨅ g : S, LinearMap.ker (action g - LinearMap.id))

/-- The Artin conductor exponent of the rational Tate module at a finite prime. -/
noncomputable def conductorExponent (E : WeierstrassCurve K) (p : HeightOneSpectrum (𝓞 K)) : ℕ := by
  let F := p.adicCompletion K
  let R := p.adicCompletionIntegers K
  let L := AlgebraicClosure F
  let ell := if ringChar (IsLocalRing.ResidueField R) = 2 then 3 else 2
  letI : Fact ell.Prime := ⟨by
    dsimp [ell]
    split
    · exact Nat.prime_three
    · exact Nat.prime_two⟩
  let codim (w : ℝ) := fixedCodimension
    (fun g : L ≃ₐ[F] L ↦ rationalTateMap ell (pointAction E (g.restrictScalars K)))
    (upperRamification R (F := F) w)
  exact ⌊(codim 0 : ℝ) + ∫ w in Set.Ioi 0, (codim w : ℝ)⌋₊

/-- The conductor ideal is the product of finite prime ideals with the local exponents. -/
noncomputable def conductor (E : WeierstrassCurve K) : Ideal (𝓞 K) :=
  ∏ᶠ p : HeightOneSpectrum (𝓞 K), p.asIdeal ^ conductorExponent E p

end Conductor

theorem main :
    ∀ {K : Type u} [Field K] [NumberField K]
      (E E' : WeierstrassCurve K) [E.IsElliptic] [E'.IsElliptic],
      Isogeny E E' → conductor E = conductor E' := by
  sorry

end OMA.S_mo_126926
