import Mathlib

/-!
# When a union of Cohen–Macaulay components is Cohen–Macaulay

Source: https://mathoverflow.net/questions/301880

At each point of the reduced scheme, let `R` be the local ring and let `B` be the
finite product of the local rings of the irreducible components through the point.
The factors are precisely the quotients of `R` by its minimal primes. Let `C`
be the module quotient of `B` by the diagonal image of `R`, and `k` the residue
field. The criterion tests the maps from `Ext^i_R(k,B)` to `Ext^i_R(k,C)`.
The scheme is Cohen–Macaulay exactly when the test holds at every point.

For two components, the difference of restriction maps identifies the
diagonal cokernel with the local ring of the scheme-theoretic intersection.
If both component local rings are Cohen–Macaulay of dimension `d`, the
union is Cohen–Macaulay precisely when the intersection has depth at
least `d - 1`.
-/

namespace OMA.S_mo_301880

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry

open scoped Topology

universe u

variable (R : Type u) [CommRing R]

/-- The product of the quotients defining the irreducible components. -/
def Components := Π p : minimalPrimes R, R ⧸ p.1

instance : AddCommGroup (Components R) := by
  unfold Components
  infer_instance

instance : Module R (Components R) := by
  unfold Components
  infer_instance

/-- Restriction of a function to each irreducible component. -/
def diagonal : R →ₗ[R] Components R :=
  LinearMap.pi fun p : minimalPrimes R => (p.1 : Ideal R).mkQ

/-- The quotient that measures the compatibility required of component sections. -/
def componentSequence : ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.mk (ModuleCat.ofHom (diagonal R))
    (ModuleCat.ofHom (LinearMap.range (diagonal R)).mkQ)
    (ModuleCat.hom_ext (LinearMap.range_mkQ_comp (diagonal R)))

/-- The residue field regarded as an `R`-module. -/
abbrev residue [IsLocalRing R] := ModuleCat.of R (R ⧸ IsLocalRing.maximalIdeal R)

/-- The map in degree `i` induced by the component quotient. -/
noncomputable def componentExtMap [IsLocalRing R] (i : ℕ) :=
  (Ext.mk₀ (componentSequence R).g).postcomp (residue R) (Nat.add_zero i)

/-- Cohen–Macaulayness expressed by a regular sequence of full Krull dimension. -/
def IsCohenMacaulayLocal [IsLocalRing R] : Prop :=
  ∃ rs : List R, (rs.length : WithBot ℕ∞) = ringKrullDim R ∧
    (∀ r ∈ rs, r ∈ IsLocalRing.maximalIdeal R) ∧ RingTheory.Sequence.IsRegular R rs

/-- A local ring has depth at least `n` if its maximal ideal contains a
regular sequence of length `n`. -/
def DepthAtLeast [IsLocalRing R] (n : ℕ) : Prop :=
  ∃ rs : List R, rs.length = n ∧
    (∀ r ∈ rs, r ∈ IsLocalRing.maximalIdeal R) ∧ RingTheory.Sequence.IsRegular R rs

/-- Difference of the two restrictions to the scheme-theoretic intersection. -/
def intersectionDifference (p q : minimalPrimes R) :
    Components R →ₗ[R] R ⧸ (p.1 ⊔ q.1) :=
  (Submodule.factor (show p.1 ≤ p.1 ⊔ q.1 from le_sup_left)).comp (LinearMap.proj p) -
    (Submodule.factor (show q.1 ≤ p.1 ⊔ q.1 from le_sup_right)).comp (LinearMap.proj q)

/-- The quotient by a proper ideal of a local ring is local. -/
abbrev quotientLocal [IsLocalRing R] (I : Ideal R) (hI : I ≠ ⊤) :
    IsLocalRing (R ⧸ I) :=
  letI : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective

/-- Depth of a local quotient by a proper ideal. -/
def depthOfQuotient [IsLocalRing R] (I : Ideal R) (hI : I ≠ ⊤) (n : ℕ) : Prop :=
  letI := quotientLocal R I hI
  DepthAtLeast (R ⧸ I) n

/-- Cohen–Macaulayness of a component local ring. -/
def componentCM [IsLocalRing R] (p : minimalPrimes R) : Prop :=
  letI := quotientLocal R p.1 p.2.isPrime.ne_top
  IsCohenMacaulayLocal (R ⧸ p.1)

/-- The reduced subscheme supported on an irreducible component. -/
noncomputable def componentIdeal (X : Scheme.{u}) (Z : irreducibleComponents X) :
    X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal ⟨Z.1, isClosed_of_mem_irreducibleComponents _ Z.2⟩

/-- Cohen–Macaulayness of all local rings of a scheme. -/
def IsCohenMacaulayScheme (X : Scheme.{u}) : Prop :=
  ∀ x : X, IsCohenMacaulayLocal (X.presheaf.stalk x)

/-- The component ideal in the local ring at the image of a component point. -/
noncomputable def componentStalkIdeal (X : Scheme.{u}) (Z : irreducibleComponents X)
    (z : (componentIdeal X Z).subscheme) :
    Ideal (X.presheaf.stalk ((componentIdeal X Z).subschemeι z)) :=
  RingHom.ker ((componentIdeal X Z).subschemeι.stalkMap z).hom

/-- The test applied to the stalk at a point of the scheme. -/
def StalkTest (X : Scheme.{u}) (x : X) (d : ℕ) : Prop :=
  (∀ i < d, Function.Injective (componentExtMap (X.presheaf.stalk x) i)) ∧
    (∀ i : ℕ, i + 1 < d → Function.Surjective (componentExtMap (X.presheaf.stalk x) i))

/-- Stalks of the reduced component schemes correspond to the quotients by the
minimal primes of the ambient local ring, compatibly with the quotient maps. -/
def ComponentStalks (X : Scheme.{u}) : Prop :=
  (∀ (Z : irreducibleComponents X) (z : (componentIdeal X Z).subscheme),
    componentStalkIdeal X Z z ∈ minimalPrimes (X.presheaf.stalk
      ((componentIdeal X Z).subschemeι z))) ∧
  ∀ (x : X) (p : minimalPrimes (X.presheaf.stalk x)),
    ∃ (Z : irreducibleComponents X) (hx : x ∈ (componentIdeal X Z).support),
      let z : (componentIdeal X Z).subscheme := ⟨x, hx⟩
      componentStalkIdeal X Z z = p.1 ∧
        Nonempty ((X.presheaf.stalk x ⧸ p.1) ≃+* ((componentIdeal X Z).subscheme.presheaf.stalk z))

/-- The criterion for reduced schemes of finite type over a field. -/
def SchemeCriterion : Prop :=
  ∀ (K : Type u) [Field K] (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of K))
    [AlgebraicGeometry.IsReduced X] [LocallyOfFiniteType f] [QuasiCompact f],
    ComponentStalks X ∧
    (IsCohenMacaulayScheme X ↔
      ∀ (x : X) (d : ℕ), ringKrullDim (X.presheaf.stalk x) = (d : WithBot ℕ∞) →
        StalkTest X x d) ∧
    ((∀ Z : irreducibleComponents X, IsCohenMacaulayScheme (componentIdeal X Z).subscheme) →
      ∀ (x : X) (d : ℕ), ringKrullDim (X.presheaf.stalk x) = (d : WithBot ℕ∞) →
      ∀ (p q : minimalPrimes (X.presheaf.stalk x)), p ≠ q →
        (∀ r : minimalPrimes (X.presheaf.stalk x), r = p ∨ r = q) →
        ringKrullDim (X.presheaf.stalk x ⧸ p.1) = (d : WithBot ℕ∞) →
        ringKrullDim (X.presheaf.stalk x ⧸ q.1) = (d : WithBot ℕ∞) →
        ∀ hI : p.1 ⊔ q.1 ≠ ⊤,
        (IsCohenMacaulayLocal (X.presheaf.stalk x) ↔
          depthOfQuotient (X.presheaf.stalk x) (p.1 ⊔ q.1) hI (d - 1)))

/-- The local ring is Cohen–Macaulay exactly when the component maps have
the indicated injectivity and surjectivity in low degrees. When the component
Ext groups vanish in those degrees, only the component quotient must be tested. -/
def LocalCriterion : Prop :=
    ∀ (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsReduced R]
      (d : ℕ), ringKrullDim R = (d : WithBot ℕ∞) →
    (IsCohenMacaulayLocal R ↔
      (∀ i < d, Function.Injective (componentExtMap R i)) ∧
      (∀ i : ℕ, i + 1 < d → Function.Surjective (componentExtMap R i))) ∧
    ((∀ (p : minimalPrimes R) (i : ℕ), i < d →
        Subsingleton (Ext (residue R) (ModuleCat.of R (R ⧸ p.1)) i)) →
      (IsCohenMacaulayLocal R ↔
        ∀ i : ℕ, i + 1 < d → Subsingleton (Ext (residue R) (componentSequence R).X₃ i))) ∧
    (∀ (p q : minimalPrimes R), p ≠ q → (∀ r : minimalPrimes R, r = p ∨ r = q) →
      ∃ e : (Components R ⧸ LinearMap.range (diagonal R)) ≃ₗ[R] R ⧸ (p.1 ⊔ q.1),
        (∀ x, e ((LinearMap.range (diagonal R)).mkQ x) = intersectionDifference R p q x) ∧
        ∀ (hI : p.1 ⊔ q.1 ≠ ⊤), componentCM R p → componentCM R q →
          ringKrullDim (R ⧸ p.1) = (d : WithBot ℕ∞) →
          ringKrullDim (R ⧸ q.1) = (d : WithBot ℕ∞) →
          (IsCohenMacaulayLocal R ↔ depthOfQuotient R (p.1 ⊔ q.1) hI (d - 1)))

/-- The affine coordinate ring of the plane. -/
abbrev Plane (K : Type u) [Field K] := MvPolynomial (Fin 2) K

/-- The ambient affine four-space, with the two pairs of coordinates distinguished. -/
abbrev Ambient (K : Type u) [Field K] := MvPolynomial (Fin 2 ⊕ Fin 2) K

/-- Restriction to the first coordinate plane. -/
noncomputable def leftPlane (K : Type u) [Field K] : Ambient K →ₐ[K] Plane K :=
  MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun _ => 0))

/-- Restriction to the second coordinate plane. -/
noncomputable def rightPlane (K : Type u) [Field K] : Ambient K →ₐ[K] Plane K :=
  MvPolynomial.aeval (Sum.elim (fun _ => 0) MvPolynomial.X)

/-- The ideal of the union of the coordinate planes. -/
noncomputable def planeUnionIdeal (K : Type u) [Field K] : Ideal (Ambient K) :=
  RingHom.ker (leftPlane K).toRingHom ⊓ RingHom.ker (rightPlane K).toRingHom

/-- The tangent map at the origin for a coordinate plane inclusion. A tangent
vector evaluates each variable in the square-zero part of the dual numbers. -/
noncomputable def planeTangent (K : Type u) [Field K] (f : Ambient K →ₐ[K] Plane K)
    (v : Fin 2 → K) (i : Fin 2 ⊕ Fin 2) : K :=
  ((MvPolynomial.aeval (fun j => (⟨0, v j⟩ : TrivSqZeroExt K K))) (f (MvPolynomial.X i))).snd

/-- The original transverse example, stated for the two complementary coordinate
planes, with their scheme-theoretic union defined by the intersection of their
ideals. -/
def TransverseExample : Prop :=
  ∀ (K : Type u) [Field K],
    Function.Surjective (leftPlane K) ∧ Function.Surjective (rightPlane K) ∧
    Function.Bijective (fun v : (Fin 2 → K) × (Fin 2 → K) =>
      planeTangent K (leftPlane K) v.1 + planeTangent K (rightPlane K) v.2) ∧
    RingHom.ker (leftPlane K).toRingHom ⊔ RingHom.ker (rightPlane K).toRingHom =
      RingHom.ker (MvPolynomial.constantCoeff : Ambient K →+* K) ∧
    (planeUnionIdeal K).minimalPrimes =
      {RingHom.ker (leftPlane K).toRingHom, RingHom.ker (rightPlane K).toRingHom} ∧
    IsCohenMacaulayScheme (Spec (CommRingCat.of (Plane K))) ∧
    AlgebraicGeometry.IsReduced (Spec (CommRingCat.of (Ambient K ⧸ planeUnionIdeal K))) ∧
    ¬ IsCohenMacaulayScheme (Spec (CommRingCat.of (Ambient K ⧸ planeUnionIdeal K)))

/-- The local and scheme-theoretic criteria for Cohen–Macaulay unions. -/
theorem main : LocalCriterion.{u} ∧ SchemeCriterion.{u} ∧ TransverseExample.{u} := by
  sorry

end OMA.S_mo_301880
