import Mathlib

namespace OMA.S_mo_406070

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u v

/-- The completed local algebra of an ordinary double point over the geometric fiber field. -/
abbrev NodeAlgebra (K : Type u) [Field K] :=
  MvPowerSeries (Fin 2) K ⧸
    Ideal.span {MvPowerSeries.X (R := K) (0 : Fin 2) * MvPowerSeries.X (R := K) 1}

/-- The ordinary double point condition on a scheme over a field. -/
def IsOrdinaryDoublePoint {K : Type u} [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of K)) (x : X) : Prop :=
  letI : Algebra K (X.presheaf.stalk x) :=
    (((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ p.appTop ≫
      X.presheaf.germ ⊤ x (by simp)).hom).toAlgebra
  IsClosed ({x} : Set X) ∧
    Nonempty (AdicCompletion (IsLocalRing.maximalIdeal (X.presheaf.stalk x))
      (X.presheaf.stalk x) ≃ₐ[K] NodeAlgebra K)

/-- The geometric point using the algebraic closure of the residue field at s. -/
noncomputable def geometricPoint {S : Scheme.{u}} (s : S) :
    Spec (CommRingCat.of (AlgebraicClosure (S.residueField s))) ⟶ S :=
  Spec.map (CommRingCat.ofHom (algebraMap (S.residueField s)
    (AlgebraicClosure (S.residueField s)))) ≫ S.fromSpecResidueField s

def IsPrestableCurve {C S : Scheme.{u}} (f : C ⟶ S) : Prop :=
  IsProper f ∧ Flat f ∧ LocallyOfFinitePresentation f ∧
    ∀ s : S,
      let X := pullback f (geometricPoint s)
      let p := pullback.snd f (geometricPoint s)
      AlgebraicGeometry.IsReduced X ∧
        (∀ Z ∈ irreducibleComponents X, topologicalKrullDim (↥Z) = 1) ∧
        ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x) ∨ IsOrdinaryDoublePoint p x

def StabilizersSurject {G : Type v} [Group G] {C Q : Scheme.{u}}
    (ρ : G →* Aut C) (q : C ⟶ Q) : Prop :=
  ∀ (x : C) (σ : C.residueField x ≅ C.residueField x),
    q.residueFieldMap x ≫ σ.hom = q.residueFieldMap x →
      ∃ (g : G) (hg : (ρ g).hom x = x),
        (C.residueFieldCongr hg).inv ≫ (ρ g).hom.residueFieldMap x = σ.hom

def IsGoodCategoricalQuotient {G : Type v} [Group G] {C Q : Scheme.{u}}
    (ρ : G →* Aut C) (q : C ⟶ Q) : Prop :=
  (∀ g : G, (ρ g).hom ≫ q = q) ∧
  (∀ (Z : Scheme.{u}) (r : C ⟶ Z), (∀ g : G, (ρ g).hom ≫ r = r) →
    ∃! h : Q ⟶ Z, q ≫ h = r) ∧
  IsIntegralHom q ∧ IsQuotientMap (fun x : C ↦ q x) ∧
  (∀ x y : C, q x = q y ↔ ∃ g : G, (ρ g).hom x = y) ∧
  StabilizersSurject ρ q

/--
Will Chen, https://mathoverflow.net/questions/406070

Does a finite group acting over the base on a prestable curve always admit a good
categorical quotient as a scheme when the group order is invertible on the base?

Chen writes, ‘I'm happy to assume that |G| is invertible on S.’ This is
expressed by requiring the group order to be a unit in every stalk of S.
The action is S-linear, so each automorphism commutes with the structure map to S.

Chen describes a prestable curve as proper, flat and finitely presented with reduced
geometric fibers of equidimension one and only ordinary double points. Properness
supplies quasi-compactness and quasi-separatedness for finite presentation.
Geometric fibers use algebraic closures of residue fields. Equidimension one means
that every irreducible component has Krull dimension one. Over the algebraically
closed fiber field the regular points are smooth, and an ordinary double point has
completed local algebra K[[x,y]]/(xy) at a closed point.

The opening paragraph defines goodness by the categorical universal property,
integrality, submersiveness, orbit fibers and surjectivity on residue field
automorphisms. Submersiveness uses the quotient topology on scheme points. The
residue field condition uses pullback by stabilizer elements and automorphisms
fixing the image of the quotient residue field. The universal property gives the
map from the quotient to S by factoring f.

Not stated here: the separate question about categorical quotients failing goodness
for general schemes.

Controls. For the trivial group the identity gives a good quotient. For the map
t ↦ t² on the projective line over 𝔽₅, roots in 𝔽₂₅ were grouped by Frobenius
to obtain the scheme points over each finite rational target point. These fibers
were compared with the orbits of sign change. At 2 and 3 the single degree-two
point is fixed, and sign change induces Frobenius on its residue field. At 0 and
infinity the fiber is a single fixed rational point with trivial residue field
extension.

Jason Starr's comment points to Hironaka's example for the obstruction in
characteristic zero with an involution.
https://mathoverflow.net/questions/406070#comment1041247_406070
-/
theorem main :
    ∀ (G : Type v) [Group G] [Fintype G] (C S : Scheme.{u})
      (f : C ⟶ S), IsPrestableCurve f → ∀ (ρ : G →* Aut C),
      (∀ g : G, (ρ g).hom ≫ f = f) →
      (∀ s : S, IsUnit (Fintype.card G : S.presheaf.stalk s)) →
      ∃ (Q : Scheme.{u}) (q : C ⟶ Q), IsGoodCategoricalQuotient ρ q := by
  sorry

end OMA.S_mo_406070
