import Mathlib

/-!
# Log étale topology

MathOverflow question https://mathoverflow.net/questions/129686, asked by gabriele.

For arbitrary log schemes, every jointly surjective family of Kato log étale
maps is a cover for which every representable presheaf satisfies descent.
Surjectivity is on the underlying schemes. This uses all maps of the first
kind listed by the asker, who asks whether the log étale topology is
subcanonical on all log schemes and specifies Kato's §§3.2–3.3 with no
fine or saturated conditions. The log structures are on the small étale
sites as in Kato §1. A test immersion is strict with square-zero ideal,
as specified in §§3.1–3.2. Section 3.3 requires local finite presentation
of the underlying map and a unique global lift.
https://math.uchicago.edu/~drinfeld/p-adic_periods/Kato_log-structures.pdf

A map of log structures is given on all comparisons of étale neighborhoods
over the underlying map. In a composite, comparisons factor through the
pullback of the target neighborhood to the middle scheme. Strictness is
the cartesian universal property over the underlying scheme map, which
is the universal property of pullback of a log structure. Compatibility
of sections is expressed on all pairs of maps with equal composite to
the base, equivalently on the pairwise fiber products.

For the chart collapse over the identity of the affine line over F₃,
the base chart is the subsets of a two-element set and the cover chart
is the subsets of a one-element set. The monoid operation is union,
and each nonempty subset maps to zero in the structure sheaf. Enumeration
of chart homomorphisms found three sections of the collapse, including
the two singleton choices. They give distinct maps from the base to the
cover whose restrictions to the cover are both the identity. For both
charts the idempotents of the associated log monoids over F₃[ε]/(ε²)
and F₃ were enumerated, and reduction was checked to be bijective.
For the lifting criterion, at a geometric stalk strict reduction
quotients the log monoid by the action of the kernel on units.
If an element m lifts an idempotent, then m² = um for a unit u in
that kernel, and u⁻¹m is idempotent. Two idempotents in the same
unit orbit coincide. An idempotent over zero still maps to zero
after lifting, since its image in the ring is nilpotent. The unique
stalkwise lifts give unique local lifts and glue on the étale site.
In a lifting square for the collapse, the two generators of the base
chart map to idempotents that coincide after reduction. They therefore
coincide before reduction, giving the unique image of the cover
generator. The underlying scheme map is the identity.

Not stated here: the second definition using Gabber's relative cotangent
complex is a separate part of the question.
-/

namespace OMA.S_mo_129686

open CategoryTheory Opposite AlgebraicGeometry

universe u v

def neighborhoodScheme (X : Scheme.{u}) : X.Etale ⥤ Scheme.{u} :=
  MorphismProperty.Over.forget _ _ X ⋙ Over.forget X

def functions (X : Scheme.{u}) : X.Etaleᵒᵖ ⥤ CommMonCat.{u} :=
  (neighborhoodScheme X).op ⋙ Scheme.Γ ⋙ forget₂ CommRingCat CommMonCat

structure LogScheme where
  scheme : Scheme.{u}
  monoids : scheme.Etaleᵒᵖ ⥤ CommMonCat.{u}
  sheaf : Presheaf.IsSheaf scheme.smallEtaleTopology (monoids ⋙ forget CommMonCat)
  alpha : monoids ⟶ functions scheme
  units (U : scheme.Etale) (r : (functions scheme).obj (op U)) :
    IsUnit r → ∃! m, alpha.app (op U) m = r

def neighborhoodMap {X : Scheme.{u}} {U V : X.Etale} (a : U ⟶ V) :
    U.left ⟶ V.left :=
  (neighborhoodScheme X).map a

def restrictFunctions {X Y : Scheme.{u}} (k : X ⟶ Y) :
    (forget₂ CommRingCat CommMonCat).obj (Scheme.Γ.obj (op Y)) ⟶
      (forget₂ CommRingCat CommMonCat).obj (Scheme.Γ.obj (op X)) :=
  (forget₂ CommRingCat CommMonCat).map (Scheme.Γ.map k.op)

structure LogHom (X Y : LogScheme.{u}) where
  base : X.scheme ⟶ Y.scheme
  app (V : X.scheme.Etale) (U : Y.scheme.Etale) (k : V.left ⟶ U.left)
    (comm : k ≫ U.hom = V.hom ≫ base) :
    Y.monoids.obj (op U) ⟶ X.monoids.obj (op V)
  sourceNaturality {V' V : X.scheme.Etale} {U : Y.scheme.Etale}
    (a : V' ⟶ V) (k : V.left ⟶ U.left)
    (h : k ≫ U.hom = V.hom ≫ base)
    (h' : (neighborhoodMap a ≫ k) ≫ U.hom = V'.hom ≫ base) :
    app V U k h ≫ X.monoids.map a.op = app V' U (neighborhoodMap a ≫ k) h'
  targetNaturality {V : X.scheme.Etale} {U U' : Y.scheme.Etale}
    (b : U ⟶ U') (k : V.left ⟶ U.left)
    (h : k ≫ U.hom = V.hom ≫ base)
    (h' : (k ≫ neighborhoodMap b) ≫ U'.hom = V.hom ≫ base) :
    Y.monoids.map b.op ≫ app V U k h = app V U' (k ≫ neighborhoodMap b) h'
  commutes {V : X.scheme.Etale} {U : Y.scheme.Etale}
    (k : V.left ⟶ U.left) (h : k ≫ U.hom = V.hom ≫ base) :
    app V U k h ≫ X.alpha.app (op V) = Y.alpha.app (op U) ≫ restrictFunctions k

/-- The first arrow followed by the second is the third. -/
def CompEq {X Y Z : LogScheme.{u}} (f : LogHom X Y) (g : LogHom Y Z)
    (h : LogHom X Z) : Prop :=
  f.base ≫ g.base = h.base ∧
  ∀ (V : X.scheme.Etale) (U : Y.scheme.Etale) (W : Z.scheme.Etale)
    (k : V.left ⟶ U.left) (l : U.left ⟶ W.left)
    (hk : k ≫ U.hom = V.hom ≫ f.base)
    (hl : l ≫ W.hom = U.hom ≫ g.base)
    (hkl : (k ≫ l) ≫ W.hom = V.hom ≫ h.base),
    g.app U W l hl ≫ f.app V U k hk = h.app V W (k ≫ l) hkl

def IsStrict {X Y : LogScheme.{u}} (f : LogHom X Y) : Prop :=
  ∀ (T : LogScheme.{u}) (k : T.scheme ⟶ X.scheme) (g : LogHom T Y),
    k ≫ f.base = g.base →
      ∃! h : LogHom T X, h.base = k ∧ CompEq h f g

def IsSquareZeroThickening {X Y : LogScheme.{u}} (i : LogHom X Y) : Prop :=
  IsStrict i ∧ IsClosedImmersion i.base ∧
    ∀ U : Y.scheme.Opens, RingHom.ker (i.base.app U).hom ^ 2 = ⊥

def IsKatoLogEtale {X Y : LogScheme.{u}} (f : LogHom X Y) : Prop :=
  LocallyOfFinitePresentation f.base ∧
    ∀ {T₀ T : LogScheme.{u}} (i : LogHom T₀ T) (s : LogHom T₀ X)
      (t : LogHom T Y), IsSquareZeroThickening i →
      (∃ d : LogHom T₀ Y, CompEq s f d ∧ CompEq i t d) →
      ∃! g : LogHom T X, CompEq i g s ∧ CompEq g f t

def IsMatching {ι : Type v} {Y Z : LogScheme.{u}} {X : ι → LogScheme.{u}}
    (f : ∀ j, LogHom (X j) Y) (s : ∀ j, LogHom (X j) Z) : Prop :=
  ∀ (j k : ι) (T : LogScheme.{u}) (a : LogHom T (X j)) (b : LogHom T (X k)),
    (∃ c : LogHom T Y, CompEq a (f j) c ∧ CompEq b (f k) c) →
    ∃ d : LogHom T Z, CompEq a (s j) d ∧ CompEq b (s k) d

theorem main :
    ∀ {ι : Type v} {Y Z : LogScheme.{u}} {X : ι → LogScheme.{u}}
      (f : ∀ j, LogHom (X j) Y),
      (∀ j, IsKatoLogEtale (f j)) →
      (∀ y : Y.scheme, ∃ (j : ι) (x : (X j).scheme), (f j).base x = y) →
      ∀ s : ∀ j, LogHom (X j) Z, IsMatching f s →
        ∃! g : LogHom Y Z, ∀ j, CompEq (f j) g (s j) := by
  sorry

end OMA.S_mo_129686
