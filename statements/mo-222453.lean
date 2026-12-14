import Mathlib

namespace OMA.S_mo_222453

open AlgebraicGeometry CategoryTheory Limits Opposite

universe u

noncomputable section

/-- The congruence imposing commutativity on a monoid. -/
def commutation (M : MonCat.{u}) : Con M :=
  conGen (fun x y => ∃ a b : M, x = a * b ∧ y = b * a)

abbrev commutativeQuotient (M : MonCat.{u}) : CommMonCat.{u} :=
  let c := commutation M
  letI : CommMonoid c.Quotient :=
    { (inferInstance : Monoid c.Quotient) with
      mul_comm := fun x y => by
        obtain ⟨a, rfl⟩ := c.mk'_surjective x
        obtain ⟨b, rfl⟩ := c.mk'_surjective y
        change c.mk' (a * b) = c.mk' (b * a)
        exact c.eq.2 (ConGen.Rel.of (a * b) (b * a) ⟨a, b, rfl, rfl⟩) }
  CommMonCat.of c.Quotient

def commutativeLift {M : MonCat.{u}} {N : CommMonCat.{u}} (f : M →* N) :
    commutativeQuotient M →* N :=
  (commutation M).lift f (Con.conGen_le.2 (by
    rintro _ _ ⟨a, b, rfl, rfl⟩
    change f (a * b) = f (b * a)
    simp only [map_mul, mul_comm]))

abbrev commutativeQuotientFunctor : MonCat.{u} ⥤ CommMonCat.{u} where
  obj := commutativeQuotient
  map {M N} f := ConcreteCategory.ofHom (C := CommMonCat)
    (X := commutativeQuotient M) (Y := commutativeQuotient N)
    (commutativeLift ((commutation N).mk'.comp f.hom))
  map_id M := by
    apply CommMonCat.hom_ext
    apply MonoidHom.ext
    intro x
    obtain ⟨a, rfl⟩ := (commutation M).mk'_surjective x
    rfl
  map_comp {M N P} f g := by
    apply CommMonCat.hom_ext
    apply MonoidHom.ext
    intro x
    obtain ⟨a, rfl⟩ := (commutation M).mk'_surjective x
    rfl

def commutativeQuotientHomEquiv (M : MonCat.{u}) (N : CommMonCat.{u}) :
    (commutativeQuotient M ⟶ N) ≃ (M ⟶ (forget₂ CommMonCat MonCat).obj N) where
  toFun g := MonCat.ofHom (g.hom.comp (commutation M).mk')
  invFun f := ConcreteCategory.ofHom (C := CommMonCat)
    (X := commutativeQuotient M) (Y := N) (commutativeLift f.hom)
  left_inv g := by
    apply CommMonCat.hom_ext
    apply MonoidHom.ext
    intro x
    obtain ⟨a, rfl⟩ := (commutation M).mk'_surjective x
    rfl
  right_inv f := by ext x; rfl

def commutativeQuotientAdjunction :
    commutativeQuotientFunctor.{u} ⊣ forget₂ CommMonCat.{u} MonCat.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := commutativeQuotientHomEquiv
      homEquiv_naturality_left_symm := by
        intro M M' N f g
        apply CommMonCat.hom_ext
        apply MonoidHom.ext
        intro x
        obtain ⟨a, rfl⟩ := (commutation M).mk'_surjective x
        rfl
      homEquiv_naturality_right := by intros; rfl }

/-- Commutativization supplies the colimits used for inverse images and associated log structures. -/
instance : Reflective (forget₂ CommMonCat.{u} MonCat.{u}) where
  toFull := inferInstance
  toFaithful := inferInstance
  L := commutativeQuotientFunctor
  adj := commutativeQuotientAdjunction

instance commMonColimits : HasColimits CommMonCat.{u} :=
  hasColimits_of_reflective (forget₂ CommMonCat.{u} MonCat.{u})

instance : HasColimitsOfSize.{u, u+1} CommMonCat.{u+1} :=
  hasColimitsOfSizeShrink.{u, u+1, u+1, u+1} _

abbrev WittBase (p : ℕ) (k : Type u) [Field k] [Fact p.Prime] : Scheme.{u} :=
  Spec (.of (WittVector p k))

def thickeningIdeal (p : ℕ) (k : Type u) [Field k] [Fact p.Prime] :
    Ideal (WittVector p k) :=
  Ideal.span {((p : WittVector p k) ^ 2)}

abbrev WittThickening (p : ℕ) (k : Type u) [Field k] [Fact p.Prime] : Scheme.{u} :=
  Spec (.of (WittVector p k ⧸ thickeningIdeal p k))

def thickeningMap (p : ℕ) (k : Type u) [Field k] [Fact p.Prime] :
    WittThickening p k ⟶ WittBase p k :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (thickeningIdeal p k)))

def residueMap (p : ℕ) (k : Type u) [Field k] [Fact p.Prime] [CharP k p] :
    Spec (.of k) ⟶ WittThickening p k :=
  Spec.map (CommRingCat.ofHom
    (Ideal.Quotient.lift (thickeningIdeal p k) WittVector.constantCoeff (by
      intro a ha
      apply (Ideal.span_le.mpr ?_ : thickeningIdeal p k ≤ RingHom.ker
        (WittVector.constantCoeff : WittVector p k →+* k)) ha
      intro b hb
      simp only [Set.mem_singleton_iff] at hb
      subst b
      change WittVector.constantCoeff ((p : WittVector p k) ^ 2) = (0 : k)
      rw [map_pow, map_natCast, CharP.cast_eq_zero k p, zero_pow (by decide)])))

def genericMap (p : ℕ) (k : Type u) [Field k] [Fact p.Prime] :
    Spec (.of (Localization.Away (p : WittVector p k))) ⟶ WittBase p k :=
  Spec.map (CommRingCat.ofHom (algebraMap _ _))

def modelIdeal (p : ℕ) (k : Type u) [Field k] [Fact p.Prime] (d : ℕ) :
    Ideal (MvPolynomial (Fin (d + 1)) (WittVector p k)) :=
  Ideal.span {((∏ i : Fin (d + 1), MvPolynomial.X i) - MvPolynomial.C (p : WittVector p k))}

def modelMap (p : ℕ) (k : Type u) [Field k] [Fact p.Prime] (d : ℕ) :
    Spec (.of (MvPolynomial (Fin (d + 1)) (WittVector p k) ⧸ modelIdeal p k d)) ⟶
      WittBase p k :=
  Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk (modelIdeal p k d)).comp MvPolynomial.C))

/-- The étale neighbourhood and the smooth product chart are taken over the Witt base. -/
def Semistable {p : ℕ} {k : Type u} [Field k] [Fact p.Prime]
    {X : Scheme.{u}} (f : X ⟶ WittBase p k) : Prop :=
  IsProper f ∧ (∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)) ∧
    ∀ x : X, ∃ (U : Scheme.{u}) (a : U ⟶ X) (v : U) (d : ℕ)
      (b : U ⟶ Spec (.of (MvPolynomial (Fin (d + 1)) (WittVector p k) ⧸ modelIdeal p k d))),
      Etale a ∧ a v = x ∧ Smooth b ∧ a ≫ f = b ≫ modelMap p k d

abbrev EtaleMonoidPresheaf (X : Scheme.{u}) :=
  X.Etaleᵒᵖ ⥤ CommMonCat.{u+1}

def etaleDomain (X : Scheme.{u}) : X.Etale ⥤ Scheme.{u} :=
  Scheme.Etale.forget X ⋙ Over.forget X

abbrev etaleProperty : MorphismProperty Scheme.{u} := @Etale

def etaleBaseChange {X Y : Scheme.{u}} (i : Y ⟶ X) : X.Etale ⥤ Y.Etale := by
  change etaleProperty.Over ⊤ X ⥤ etaleProperty.Over ⊤ Y
  exact MorphismProperty.Over.pullback (P := etaleProperty) ⊤ i

def sectionValues : Scheme.{u}ᵒᵖ ⥤ CommMonCat.{u+1} :=
  Scheme.Γ ⋙ forget₂ CommRingCat CommMonCat ⋙ CommMonCat.uliftFunctor.{u+1,u}

def sectionsMonoid (X : Scheme.{u}) : EtaleMonoidPresheaf X :=
  (etaleDomain X).op ⋙ sectionValues

def etaleChangeProjection {X Y : Scheme.{u}} (i : Y ⟶ X) :
    etaleBaseChange i ⋙ etaleDomain Y ⟶ etaleDomain X where
  app U := pullback.fst U.hom i
  naturality {U V} g := by
    change pullback.lift (pullback.fst U.hom i ≫ g.left) (pullback.snd U.hom i) _ ≫
      pullback.fst V.hom i = pullback.fst U.hom i ≫ g.left
    exact pullback.lift_fst _ _ _

def restriction {X Y : Scheme.{u}} (i : Y ⟶ X) :
    sectionsMonoid X ⟶ (etaleBaseChange i).op ⋙ sectionsMonoid Y := by
  let b := etaleBaseChange i
  let d := etaleDomain Y
  let e := etaleDomain X
  let α : e.op ⟶ (b ⋙ d).op := NatTrans.op (etaleChangeProjection i)
  let β : e.op ⋙ sectionValues ⟶ (b ⋙ d).op ⋙ sectionValues :=
    Functor.whiskerRight α sectionValues
  let γ : (b ⋙ d).op ⋙ sectionValues ⟶ (b.op ⋙ d.op) ⋙ sectionValues :=
    Functor.whiskerRight (Functor.opComp b d).hom sectionValues
  let δ := (Functor.associator b.op d.op sectionValues).hom
  change e.op ⋙ sectionValues ⟶ b.op ⋙ (d.op ⋙ sectionValues)
  exact β ≫ γ ≫ δ

def unitsInclusion {X : Scheme.{u}} (P : EtaleMonoidPresheaf X) :
    P ⋙ CommMonCat.units ⋙ forget₂ CommGrpCat CommMonCat ⟶ P :=
  Functor.whiskerLeft P CommGrpCat.forget₂CommMonAdj.counit

/-- Sections of the structure sheaf whose restriction along `j` is a unit. -/
def divisorialMonoid {X G : Scheme.{u}} (j : G ⟶ X) : EtaleMonoidPresheaf X :=
  pullback (restriction j)
    (Functor.whiskerLeft (etaleBaseChange j).op (unitsInclusion (sectionsMonoid G)))

def divisorialMap {X G : Scheme.{u}} (j : G ⟶ X) :
    divisorialMonoid j ⟶ sectionsMonoid X :=
  pullback.fst (restriction j)
    (Functor.whiskerLeft (etaleBaseChange j).op (unitsInclusion (sectionsMonoid G)))

/-- Presheaf inverse image with its map to the multiplicative structure presheaf. -/
def prelogPullback {X Y G : Scheme.{u}} (j : G ⟶ X) (i : Y ⟶ X) :
    (etaleBaseChange i).op.lan.obj (divisorialMonoid j) ⟶ sectionsMonoid Y :=
  ((etaleBaseChange i).op.lanAdjunction CommMonCat.{u+1}).homEquiv
    (divisorialMonoid j) (sectionsMonoid Y) |>.symm (divisorialMap j ≫ restriction i)

/-- Replace the preimage of the units by the units and sheafify the pushout. -/
def associatedLog {Y : Scheme.{u}} {P : EtaleMonoidPresheaf Y}
    (a : P ⟶ sectionsMonoid Y) :
    Sheaf Y.smallEtaleTopology CommMonCat.{u+1} :=
  (presheafToSheaf Y.smallEtaleTopology CommMonCat.{u+1}).obj
    (pushout (pullback.fst a (unitsInclusion (sectionsMonoid Y)))
             (pullback.snd a (unitsInclusion (sectionsMonoid Y))))

def associatedLogMap {Y : Scheme.{u}} {P : EtaleMonoidPresheaf Y}
    (a : P ⟶ sectionsMonoid Y) :
    associatedLog a ⟶
      (presheafToSheaf Y.smallEtaleTopology CommMonCat.{u+1}).obj (sectionsMonoid Y) :=
  (presheafToSheaf Y.smallEtaleTopology CommMonCat.{u+1}).map
    (pushout.desc a (unitsInclusion (sectionsMonoid Y)) pullback.condition)

/-- An isomorphism of the two pulled-back log structures on the common special fibre. -/
def LogSpecialFibreAgreement {X X' Y G G' : Scheme.{u}}
    (j : G ⟶ X) (j' : G' ⟶ X') (i : Y ⟶ X) (i' : Y ⟶ X') : Prop :=
  ∃ e : associatedLog (prelogPullback j i) ≅ associatedLog (prelogPullback j' i'),
    e.hom ≫ associatedLogMap (prelogPullback j' i') = associatedLogMap (prelogPullback j i)

/--
ChrisLazda asked this question at https://mathoverflow.net/questions/222453.

The divisorial log structure pulled back to the special fibre of a semistable
Witt-vector scheme is determined by its reduction modulo the square of the prime.
An isomorphism over the truncated Witt base identifies the two log structures
over the induced identification of their special fibres.

The question specifies a regular proper scheme that is étale locally smooth
over the product chart. Here regularity is expressed on the local rings, and
the chart has `d + 1` variables for `d : ℕ` to index all positive chart sizes.
The question defines the log structure by functions invertible off the
special fibre. This uses the small étale site and the complement obtained by
inverting `p`. Its pullback is formed by inverse image followed by the
associated log structure construction.

The question says the log scheme depends on the reduction over `W/(p²)`.
The two special fibres are viewed on the same scheme via base change of an
isomorphism over `W/(p²)`. The log isomorphism commutes with the maps to its
multiplicative structure sheaf. The special fibre uses the Witt constant
coefficient map to the perfect residue field.

Hyodo–Kato state this dependence in §1.7. Nakayama proves Illusie's
proposition in Appendix (A.4) of Nearby cycles for log smooth families,
https://doi.org/10.1023/A:1000327225021.

For the one-variable chart over the prime field, an arithmetic check at
`p = 2, 3, 5` enumerated the divisors of `p` in `ℤ/(p²)` and compared them
with the nonzero residues. For each nonunit divisor, all lifts to
`ℤ/(p³)` gave the same quotient by `p` modulo `p`.
For the nodal chart `(ℤ/(p²))[x,y]/(xy-p)` at `p = 2, 3`, multiplication by
`x`, `y`, and `p` was checked on every coefficient vector supported on
`1,x,y,x²,y²`. Every vector annihilated by one of these elements had all
coefficients divisible by `p`.

Not stated here: the follow-up request for a chart description and an explanation
of gluing from the special fibre alone, which motivate the dependence claim.
-/
theorem main : ∀ (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [PerfectRing k p]
    {X X' : Scheme.{u}} (f : X ⟶ WittBase p k) (f' : X' ⟶ WittBase p k)
    (_ : Semistable f) (_ : Semistable f')
    (e : Over.mk (pullback.snd f (thickeningMap p k)) ≅
      Over.mk (pullback.snd f' (thickeningMap p k))),
    let Y := pullback (pullback.snd f (thickeningMap p k)) (residueMap p k)
    let i₂ : Y ⟶ pullback f (thickeningMap p k) := pullback.fst _ _
    LogSpecialFibreAgreement
      (pullback.fst f (genericMap p k)) (pullback.fst f' (genericMap p k))
      (i₂ ≫ pullback.fst f (thickeningMap p k))
      (i₂ ≫ e.hom.left ≫ pullback.fst f' (thickeningMap p k)) := by
  sorry

end

end OMA.S_mo_222453
