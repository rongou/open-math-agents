import Mathlib

/-!
# Closed subschemes and the analytification functor

MathOverflow https://mathoverflow.net/questions/127218, asked by Richard.

For a closed subscheme of a finite-type scheme over the complex numbers, the induced
map on analytifications is a homeomorphism onto its image and the map on structure
sheaves is surjective as a sheaf map.

The sentence beginning “Let X be a scheme of finite type” is modeled by a
finite-type map to Spec ℂ and Mathlib's closed immersion predicate. The ideal
defining the closed subscheme is determined by that immersion. The phrase
“associated analytic spaces” uses the universal property over ℂ, with analytic
charts given by common zero sets and quotient rings of holomorphic germs.
This includes nonreduced schemes and imposes no separation hypothesis.
The universal property and the finite-equation chart convention are given in
Section 3.1 of https://achinger.impan.pl/pi1/notes.pdf.
The phrase “induced map” denotes the unique factorization of the composite
from the source analytification to the target scheme. The two analytifications
are supplied by their defining universal property. In the first question,
“homeomorphism on its image” means a topological embedding and “epimorphism”
means a locally surjective morphism of sheaves.

Controls used exact rational arithmetic. For the reduced subscheme cut out
by t(t − 1), five integer samples were compared with the expected zero set
{0, 1}. For the subscheme cut out by t², truncation to degree one was compared
with the expected constant and linear coefficients for 25 input pairs, and
multiplication by t² was checked to give zero after truncation.

Not stated here: The second question asks for identification of the ideal
sheaf with the analytification of the algebraic ideal. This statement isolates
the first question.
-/

namespace OMA.S_mo_127218

open CategoryTheory Opposite AlgebraicGeometry Topology TopologicalSpace

noncomputable abbrev complexAffine (n : ℕ) : TopCat := TopCat.of (Fin n → ℂ)

def holomorphicSections {n : ℕ} (U : Opens (complexAffine n)) : Subring (U → ℂ) where
  carrier := { f | ∃ g : (Fin n → ℂ) → ℂ, AnalyticOnNhd ℂ g (U : Set (Fin n → ℂ)) ∧
    ∀ x : U, g x = f x }
  zero_mem' := ⟨fun _ ↦ 0, analyticOnNhd_const, fun _ ↦ rfl⟩
  one_mem' := ⟨fun _ ↦ 1, analyticOnNhd_const, fun _ ↦ rfl⟩
  add_mem' := by
    rintro f g ⟨F, hF, hF_eq⟩ ⟨G, hG, hG_eq⟩
    exact ⟨F + G, hF.add hG, fun x ↦ congrArg₂ (· + ·) (hF_eq x) (hG_eq x)⟩
  mul_mem' := by
    rintro f g ⟨F, hF, hF_eq⟩ ⟨G, hG, hG_eq⟩
    exact ⟨F * G, hF.mul hG, fun x ↦ congrArg₂ (· * ·) (hF_eq x) (hG_eq x)⟩
  neg_mem' := by
    rintro f ⟨F, hF, hF_eq⟩
    exact ⟨-F, hF.neg, fun x ↦ congrArg Neg.neg (hF_eq x)⟩

def holomorphicRestrict {n : ℕ} {U V : Opens (complexAffine n)} (h : U ≤ V) :
    holomorphicSections V →+* holomorphicSections U where
  toFun f := ⟨fun x ↦ f.val ⟨x, h x.property⟩, by
    obtain ⟨F, hF, hF_eq⟩ := f.property
    exact ⟨F, hF.mono h, fun x ↦ hF_eq ⟨x, h x.property⟩⟩⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

noncomputable def holomorphicSpace (n : ℕ) : PresheafedSpace CommRingCat.{0} where
  carrier := complexAffine n
  presheaf :=
    { obj := fun U ↦ CommRingCat.of (holomorphicSections U.unop)
      map := fun f ↦ CommRingCat.ofHom (holomorphicRestrict (leOfHom f.unop))
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }

noncomputable def holomorphicConstants (n : ℕ) :
    CommRingCat.of ℂ ⟶ PresheafedSpace.Γ.obj (op (holomorphicSpace n)) :=
  CommRingCat.ofHom
    { toFun := fun c ↦ ⟨fun _ ↦ c, ⟨fun _ ↦ c, analyticOnNhd_const, fun _ ↦ rfl⟩⟩
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun _ _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }

abbrev Scalars (X : LocallyRingedSpace.{0}) :=
  CommRingCat.of ℂ ⟶ LocallyRingedSpace.Γ.obj (op X)

def IsComplexAnalytic (X : LocallyRingedSpace.{0}) (a : Scalars X) : Prop :=
  ∀ x : X, ∃ (V : Opens X.toTopCat) (_hx : x ∈ V) (n r : ℕ)
      (U : Opens (complexAffine n)) (g : Fin r → holomorphicSections U)
      (j : (X.restrict (Opens.isOpenEmbedding V)).toPresheafedSpace ⟶ holomorphicSpace n),
    IsEmbedding j.base ∧
    (∀ z : complexAffine n, z ∈ Set.range j.base ↔ ∃ hz : z ∈ U, ∀ k, (g k).val ⟨z, hz⟩ = 0) ∧
    (∀ y : (X.restrict (Opens.isOpenEmbedding V)).toPresheafedSpace,
      ∃ hy : j.base y ∈ U, Function.Surjective (j.stalkMap y) ∧
        RingHom.ker (j.stalkMap y).hom =
          Ideal.span (Set.range fun k ↦
            (holomorphicSpace n).presheaf.germ U (j.base y) hy (g k))) ∧
    holomorphicConstants n ≫ PresheafedSpace.Γ.map j.op =
      a ≫ LocallyRingedSpace.Γ.map (X.ofRestrict (Opens.isOpenEmbedding V)).op

def IsOverComplex {X Y : LocallyRingedSpace.{0}} (a : Scalars X) (b : Scalars Y)
    (f : X ⟶ Y) : Prop :=
  b ≫ LocallyRingedSpace.Γ.map f.op = a

structure Analytification (X : LocallyRingedSpace.{0}) (a : Scalars X) where
  space : LocallyRingedSpace.{0}
  constants : Scalars space
  analytic : IsComplexAnalytic space constants
  comparison : space ⟶ X
  overComplex : IsOverComplex constants a comparison
  universal : ∀ (T : LocallyRingedSpace.{0}) (t : Scalars T), IsComplexAnalytic T t →
    ∀ (f : T ⟶ X), IsOverComplex t a f →
      ∃! g : T ⟶ space, IsOverComplex t constants g ∧ g ≫ comparison = f

noncomputable def Analytification.map
    {X Y : LocallyRingedSpace.{0}} {a : Scalars X} {b : Scalars Y}
    (A : Analytification X a) (B : Analytification Y b)
    (f : X ⟶ Y) (hf : IsOverComplex a b f) : A.space ⟶ B.space :=
  (B.universal A.space A.constants A.analytic (A.comparison ≫ f) (by
    unfold IsOverComplex at *
    rw [op_comp, Functor.map_comp, ← Category.assoc, hf]
    exact A.overComplex)).exists.choose

noncomputable abbrev complexPoint : Scheme.{0} := Spec (CommRingCat.of ℂ)

noncomputable def schemeScalars {X : Scheme.{0}} (p : X ⟶ complexPoint) :
    Scalars X.toLocallyRingedSpace :=
  toSpecΓ (CommRingCat.of ℂ) ≫ LocallyRingedSpace.Γ.map p.toLRSHom.op

def analyticImmersion {X Y : LocallyRingedSpace.{0}} (f : X ⟶ Y) : Prop :=
  IsEmbedding f.base ∧ TopCat.Presheaf.IsLocallySurjective f.c

theorem main :
    ∀ (X Y : Scheme.{0}) (p : X ⟶ complexPoint) [LocallyOfFiniteType p] [QuasiCompact p]
      (i : Y ⟶ X) [IsClosedImmersion i]
      (A : Analytification X.toLocallyRingedSpace (schemeScalars p))
      (B : Analytification Y.toLocallyRingedSpace (schemeScalars (i ≫ p))),
    analyticImmersion (B.map A i.toLRSHom (by
      exact (Category.assoc (toSpecΓ (CommRingCat.of ℂ)) _ _).trans
        (congrArg (toSpecΓ (CommRingCat.of ℂ) ≫ ·)
          (LocallyRingedSpace.Γ.map_comp p.toLRSHom.op i.toLRSHom.op).symm))) := by
  sorry

end OMA.S_mo_127218
