import Mathlib

/-!
# Grassmannian of vector bundles with determinant being a square

Nanjun Yang, https://mathoverflow.net/questions/362480
Credit: @evnsnclr

For fixed natural numbers r and n, does a scheme represent the functor of
rank n vector bundles with a surjection from the trivial rank r bundle and
an isomorphism from the determinant to the tensor square of a line bundle?

In the displayed definition of F, the arrow from the trivial bundle is part
of the quotient data, as for a Grassmannian. The target of θ is formed with
an actual line bundle representing the indicated Picard class. Isomorphisms
of families preserve the quotient and commute with θ through the determinant
and the tensor square of the line bundle isomorphism. The phrase «suppose X
is a scheme» gives all schemes as test objects, with pullback along scheme
morphisms. Representability is expressed by a universal family and a unique
classifying morphism for each test family. The displayed ranks r and n are
arbitrary fixed natural numbers. The obstruction already occurs with
0 < n < r.

The numerical control enumerated the image of the projection from F₃³ to
F₃² and confirmed that it has all nine elements. For this quotient and the trivial root line,
the two choices of θ differing by −1 are inequivalent over F₃, where the
only nonzero square is 1. Enumerating F₃[t]/(t² + 1) gives t and −t as
square roots of −1, making the choices isomorphic after that base change.
A representable functor is separated for this faithfully flat cover.

The determinant is the sheafification of the sectionwise top exterior power.
The tensor square is the sheafification of the sectionwise tensor square.
-/

namespace OMA.S_mo_362480

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

universe u

variable {X Y : Scheme.{u}}

noncomputable abbrev free (X : Scheme.{u}) (k : ℕ) : X.Modules :=
  SheafOfModules.free (ULift.{u} (Fin k))

def HasRank (E : X.Modules) (k : ℕ) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
    Nonempty (E.restrict U.ι ≅ free U.toScheme k)

section ExteriorPower

variable {C : Type*} [Category* C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}

noncomputable def wedgeRestriction (E : PresheafOfModules.{u} (R ⋙ forget₂ _ RingCat)) (n : ℕ)
    {U V : Cᵒᵖ} (i : U ⟶ V) :
    (E.obj U).exteriorPower n ⟶
      (ModuleCat.restrictScalars (R.map i).hom).obj
        ((E.obj V).exteriorPower n) :=
  let w := ModuleCat.exteriorPower.mk (M := E.obj V) (n := n)
  ModuleCat.exteriorPower.desc {
    toFun := fun s ↦ w (E.restrictₛₗ i ∘ s)
    map_update_add' := by
      intro _ s j a b
      change w (E.restrictₛₗ i ∘ Function.update s j (a + b)) = _
      simp only [Function.comp_update, map_add]
      exact w.map_update_add _ _ _ _
    map_update_smul' := by
      intro _ s j a b
      change w (E.restrictₛₗ i ∘ Function.update s j (a • b)) =
        (R.map i a) • w (E.restrictₛₗ i ∘ Function.update s j b)
      rw [Function.comp_update, Function.comp_update, map_smulₛₗ]
      exact w.map_update_smul _ _ _ _
    map_eq_zero_of_eq' := by
      intro s j k h hne
      exact w.map_eq_zero_of_eq _ (congrArg (E.restrictₛₗ i) h) hne }

noncomputable def wedgePresheaf (E : PresheafOfModules.{u} (R ⋙ forget₂ _ RingCat)) (n : ℕ) :
    PresheafOfModules.{u} (R ⋙ forget₂ _ RingCat) := by
  have onWedge {U V : Cᵒᵖ} (i : U ⟶ V) (s : Fin n → E.obj U) :
      wedgeRestriction (R := R) E n i (ModuleCat.exteriorPower.mk s) =
        ModuleCat.exteriorPower.mk (M := E.obj V) (E.restrictₛₗ i ∘ s) :=
    ModuleCat.exteriorPower.desc_mk _ _
  refine { obj := fun U ↦ (E.obj U).exteriorPower n
           map := fun i ↦ wedgeRestriction (R := R) E n i
           map_id := ?_
           map_comp := ?_ }
  · intro U
    apply ModuleCat.exteriorPower.hom_ext
    ext s
    change wedgeRestriction (R := R) E n (𝟙 U) (ModuleCat.exteriorPower.mk s) =
      ModuleCat.exteriorPower.mk s
    erw [onWedge]
    exact congrArg (ModuleCat.exteriorPower.mk (M := E.obj U)) (funext fun k ↦ by
      change E.map (𝟙 U) (s k) = s k
      rw [E.map_id]
      rfl)
  · intro U V W i j
    apply ModuleCat.exteriorPower.hom_ext
    ext s
    change wedgeRestriction (R := R) E n (i ≫ j) (ModuleCat.exteriorPower.mk s) =
      wedgeRestriction (R := R) E n j (wedgeRestriction (R := R) E n i (ModuleCat.exteriorPower.mk s))
    erw [onWedge, onWedge, onWedge]
    exact congrArg (ModuleCat.exteriorPower.mk (M := E.obj W))
      (funext fun k ↦ E.map_comp_apply i j (s k))

end ExteriorPower

noncomputable abbrev sheafify (X : Scheme.{u}) :
    X.PresheafOfModules ⥤ X.Modules :=
  PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)

noncomputable abbrev determinant (E : X.Modules) (n : ℕ) : X.Modules :=
  (sheafify X).obj (wedgePresheaf (R := X.presheaf) E.val n)

noncomputable abbrev squarePresheaf (L : X.Modules) : X.PresheafOfModules :=
  PresheafOfModules.Monoidal.tensorObj (R := X.presheaf) L.val L.val

noncomputable abbrev square (L : X.Modules) : X.Modules :=
  (sheafify X).obj (squarePresheaf L)

noncomputable def sheafifySection (P : X.PresheafOfModules) (U : X.Opens)
    (s : P.obj (.op U)) : ((sheafify X).obj P).val.obj (.op U) :=
  ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app P).app
    (.op U) s

noncomputable def wedgeSection {E : X.Modules} {n : ℕ} (U : X.Opens)
    (s : Fin n → E.val.obj (.op U)) : (determinant E n).val.obj (.op U) :=
  sheafifySection (wedgePresheaf (R := X.presheaf) E.val n) U (exteriorPower.ιMulti (Γ(X, U)) n s)

noncomputable def tensorSection {L : X.Modules} (U : X.Opens)
    (a b : L.val.obj (.op U)) : (square L).val.obj (.op U) :=
  sheafifySection (squarePresheaf L) U (a ⊗ₜ[Γ(X, U)] b)

structure Family (X : Scheme.{u}) (r n : ℕ) where
  E : X.Modules
  q : free X r ⟶ E
  quotient : Epi q
  rank : HasRank E n
  L : X.Modules
  line : HasRank L 1
  θ : determinant E n ≅ square L

noncomputable def adjunct {f : X ⟶ Y} {M : Y.Modules} {N : X.Modules}
    (a : (Scheme.Modules.pullback f).obj M ⟶ N) :
    M ⟶ (Scheme.Modules.pushforward f).obj N :=
  (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv M N a

noncomputable def freeToPushforward (f : X ⟶ Y) (r : ℕ) :
    free Y r ⟶ (Scheme.Modules.pushforward f).obj (free X r) :=
  SheafOfModules.mapFree (SheafOfModules.pushforward f.toRingCatSheafHom)
    (ULift.{u} (Fin r)) (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom)

/-- The pullback of A along f is isomorphic to B as a family. The last two
equations express compatibility on pure tensors and pure wedges. -/
def IsPullback {r n : ℕ} (f : X ⟶ Y) (A : Family Y r n) (B : Family X r n) : Prop :=
  ∃ (e : (Scheme.Modules.pullback f).obj A.E ≅ B.E)
    (l : (Scheme.Modules.pullback f).obj A.L ≅ B.L)
    (t : square A.L ⟶ (Scheme.Modules.pushforward f).obj (square B.L)),
    A.q ≫ adjunct e.hom = freeToPushforward f r ≫ (Scheme.Modules.pushforward f).map B.q ∧
    (∀ (U : Y.Opens) (a b : A.L.val.obj (.op U)),
      t.val.app (.op U) (tensorSection U a b) =
        tensorSection (f ⁻¹ᵁ U) ((adjunct l.hom).val.app (.op U) a)
          ((adjunct l.hom).val.app (.op U) b)) ∧
    ∀ (U : Y.Opens) (s : Fin n → A.E.val.obj (.op U)),
      t.val.app (.op U) (A.θ.hom.val.app (.op U) (wedgeSection U s)) =
        B.θ.hom.val.app (.op (f ⁻¹ᵁ U))
          (wedgeSection (f ⁻¹ᵁ U) (fun j ↦ (adjunct e.hom).val.app (.op U) (s j)))

theorem main : ∀ r n : ℕ,
    ∃ (Y : Scheme.{u}) (A : Family Y r n),
      ∀ (X : Scheme.{u}) (B : Family X r n), ∃! f : X ⟶ Y, IsPullback f A B := by
  sorry

end OMA.S_mo_362480
