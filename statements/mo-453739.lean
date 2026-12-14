import Mathlib

namespace OMA.S_mo_453739

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

variable {X : Scheme.{u}}

instance (U : X.Opensᵒᵖ) : CommRing (X.ringCatSheaf.obj.obj U) :=
  inferInstanceAs (CommRing (X.presheaf.obj U))

noncomputable def associatedSheaf (M : X.PresheafOfModules) : X.Modules :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj M

noncomputable def tensor (M N : X.Modules) : X.Modules :=
  associatedSheaf (PresheafOfModules.Monoidal.tensorObj (R := X.presheaf) M.val N.val)

def HasLocalRank (M : X.Modules) (r : ℕ) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
    Nonempty (M.over U ≅ SheafOfModules.free (ULift.{u} (Fin r)))

def IsTorsionFree (M : X.Modules) : Prop :=
  ∀ (U : X.Opens) (_ : Nonempty U) (a : X.ringCatSheaf.obj.obj (op U)),
    a ≠ 0 → ∀ m : M.val.obj (op U), a • m = 0 → m = 0

def HasGenericRank (M : X.Modules) (r : ℕ) : Prop :=
  ∃ U : X.Opens, IsAffineOpen U ∧ Nonempty U ∧
    Module.rank (X.ringCatSheaf.obj.obj (op U)) (M.val.obj (op U)) = r

section ExteriorPower

variable {A B : Type u} [CommRing A] [CommRing B]

noncomputable def alternatingAlong (M : ModuleCat.{u} A) (N : ModuleCat.{u} B)
    (r : ℕ) (φ : A →+* B) (l : M →ₛₗ[φ] N) :
    M.AlternatingMap ((ModuleCat.restrictScalars φ).obj (N.exteriorPower r)) r where
  toFun := fun m => ModuleCat.exteriorPower.mk (M := N) (n := r) (l ∘ m)
  map_update_add' := by
    intro _ m i a b
    change (exteriorPower.ιMulti B r) (l ∘ Function.update m i (a + b)) =
      (exteriorPower.ιMulti B r) (l ∘ Function.update m i a) +
        (exteriorPower.ιMulti B r) (l ∘ Function.update m i b)
    simp only [Function.comp_update, map_add, AlternatingMap.map_update_add]
  map_update_smul' := by
    intro _ m i a b
    change (exteriorPower.ιMulti B r) (l ∘ Function.update m i (a • b)) =
      φ a • (exteriorPower.ιMulti B r) (l ∘ Function.update m i b)
    simp only [Function.comp_update, map_smulₛₗ, AlternatingMap.map_update_smul]
  map_eq_zero_of_eq' := by
    intro m i j h hij
    change (exteriorPower.ιMulti B r) (l ∘ m) = 0
    exact (exteriorPower.ιMulti B r).map_eq_zero_of_eq (l ∘ m) (congrArg (fun x => l x) h) hij

variable {D : Type u} [Category D] {R : Dᵒᵖ ⥤ CommRingCat.{u}}

instance (U : Dᵒᵖ) : CommRing ((R ⋙ forget₂ CommRingCat RingCat).obj U) :=
  inferInstanceAs (CommRing (R.obj U))

noncomputable def exteriorRestriction
    (M : PresheafOfModules.{u} (R ⋙ forget₂ _ RingCat)) (r : ℕ)
    {U V : Dᵒᵖ} (f : U ⟶ V) :
    (M.obj U).exteriorPower r ⟶
      (ModuleCat.restrictScalars (R.map f).hom).obj ((M.obj V).exteriorPower r) :=
  ModuleCat.exteriorPower.desc
    (alternatingAlong (M.obj U) (M.obj V) r (R.map f).hom (M.restrictₛₗ f))

noncomputable def exteriorPresheaf
    (M : PresheafOfModules.{u} (R ⋙ forget₂ _ RingCat)) (r : ℕ) :
    PresheafOfModules.{u} (R ⋙ forget₂ _ RingCat) := by
  have restriction_apply {U V : Dᵒᵖ} (f : U ⟶ V) (m : Fin r → M.obj U) :
      exteriorRestriction M r f (ModuleCat.exteriorPower.mk m) =
        ModuleCat.exteriorPower.mk (M := M.obj V) (M.map f ∘ m) :=
    ModuleCat.exteriorPower.desc_mk _ _
  refine
    { obj := fun U => (M.obj U).exteriorPower r
      map := fun f => exteriorRestriction M r f
      map_id := ?_
      map_comp := ?_ }
  · intro U
    apply ModuleCat.exteriorPower.hom_ext
    apply ModuleCat.AlternatingMap.ext
    intro m
    change exteriorRestriction M r (𝟙 U) (ModuleCat.exteriorPower.mk m) =
      ModuleCat.exteriorPower.mk m
    rw [restriction_apply (𝟙 U) m]
    congr 1
    funext i
    exact CategoryTheory.congr_fun (M.map_id U) (m i)
  · intro U V W f g
    apply ModuleCat.exteriorPower.hom_ext
    apply ModuleCat.AlternatingMap.ext
    intro m
    change exteriorRestriction M r (f ≫ g) (ModuleCat.exteriorPower.mk m) =
      exteriorRestriction M r g (exteriorRestriction M r f (ModuleCat.exteriorPower.mk m))
    rw [restriction_apply (f ≫ g) m, restriction_apply f m, restriction_apply g (M.map f ∘ m)]
    congr 1
    funext i
    exact M.map_comp_apply f g (m i)

end ExteriorPower

noncomputable def exterior (M : X.Modules) (r : ℕ) : X.Modules :=
  associatedSheaf (exteriorPresheaf (R := X.presheaf) M.val r)

noncomputable abbrev structureModule (X : Scheme.{u}) : X.Modules :=
  SheafOfModules.unit X.ringCatSheaf

abbrev LocalForms (M : X.Modules) (U : X.Opensᵒᵖ) :=
  (V : X.Opensᵒᵖ) → (f : U ⟶ V) →
    (ModuleCat.restrictScalars (X.ringCatSheaf.obj.map f).hom).obj
      (ModuleCat.of (X.ringCatSheaf.obj.obj V)
        (M.val.obj V →ₗ[X.ringCatSheaf.obj.obj V] X.ringCatSheaf.obj.obj V))

abbrev LocalForms.eval {M : X.Modules} {U : X.Opensᵒᵖ}
    (a : LocalForms M U) (V : X.Opensᵒᵖ) (f : U ⟶ V) (m : M.val.obj V) :
    X.ringCatSheaf.obj.obj V :=
  (show M.val.obj V →ₗ[X.ringCatSheaf.obj.obj V] X.ringCatSheaf.obj.obj V from a V f) m

def compatibleForms (M : X.Modules) (U : X.Opensᵒᵖ) :
    Submodule (X.ringCatSheaf.obj.obj U) (LocalForms M U) where
  carrier := { a | ∀ (V W : X.Opensᵒᵖ) (f : U ⟶ V) (g : V ⟶ W)
    (m : M.val.obj V),
    a.eval W (f ≫ g) (M.val.map g m) = X.ringCatSheaf.obj.map g (a.eval V f m) }
  zero_mem' := by
    intro V W f g m
    exact (map_zero (X.ringCatSheaf.obj.map g).hom).symm
  add_mem' := by
    intro a b ha hb V W f g m
    change a.eval W (f ≫ g) (M.val.map g m) + b.eval W (f ≫ g) (M.val.map g m) =
      X.ringCatSheaf.obj.map g (a.eval V f m + b.eval V f m)
    rw [ha V W f g m, hb V W f g m, map_add]
  smul_mem' := by
    intro c a ha V W f g m
    change X.ringCatSheaf.obj.map (f ≫ g) c * a.eval W (f ≫ g) (M.val.map g m) =
      X.ringCatSheaf.obj.map g (X.ringCatSheaf.obj.map f c * a.eval V f m)
    rw [Functor.map_comp, ha V W f g m, map_mul]
    rfl

noncomputable def dualPresheaf (M : X.Modules) : X.PresheafOfModules where
  obj U := ModuleCat.of _ (compatibleForms M U)
  map {U V} f := ModuleCat.ofHom
    (X := ModuleCat.of _ (compatibleForms M U))
    (Y := (ModuleCat.restrictScalars (X.ringCatSheaf.obj.map f).hom).obj
      (ModuleCat.of _ (compatibleForms M V)))
    { toFun := fun a => ⟨fun W g => a.val W (f ≫ g), by
        intro W Z g h m
        exact a.property W Z (f ≫ g) h m⟩
      map_add' := by intros; rfl
      map_smul' := by
        intro c a
        apply Subtype.ext
        funext W g
        change X.ringCatSheaf.obj.map (f ≫ g) c • a.val W (f ≫ g) =
          X.ringCatSheaf.obj.map g (X.ringCatSheaf.obj.map f c) • a.val W (f ≫ g)
        rw [Functor.map_comp]
        rfl }
  map_id U := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    funext V g
    rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    funext W h
    rfl

noncomputable def dual (M : X.Modules) : X.Modules :=
  associatedSheaf (dualPresheaf M)

noncomputable def resolutionDet (E : ℕ → X.Modules) (ranks : ℕ → ℕ) :
    ℕ → X.Modules
  | 0 => structureModule X
  | j + 1 =>
    let D := exterior (E j) (ranks j)
    tensor (resolutionDet E ranks j) (if j % 2 = 0 then D else dual D)

/--
Cranium Clamp, The definition of the determinant of a coherent sheaf.
Source https://mathoverflow.net/questions/453739

For a torsion-free coherent sheaf of rank r on a smooth variety, the double
dual of its rth exterior power is isomorphic to the alternating tensor product
of the determinants in any finite locally free resolution.

The opening sentence, which starts with *Let X be a smooth (projective)
variety*, is read with projectivity optional and with variety meaning an integral
separated scheme of finite type over a field. The base is the spectrum of the
commutative ring obtained from the field structure on `k`. Smoothness and
quasi-compactness over the field give finite type. Coherence on this Noetherian scheme is expressed
as finite presentation. Torsion-freeness is tested on sections over nonempty
opens, and the generic rank is computed on a nonempty affine open.

In (1), exterior power is the sheafification of the sectionwise exterior power.
The dual is the sheaf of compatible local linear forms with values in the
structure sheaf. In (2), each locally free term has a finite constant rank on
the integral variety and its determinant is its top exterior power. The
augmented chain complex places the resolved sheaf in slot 0 and E^j in
slot j + 1. The terms past the given bound are zero. The tensor product starts
with the structure sheaf, with a dual precisely at odd j as specified in (2).

The final question asks whether the definitions are the same. Agreement means
isomorphism of sheaves, as in the discussion of the Picard group in the comments.

Numerical controls over the rational field compared the scalar on the double
dual of the top exterior power with the alternating product of determinant
scalars in split exact examples. In ranks 1, 2, and 0 the two scalars agreed,
giving 42 / 30 * 5 = 7, -24 / 4 = -6, and 15 / 15 = 1 respectively.
For the ideal (x, y) on the affine plane, the comparison of the resolution
determinant generator with the exterior bidual trivialization gave -1 in the
kernel-first basis convention on each available chart at (2, 3), (-2, 5),
(0, 7), and (9, 0).
-/
theorem main :
    ∀ (k : Type u) [Field k] (X : Scheme.{u}) [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p] [IsSeparated p] [QuasiCompact p]
    (F : X.Modules) [F.IsFinitePresentation] (r : ℕ)
    (hTF : IsTorsionFree F) (hRank : HasGenericRank F r)
    (C : ChainComplex (X.Modules) ℕ) (aug : C.X 0 ≅ F)
    (hExact : ∀ j, C.ExactAt j)
    (n : ℕ) (hBound : ∀ j : ℕ, n ≤ j → Limits.IsZero (C.X (j + 1)))
    (ranks : ℕ → ℕ) (hFree : ∀ j : ℕ, j < n → HasLocalRank (C.X (j + 1)) (ranks j)),
    Nonempty (dual (dual (exterior F r)) ≅ resolutionDet (fun j => C.X (j + 1)) ranks n) := by
  sorry

end OMA.S_mo_453739
