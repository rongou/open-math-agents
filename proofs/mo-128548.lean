import OMAStatements.S_mo_128548
import Mathlib

-- Problem: mo-128548
-- Upstream: https://mathoverflow.net/questions/128548
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_128548

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.MonoidalCategory

variable {G : Type} [Group G]

def objEquiv (G : Type) [Group G] : Under (SingleObj.star G) ≃ G where
  toFun x := x.hom
  invFun g := Under.mk (Y := SingleObj.star G) g
  left_inv x := by
    obtain ⟨Y, f, rfl⟩ := Under.mk_surjective x
    have h : Y = SingleObj.star G := Subsingleton.elim _ _
    subst Y
    rfl
  right_inv _ := rfl

theorem hom_eq {x y : Under (SingleObj.star G)} (f g : x ⟶ y) : f = g := by
  apply Under.UnderMorphism.ext
  have hf : (f.right : G) * (x.hom : G) = (y.hom : G) := Under.w f
  have hg : (g.right : G) * (x.hom : G) = (y.hom : G) := Under.w g
  exact mul_right_cancel (hf.trans hg.symm)

def mor (x y : Under (SingleObj.star G)) : x ⟶ y :=
  Under.homMk (U := x) (V := y) ((y.hom : G) * (x.hom : G)⁻¹) (by
    change (y.hom : G) * (x.hom : G)⁻¹ * (x.hom : G) = (y.hom : G)
    simp only [mul_assoc, inv_mul_cancel, mul_one])

abbrev homUnique (x y : Under (SingleObj.star G)) : Unique (x ⟶ y) where
  default := mor x y
  uniq f := hom_eq f _

def objIso (x y : Under (SingleObj.star G)) : x ≅ y where
  hom := mor x y
  inv := mor y x
  hom_inv_id := hom_eq _ _
  inv_hom_id := hom_eq _ _

universe u

def contract (G : Type) [Group G] : Under (SingleObj.star G) ≌ Discrete PUnit.{u+1} where
  functor := (Functor.const _).obj (Discrete.mk PUnit.unit)
  inverse := (Functor.const _).obj (Under.mk (𝟙 (SingleObj.star G)))
  unitIso := NatIso.ofComponents (fun x => objIso x _) (by
    intros
    apply hom_eq)
  counitIso := NatIso.ofComponents (fun _ => Discrete.eqToIso (Subsingleton.elim _ _)) (by
    intros
    apply Subsingleton.elim)
  functor_unitIso_comp _ := Subsingleton.elim _ _

theorem notDiscrete (G : Type) [Group G] (h : Nontrivial G) :
    ¬ Nonempty (Discrete (End (SingleObj.star G)) ≌ Under (SingleObj.star G)) := by
  rintro ⟨e⟩
  obtain ⟨a, b, hab⟩ := @exists_pair_ne G h
  let A : Discrete (End (SingleObj.star G)) := Discrete.mk a
  let B : Discrete (End (SingleObj.star G)) := Discrete.mk b
  let f : A ⟶ B := e.unitIso.hom.app A ≫
    e.inverse.map (mor (e.functor.obj A) (e.functor.obj B)) ≫ e.unitIso.inv.app B
  exact hab (Discrete.eq_of_hom f)

def ten (x y : Under (SingleObj.star G)) : Under (SingleObj.star G) :=
  Under.mk (Y := SingleObj.star G) ((x.hom : G) * (y.hom : G))

abbrev monoidal (G : Type) [Group G] : MonoidalCategory (Under (SingleObj.star G)) where
  tensorObj := ten
  whiskerLeft _ {_ _} _ := mor _ _
  whiskerRight {_ _} _ _ := mor _ _
  tensorUnit := Under.mk (𝟙 (SingleObj.star G))
  associator _ _ _ := objIso _ _
  leftUnitor _ := objIso _ _
  rightUnitor _ := objIso _ _
  tensorHom_def := by intros; apply hom_eq
  id_tensorHom_id := by intros; apply hom_eq
  tensorHom_comp_tensorHom := by intros; apply hom_eq
  whiskerLeft_id := by intros; apply hom_eq
  id_whiskerRight := by intros; apply hom_eq
  associator_naturality := by intros; apply hom_eq
  leftUnitor_naturality := by intros; apply hom_eq
  rightUnitor_naturality := by intros; apply hom_eq
  pentagon := by intros; apply hom_eq
  triangle := by intros; apply hom_eq

theorem liftUnique (x : Under (SingleObj.star G))
    (g : SingleObj.star G ⟶ SingleObj.star G) :
    ∃! y : Under (SingleObj.star G),
      ∃ u : x ⟶ y, (Under.forget (SingleObj.star G)).map u = g := by
  let y := Under.mk (Y := SingleObj.star G) ((g : G) * (x.hom : G))
  refine ⟨y, ⟨Under.homMk (U := x) (V := y) g rfl, rfl⟩, ?_⟩
  rintro z ⟨f, hf⟩
  apply (objEquiv G).injective
  change (z.hom : G) = (g : G) * (x.hom : G)
  change (f.right : G) = (g : G) at hf
  rw [← hf]
  exact (Under.w f).symm

end OMA.Aux_mo_128548

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.MonoidalCategory OMA.Aux_mo_128548

theorem OMA.solution : type_of% @OMA.S_mo_128548.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro M _
    exact ⟨SingleObj.toEnd M⟩
  · intro C _ _
    exact ⟨⟨MonoidalSingleObj.endMonoidalStarFunctorEquivalence C⟩, inferInstance⟩
  · intro G _
    exact ⟨⟨objEquiv G⟩, fun x y => ⟨homUnique x y⟩, ⟨contract G⟩, notDiscrete G⟩
  · intro G _
    let _ := monoidal G
    refine ⟨monoidal G, ?_, ?_, ?_, ?_, ?_⟩
    · intros
      rfl
    · rfl
    · exact ⟨objEquiv G⟩
    · intro f g
      exact ⟨homUnique f g⟩
    · exact ⟨MonoidalSingleObj.endMonoidalStarFunctorEquivalence _⟩
  · intro G _ x g
    exact liftUnique x g
