import OMAStatements.S_mo_332905
import Mathlib.CategoryTheory.Limits.Types.Equalizers
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Logic.Equiv.Bool
import Mathlib.GroupTheory.Perm.Basic

open OMA.S_mo_332905
open CategoryTheory CategoryTheory.Limits

namespace OMA.P_mo_332905

universe u v

theorem faithful_of_comonadic {C D : Type u} [Category.{v} C] [Category.{v} D]
    (L : C ⥤ D) [ComonadicLeftAdjoint L] : L.Faithful :=
  Functor.Faithful.of_iso (Comonad.comparisonForget (comonadicAdjunction L))

theorem discrete_inj {X : Type} (F : Discrete X ⥤ Type) {i j : Discrete X}
    {a : F.obj i} {b : F.obj j} (h : colimit.ι F i a = colimit.ι F j b) :
    (⟨i, a⟩ : Σ k, F.obj k) = ⟨j, b⟩ := by
  let c : Cocone F :=
    { pt := Σ k, F.obj k
      ι := { app := fun k => TypeCat.ofHom fun x => ⟨k, x⟩
             naturality := by
               intro k l f
               have e : k = l := Discrete.ext (Discrete.eq_of_hom f)
               subst l
               have ef : f = 𝟙 k := Subsingleton.elim _ _
               subst f
               simp } }
  have hc (k : Discrete X) (x : F.obj k) :
      colimit.desc F c (colimit.ι F k x) = (⟨k, x⟩ : Σ k, F.obj k) :=
    ConcreteCategory.congr_hom (colimit.ι_desc c k) x
  rw [← hc i a, ← hc j b, h]

theorem map_app {X : Type} {A B : Discrete X ⥤ Type} (f : A ⟶ B)
    (i : Discrete X) (x : A.obj i) :
    colim.map f (colimit.ι A i x) = colimit.ι B i (f.app i x) :=
  ConcreteCategory.congr_hom (colimit.ι_map f i) x

theorem discrete_map_inj {X : Type} {A B : Discrete X ⥤ Type} (f : A ⟶ B)
    (hf : ∀ i, Function.Injective (f.app i)) : Function.Injective (colim.map f) := by
  intro x y h
  obtain ⟨i, a, rfl⟩ := Types.jointly_surjective' (F := A) x
  obtain ⟨j, b, rfl⟩ := Types.jointly_surjective' (F := A) y
  rw [map_app, map_app] at h
  have e := discrete_inj B h
  have hij : i = j := congrArg Sigma.fst e
  subst j
  have hab : f.app i a = f.app i b := by simpa using e
  rw [hf i hab]

theorem discrete_reflects (X : Type) :
    (colim : (Discrete X ⥤ Type) ⥤ Type).ReflectsIsomorphisms := by
  constructor
  intro A B f hi
  have h := (CategoryTheory.isIso_iff_bijective (colim.map f)).mp hi
  rw [NatTrans.isIso_iff_isIso_app]
  intro i
  apply (CategoryTheory.isIso_iff_bijective _).mpr
  constructor
  · intro a b hab
    have e : colimit.ι A i a = colimit.ι A i b := h.1 (by simp only [map_app, hab])
    simpa using discrete_inj A e
  · intro b
    obtain ⟨x, hx⟩ := h.2 (colimit.ι B i b)
    obtain ⟨j, a, rfl⟩ := Types.jointly_surjective' (F := A) x
    rw [map_app] at hx
    have e := discrete_inj B hx
    have hij : j = i := congrArg Sigma.fst e
    subst j
    exact ⟨a, by simpa using e⟩

theorem discrete_preserves (X : Type) {A B : Discrete X ⥤ Type} (f g : A ⟶ B) :
    PreservesLimit (parallelPair f g) (colim : (Discrete X ⥤ Type) ⥤ Type) := by
  let L : (Discrete X ⥤ Type) ⥤ Type := colim
  let e := equalizer.ι f g
  have w : e ≫ f = e ≫ g := equalizer.condition _ _
  have w' : L.map e ≫ L.map f = L.map e ≫ L.map g := by rw [← L.map_comp, w, L.map_comp]
  have H (i : Discrete X) : ∀ y : A.obj i, f.app i y = g.app i y →
      ∃! x : (equalizer f g).obj i, e.app i x = y := by
    exact Types.unique_of_type_equalizer _ _
      (isLimitOfHasEqualizerOfPreservesLimit ((evaluation _ _).obj i) f g)
  have inj (i : Discrete X) : Function.Injective (e.app i) := by
    intro a b h
    have h' : f.app i (e.app i a) = g.app i (e.app i a) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app w i) a
    obtain ⟨z, _, hz⟩ := H i _ h'
    exact (hz a rfl).trans (hz b h.symm).symm
  apply preservesLimit_of_preserves_limit_cone (equalizerIsEqualizer f g)
  refine (isLimitMapConeForkEquiv L w).symm ?_
  apply Types.typeEqualizerOfUnique
  intro y hy
  obtain ⟨i, a, rfl⟩ := Types.jointly_surjective' (F := A) y
  change colim.map f (colimit.ι A i a) = colim.map g (colimit.ι A i a) at hy
  rw [map_app, map_app] at hy
  have h : f.app i a = g.app i a := by simpa using discrete_inj B hy
  obtain ⟨z, hz, _⟩ := H i a h
  refine ⟨colimit.ι (equalizer f g) i z, ?_, fun x hx => ?_⟩
  · change colim.map e _ = _
    rw [map_app, hz]
  · apply discrete_map_inj e inj
    exact hx.trans (by rw [map_app, hz])

theorem not_comonadic_of_action {C : Type u} [Category.{0} C]
    [HasColimitsOfShape (SingleObj (Equiv.Perm Bool)) C]
    (F : SingleObj (Equiv.Perm Bool) ⥤ C)
    (hne : F.map (X := SingleObj.star (Equiv.Perm Bool)) (Y := SingleObj.star (Equiv.Perm Bool)) Equiv.boolNot ≠ 𝟙 _) :
    ¬ Nonempty (ComonadicLeftAdjoint (colim : (SingleObj (Equiv.Perm Bool) ⥤ C) ⥤ C)) := by
  rintro ⟨h⟩
  let := h
  let := faithful_of_comonadic (colim : (SingleObj (Equiv.Perm Bool) ⥤ C) ⥤ C)
  have hc : ∀ p : Equiv.Perm Bool, p * Equiv.boolNot = Equiv.boolNot * p := by
    intro p
    have hn : p false ≠ p true := fun h => Bool.false_ne_true (p.injective h)
    apply Equiv.ext
    intro b
    change p (!b) = !(p b)
    cases b <;> cases h₁ : p false <;> cases h₂ : p true <;> simp_all
  let α : F ⟶ F := SingleObj.natTrans (F.map Equiv.boolNot) (by
    intro p
    rw [← F.map_comp, ← F.map_comp]
    congr 1
    exact (hc p).symm)
  have he : colim.map α = colim.map (𝟙 F) := by
    apply colimit.hom_ext
    intro j
    cases j
    rw [colimit.ι_map, colimit.ι_map]
    change F.map Equiv.boolNot ≫ colimit.ι F _ = 𝟙 _ ≫ colimit.ι F _
    rw [colimit.w, Category.id_comp]
  exact hne (NatTrans.congr_app (Functor.map_injective colim he) _)

end OMA.P_mo_332905

open OMA.P_mo_332905

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_332905.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro J _ C _ _ _
    let L : (J ⥤ C) ⥤ C := colim
    constructor
    · rintro ⟨h⟩
      let := h
      refine ⟨?_, ?_⟩
      · exact reflectsIsomorphisms_of_iso (Comonad.comparisonForget (comonadicAdjunction L))
      · intro A B f g hfg
        let := hfg
        let := Comonad.createsFSplitEqualizersOfComonadic (F := L) f g
        infer_instance
    · rintro ⟨h, hp⟩
      let := h
      let : Comonad.HasEqualizerOfIsCosplitPair L := ⟨by intros; infer_instance⟩
      let : Comonad.PreservesLimitOfIsCosplitPair L := ⟨fun f g hfg => hp f g hfg⟩
      exact ⟨Comonad.comonadicOfHasPreservesFSplitEqualizersOfReflectsIsomorphisms colimConstAdj⟩
  · intro J _ C _ _ _ h hp
    let L : (J ⥤ C) ⥤ C := colim
    let := h
    let : HasCoreflexiveEqualizers (J ⥤ C) := ⟨by
      intro A B f g hfg
      let : ∀ j : J, HasLimit ((parallelPair f g).flip.obj j) := by
        intro j
        let r := commonRetraction f g
        have h₁ := NatTrans.congr_app (left_comp_retraction f g) j
        have h₂ := NatTrans.congr_app (right_comp_retraction f g) j
        let : IsCoreflexivePair (f.app j) (g.app j) := IsCoreflexivePair.mk' (r.app j) h₁ h₂
        let T := (parallelPair f g).flip.obj j
        let : HasLimit (parallelPair (T.map WalkingParallelPairHom.left) (T.map WalkingParallelPairHom.right)) := by
          change HasEqualizer (f.app j) (g.app j)
          infer_instance
        exact hasLimit_of_iso (diagramIsoParallelPair T).symm
      infer_instance⟩
    let : Comonad.PreservesLimitOfIsCoreflexivePair L := ⟨by intro A B f g hfg; exact hp f g hfg⟩
    exact ⟨Comonad.comonadicOfHasPreservesCoreflexiveEqualizersOfReflectsIsomorphisms colimConstAdj⟩
  · intro X
    let L : (Discrete X ⥤ Type) ⥤ Type := colim
    let := discrete_reflects X
    let : Comonad.PreservesLimitOfIsCoreflexivePair L := ⟨by intro A B f g hfg; exact discrete_preserves X f g⟩
    exact ⟨Comonad.comonadicOfHasPreservesCoreflexiveEqualizersOfReflectsIsomorphisms colimConstAdj⟩
  · let F : SingleObj (Equiv.Perm Bool) ⥤ Type :=
      { obj := fun _ => Bool
        map := fun p => TypeCat.ofHom (fun b => (show Equiv.Perm Bool from p) b)
        map_id := by intros; rfl
        map_comp := by intros; rfl }
    apply not_comonadic_of_action F
    intro h
    have hh := ConcreteCategory.congr_hom h true
    change false = true at hh
    exact Bool.false_ne_true hh
  · intro K _ _
    let F : SingleObj (Equiv.Perm Bool) ⥤ ModuleCat K :=
      { obj := fun _ => ModuleCat.of K (Bool → K)
        map := fun p => ModuleCat.ofHom (LinearMap.funLeft K K (p : Equiv.Perm Bool).symm)
        map_id := by intros; rfl
        map_comp := by intros; rfl }
    apply not_comonadic_of_action F
    intro h
    have hh := congrFun (ConcreteCategory.congr_hom h (fun b => if b then (1 : K) else 0)) true
    exact zero_ne_one hh
