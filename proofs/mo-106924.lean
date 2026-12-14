import OMAStatements.S_mo_106924

open OMA.S_mo_106924
open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MorphismProperty

namespace OMA.P_mo_106924

universe u

lemma factor {D : Type*} [Category* D] (P Q : MorphismProperty D)
    (hi : ∀ X, P (𝟙 X)) (hp : ∀ {X Y : D} (f : X ⟶ Y), Q f) :
    HasFunctorialFactorization P Q :=
  ⟨⟨{ Z := Arrow.leftFunc
      i := 𝟙 _
      p := Arrow.leftToRight
      fac := Category.id_comp _
      hi := fun f => hi f.left
      hp := fun f => hp f.hom }⟩⟩

def model {D : Type*} [Category* D] [HasFiniteLimits D] [HasFiniteColimits D] :
    ModelCategory D where
  categoryWithFibrations := ⟨⊤⟩
  categoryWithCofibrations := ⟨isomorphisms D⟩
  categoryWithWeakEquivalences := ⟨⊤⟩
  cm2 := inferInstanceAs ((⊤ : MorphismProperty D).HasTwoOutOfThreeProperty)
  cm3a := ⟨fun _ _ => trivial⟩
  cm3b := ⟨fun _ _ => trivial⟩
  cm3c := inferInstanceAs ((isomorphisms D).IsStableUnderRetracts)
  cm4a i p h _ _ := by
    haveI : IsIso i := h.1
    infer_instance
  cm4b i p h _ _ := by
    haveI : IsIso i := h.1
    infer_instance
  cm5a := by
    have := factor ((isomorphisms D) ⊓ ⊤) ⊤ (fun X => ⟨inferInstanceAs (IsIso (𝟙 X)), trivial⟩)
      (fun _ => trivial)
    exact inferInstanceAs (HasFactorization ((isomorphisms D) ⊓ ⊤) ⊤)
  cm5b := by
    have := factor (isomorphisms D) (⊤ ⊓ ⊤) (fun X => inferInstanceAs (IsIso (𝟙 X)))
      (fun _ => ⟨trivial, trivial⟩)
    exact inferInstanceAs (HasFactorization (isomorphisms D) (⊤ ⊓ ⊤))

noncomputable def subsetMap {X Y : Type u} (f : X → Y) : Option (Set X) → Option (Set Y) :=
  fun s => by
    classical
    exact s.bind fun t => if Set.InjOn f t then some (f '' t) else none

noncomputable def subsets : Type u ⥤ Type u where
  obj X := Option (Set X)
  map f := TypeCat.ofHom (subsetMap f)
  map_id X := by
    apply ConcreteCategory.hom_ext
    intro s
    change subsetMap id s = s
    cases s <;> simp [subsetMap, Set.injOn_id]
  map_comp f g := by
    classical
    apply ConcreteCategory.hom_ext
    intro s
    change subsetMap (g ∘ f) s = subsetMap g (subsetMap f s)
    cases s with
    | none => rfl
    | some t =>
      by_cases h : Set.InjOn f t
      · simp [subsetMap, h, h.comp_iff]
        rw [← Set.image_comp, Function.comp_def]
      · have hn : ¬ Set.InjOn (g ∘ f) t := fun hh => h hh.of_comp
        simp [subsetMap, h, hn]

noncomputable def keep (k : Cardinal.{u}) {X : Type u} :
    Option (Set X) → Option (Set X) := fun s =>
  s.bind fun t => if Cardinal.mk t = k then some t else none

noncomputable def selectSize (k : Cardinal.{u}) : subsets.{u} ⟶ subsets.{u} where
  app _ := TypeCat.ofHom (keep k)
  naturality X Y f := by
    classical
    apply ConcreteCategory.hom_ext
    intro s
    change keep k (subsetMap f s) = subsetMap f (keep k s)
    cases s with
    | none => rfl
    | some t =>
      by_cases h : Set.InjOn f t <;> by_cases hk : Cardinal.mk t = k <;>
        simp [subsetMap, keep, h, hk, Cardinal.mk_image_eq_of_injOn]

lemma notLocallySmall : ¬ LocallySmall.{u} (Type u ⥤ Type u) := by
  classical
  intro h
  apply not_small_cardinal.{u}
  apply small_of_injective (f := selectSize)
  intro k l e
  by_contra hkl
  have he := congrArg (fun a : subsets ⟶ subsets =>
    a.app k.out (some (Set.univ : Set k.out))) e
  change keep k (some (Set.univ : Set k.out)) = keep l (some (Set.univ : Set k.out)) at he
  simp [keep, Cardinal.mk_univ, Cardinal.mk_out, hkl] at he

lemma notLargeColimits : ¬ HasColimitsOfSize.{u+1, u+1} (Type u ⥤ Type u) := by
  classical
  intro h
  let A : Type u ⥤ Type u := (Functor.const (Type u)).obj (ULift.{u} Unit)
  let B : Type u ⥤ Type u := (Functor.const (Type u)).obj (ULift.{u} Bool)
  let F : Type u → Type u ⥤ Type u := fun _ => A
  let X : Type u := ULift.{u} Unit
  let point : ULift.{u} Unit := ⟨()⟩
  let inject (i : Type u) : (∐ F).obj X := (Sigma.ι F i).app X point
  apply not_small_type.{u}
  apply small_of_injective (f := inject)
  intro i j eq
  by_contra hne
  let legs (k : Type u) : F k ⟶ B :=
    (Functor.const (Type u)).map (TypeCat.ofHom fun _ : ULift.{u} Unit =>
      (⟨if k = i then true else false⟩ : ULift.{u} Bool))
  have leg (k : Type u) :
      (Sigma.desc legs).app X (inject k) =
        (⟨if k = i then true else false⟩ : ULift.{u} Bool) :=
    congrArg (fun m : F k ⟶ B => m.app X point) (Sigma.ι_desc legs k)
  have eq' := congrArg (fun z => (Sigma.desc legs).app X z) eq
  rw [leg i, leg j] at eq'
  have hd := congrArg ULift.down eq'
  simp [Ne.symm hne] at hd

lemma counterexample : ¬ (type_of% @OMA.S_mo_106924.main.{u}) := by
  intro h
  obtain ⟨N, hc, _⟩ := h (Type u) model
    { localSmall := inferInstance
      limits := inferInstance
      colimits := inferInstance
      factorTrivialCofibration :=
        factor _ _ (fun X => ⟨inferInstanceAs (IsIso (𝟙 X)), trivial⟩) (fun _ => trivial)
      factorTrivialFibration :=
        factor _ _ (fun X => inferInstanceAs (IsIso (𝟙 X))) (fun _ => ⟨trivial, trivial⟩) }
  rcases hc with hs | hl
  · exact notLocallySmall hs.localSmall
  · exact notLargeColimits hl.colimits

end OMA.P_mo_106924

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_106924.main) := by
  exact OMA.P_mo_106924.counterexample
