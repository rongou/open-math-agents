import OMAStatements.S_mo_255996
import Mathlib

open CategoryTheory MonoidalCategory

private abbrev P := Set Bool

private noncomputable def meetM : MonoidalCategory P where
  tensorObj X Y := X ∩ Y
  whiskerLeft X _ _ g := homOfLE (Set.inter_subset_inter_right X (leOfHom g))
  whiskerRight f Z := homOfLE (Set.inter_subset_inter_left Z (leOfHom f))
  tensorUnit := Set.univ
  associator X Y Z := eqToIso (Set.inter_assoc X Y Z)
  leftUnitor X := eqToIso (Set.univ_inter X)
  rightUnitor X := eqToIso (Set.inter_univ X)

private noncomputable def meetS : @SymmetricCategory P _ meetM := by
  letI := meetM
  exact { braiding := fun X Y => eqToIso (Set.inter_comm X Y) }

private def neF : P ⥤ Prop := (show Monotone (fun X : P => X.Nonempty) from fun _ _ h hX => hX.mono h).functor

theorem OMA.solution : type_of% @OMA.S_mo_255996.main := by
  constructor
  · intro C D _ _ _ _ W _ h L _
    constructor
    · infer_instance
    · letI : W.IsMonoidal := ⟨by
        intro X Y₁ Y₂ g hg
        simpa using h (𝟙 X) g (W.id_mem X) hg, by
        intro Y₁ Y₂ g hg X
        simpa using h g (𝟙 X) hg (W.id_mem X)⟩
      let e := Iso.refl (L.obj (𝟙_ C))
      let F : C ⥤ LocalizedMonoidal L W e := by
        first
        | exact L.toMonoidalCategory W e
        | exact L.toLocalizedMonoidal W e
        | exact LocalizedMonoidal.L L W e
        | exact Localization.Monoidal.functor L W e
        | exact Localization.Monoidal.L' L W e
        | exact Localization.Monoidal.toMonoidalCategory L W e
        | exact toMonoidalCategory L W e
        | exact toLocalizedMonoidal L W e
      let instM := (inferInstance : MonoidalCategory (LocalizedMonoidal L W e))
      exact ⟨instM, (by dsimp only [F]; infer_instance : F.Monoidal), (inferInstance : SymmetricCategory (LocalizedMonoidal L W e)), ⟨(by dsimp only [F]; infer_instance : F.Braided)⟩⟩
  · letI := meetM
    letI := meetS
    let W : MorphismProperty P := fun {X Y} _ => X = {true} ∧ Y = Set.univ
    refine ⟨P, inferInstance, meetM, meetS, W, ?_, ?_⟩
    · intro X X' Y Y' f g hf hg
      obtain ⟨rfl, rfl⟩ := hf
      obtain ⟨rfl, rfl⟩ := hg
      change _ ∩ _ = _ ∧ _ ∩ _ = _
      simp
    · let f : ({true} : P) ⟶ Set.univ := homOfLE (Set.subset_univ _)
      refine ⟨_, _, {false}, f, ⟨rfl,rfl⟩, ?_⟩
      have hF : W.IsInvertedBy neF := by
        intro X Y g hw
        obtain ⟨rfl, rfl⟩ := hw
        exact ⟨⟨homOfLE (show _ → ({true} : P).Nonempty from fun _ => ⟨true, rfl⟩), Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
      intro hi
      let G := Localization.lift neF hF W.Q
      have hh := Localization.fac neF hF W.Q
      let back := hh.inv.app _ ≫ G.map (inv (W.Q.map (f ▷ ({false} : P)))) ≫ hh.hom.app _
      have bad : (Set.univ ∩ {false} : P).Nonempty → (({true} : P) ∩ {false}).Nonempty := leOfHom back
      obtain ⟨x,hx,hx'⟩ := bad ⟨false, Set.mem_univ _, rfl⟩
      change x = true at hx
      change x = false at hx'
      simp_all
