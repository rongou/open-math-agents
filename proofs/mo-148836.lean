import OMAStatements.S_mo_148836

namespace MO148836Proof

open CategoryTheory Opposite

universe v₁ v₂ v₃ u₁ u₂ u₃

section General

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
  {E : Type u₃} [Category.{v₃} E] (F : A ⥤ B)

lemma app_eq {H H' : Bᵒᵖ ⥤ E} (α : H ⟶ H') (P : B) {c : A} (ρ : Retract P (F.obj c)) :
    α.app (op P) = H.map ρ.r.op ≫ α.app (op (F.obj c)) ≫ H'.map ρ.i.op := by
  rw [← α.naturality, ← H.map_comp_assoc, ← op_comp, ρ.retract]
  simp

variable (R : ∀ P : B, Σ c : A, Retract P (F.obj c))
include R

lemma faithful_whisker : ((Functor.whiskeringLeft Aᵒᵖ Bᵒᵖ E).obj F.op).Faithful where
  map_injective {H H'} α β h := by
    ext ⟨P⟩
    have hc : ∀ c : A, α.app (op (F.obj c)) = β.app (op (F.obj c)) := fun c =>
      congrArg (fun γ => NatTrans.app γ (op c)) h
    rw [app_eq F α P (R P).2, app_eq F β P (R P).2, hc]

lemma full_whisker [F.Full] : ((Functor.whiskeringLeft Aᵒᵖ Bᵒᵖ E).obj F.op).Full where
  map_surjective {H H'} γ := by
    refine ⟨{ app := fun X => H.map (R X.unop).2.r.op ≫ γ.app (op (R X.unop).1) ≫
                H'.map (R X.unop).2.i.op
              naturality := ?_ }, ?_⟩
    · rintro ⟨P⟩ ⟨Q⟩ ⟨φ⟩
      dsimp
      set ρP := (R P).2
      set ρQ := (R Q).2
      set g : F.obj (R Q).1 ⟶ F.obj (R P).1 := ρQ.r ≫ φ ≫ ρP.i with hg
      have nat := γ.naturality (F.preimage g).op
      dsimp at nat
      simp only [Functor.map_preimage] at nat
      have e1 : H'.map ρP.i.op ≫ H'.map (op φ) = H'.map g.op ≫ H'.map ρQ.i.op := by
        rw [← H'.map_comp, ← H'.map_comp]
        congr 1
        apply Quiver.Hom.unop_inj
        simp [hg]
      have e2 : H.map ρP.r.op ≫ H.map g.op = H.map (op φ) ≫ H.map ρQ.r.op := by
        rw [← H.map_comp, ← H.map_comp]
        congr 1
        apply Quiver.Hom.unop_inj
        simp [hg]
      rw [Category.assoc, Category.assoc, e1, ← reassoc_of% nat, reassoc_of% e2]
    · ext ⟨c⟩
      dsimp
      set ρ := (R (F.obj c)).2
      have nat := γ.naturality (F.preimage ρ.r).op
      dsimp at nat
      simp only [Functor.map_preimage] at nat
      rw [reassoc_of% nat, ← H'.map_comp, ← op_comp, ρ.retract]
      simp

end General

section Presheaf

variable (C : Type u₁) [SmallCategory C]

abbrev Q : ObjectProperty (Cᵒᵖ ⥤ Type u₁) :=
  fun P => ∃ c : C, Nonempty (Retract P (yoneda.obj c))

abbrev Y : C ⥤ (Q C).FullSubcategory :=
  (Q C).lift yoneda (fun c => ⟨c, ⟨Retract.refl _⟩⟩)

noncomputable def R (P : (Q C).FullSubcategory) : Σ c : C, Retract P ((Y C).obj c) :=
  let c := P.property.choose
  let ρ := P.property.choose_spec.some
  ⟨c, { i := (Q C).fullyFaithfulι.preimage ρ.i
        r := (Q C).fullyFaithfulι.preimage ρ.r
        retract := (Q C).fullyFaithfulι.map_injective (by simp [ρ.retract]) }⟩

instance essSurj_whisker :
    ((Functor.whiskeringLeft Cᵒᵖ (Q C).FullSubcategoryᵒᵖ (Type u₁)).obj (Y C).op).EssSurj where
  mem_essImage G := ⟨(Q C).ι.op ⋙ yoneda.obj G, ⟨curriedYonedaLemma'.app G⟩⟩

theorem equiv : Nonempty (((Q C).FullSubcategoryᵒᵖ ⥤ Type u₁) ≌ (Cᵒᵖ ⥤ Type u₁)) := by
  have := faithful_whisker (E := Type u₁) (Y C) (R C)
  have := full_whisker (E := Type u₁) (Y C) (R C)
  have : ((Functor.whiskeringLeft Cᵒᵖ (Q C).FullSubcategoryᵒᵖ (Type u₁)).obj (Y C).op).IsEquivalence :=
    { }
  exact ⟨((Functor.whiskeringLeft Cᵒᵖ (Q C).FullSubcategoryᵒᵖ (Type u₁)).obj (Y C).op).asEquivalence⟩

end Presheaf

end MO148836Proof

theorem OMA.solution : type_of% @OMA.S_mo_148836.main :=
  fun C _ => MO148836Proof.equiv C
