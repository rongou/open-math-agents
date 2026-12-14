import OMAStatements.S_mo_321971

open CategoryTheory

namespace OMAHelper
universe w w' v₁ v₂ u₁ u₂

theorem aux {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) :
    OMA.S_mo_321971.Pseudomonic.{w, w'} F ↔ F.Faithful ∧ OMA.S_mo_321971.FullOnIsos F := by
  constructor
  · intro h
    let _ : Category.{w'} PUnit.{w+1} :=
      { Hom := fun _ _ => PUnit, id := fun _ => PUnit.unit, comp := fun _ _ => PUnit.unit }
    obtain ⟨h1, h2⟩ := h PUnit.{w+1}
    refine ⟨⟨fun {a b} f g hfg => ?_⟩, fun a b g => ?_⟩
    · have := h1 ((Functor.const PUnit.{w+1}).obj a) ((Functor.const _).obj b)
        ((Functor.const _).map f) ((Functor.const _).map g) (by ext; simpa using hfg)
      have := congrArg (fun α => NatTrans.app α PUnit.unit) this
      simpa using this
    · obtain ⟨e', he'⟩ := h2 ((Functor.const PUnit.{w+1}).obj a) ((Functor.const _).obj b)
        (NatIso.ofComponents (fun _ => g) (by intros; simp))
      refine ⟨e'.app PUnit.unit, ?_⟩
      have := congrArg (fun e => (Iso.app e PUnit.unit).hom) he'
      ext; simpa using this
  · rintro ⟨hF, hI⟩ X _
    refine ⟨fun G H α β hαβ => ?_, fun G H e => ?_⟩
    · ext x; apply F.map_injective; exact congrArg (fun γ => NatTrans.app γ x) hαβ
    · choose E hE using fun x => hI (G.obj x) (H.obj x) (e.app x)
      have hE' : ∀ x, F.map (E x).hom = (e.app x).hom := fun x => by
        simpa using congrArg Iso.hom (hE x)
      refine ⟨NatIso.ofComponents E (fun {x y} f => F.map_injective ?_), ?_⟩
      · have := e.hom.naturality f
        simp only [Functor.comp_map] at this
        simp [Functor.map_comp, hE', this]
      · ext x; simp [hE']

end OMAHelper

theorem OMA.solution : type_of% @OMA.S_mo_321971.main := fun F => OMAHelper.aux F
