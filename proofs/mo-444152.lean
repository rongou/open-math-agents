import OMAStatements.S_mo_444152

open OMA.S_mo_444152

open CategoryTheory Limits

namespace OMA.P_mo_444152

def coneInit {J : Type*} [Category J] {C : Type*} [Category C] {F : J ⥤ C}
    (c : Cone F) (h : IsInitial c.pt) : IsInitial c :=
  IsInitial.ofUniqueHom
    (fun d => { hom := h.to d.pt, w := fun j => h.hom_ext _ _ })
    (fun d m => ConeMorphism.ext _ _ (h.hom_ext _ _))

def coconeTerm {J : Type*} [Category J] {C : Type*} [Category C] {F : J ⥤ C}
    (c : Cocone F) (h : IsTerminal c.pt) : IsTerminal c :=
  IsTerminal.ofUniqueHom
    (fun d => { hom := h.from d.pt, w := fun j => h.hom_ext _ _ })
    (fun d m => CoconeMorphism.ext _ _ (h.hom_ext _ _))

end OMA.P_mo_444152

theorem OMA.solution : type_of% @OMA.S_mo_444152.main := by
  intro J _ C _ F
  refine ⟨fun Z hZ => ?_, fun Z hZ => ?_⟩
  · let c0 : Cone F :=
      { pt := Z, π := { app := fun j => hZ.to (F.obj j), naturality := fun _ _ _ => hZ.hom_ext _ _ } }
    have h0 : IsInitial c0 := OMA.P_mo_444152.coneInit c0 hZ
    refine ⟨⟨c0, rfl, ⟨h0⟩⟩, fun c => ⟨fun ⟨h⟩ => ?_, fun ⟨h⟩ => ⟨OMA.P_mo_444152.coneInit c h⟩⟩⟩
    exact ⟨hZ.ofIso ((Cones.forget F).mapIso (h0.uniqueUpToIso h))⟩
  · let c0 : Cocone F :=
      { pt := Z, ι := { app := fun j => hZ.from (F.obj j), naturality := fun _ _ _ => hZ.hom_ext _ _ } }
    have h0 : IsTerminal c0 := OMA.P_mo_444152.coconeTerm c0 hZ
    refine ⟨⟨c0, rfl, ⟨h0⟩⟩, fun c => ⟨fun ⟨h⟩ => ?_, fun ⟨h⟩ => ⟨OMA.P_mo_444152.coconeTerm c h⟩⟩⟩
    exact ⟨hZ.ofIso ((Cocones.forget F).mapIso (h0.uniqueUpToIso h))⟩
