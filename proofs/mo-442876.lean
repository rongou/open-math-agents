import OMAStatements.S_mo_442876

open OMA.S_mo_442876

namespace OMA.P_mo_442876

theorem hom_ext {S : SiteWithPt} {F G : PSh S}
    (a b : PShHom F G) (h : a.app = b.app) : a = b := by
  cases a
  cases b
  cases h
  rfl

def yonedaEquiv (S : SiteWithPt) (U : S.Obj) (F : PSh S) :
    Equiv (PShHom (yoneda S U) F) (F.val U) where
  toFun t := t.app U (S.id U)
  invFun x :=
    { app := fun V f => F.res f x
      naturality := by
        intro V W f g
        exact F.res_comp f g x }
  left_inv t := by
    apply hom_ext
    funext V f
    change S.Hom V U at f
    change F.res f (t.app U (S.id U)) = t.app V f
    have e := t.naturality f (S.id U)
    change t.app V (S.comp f (S.id U)) =
      F.res f (t.app U (S.id U)) at e
    have hc : S.comp f (S.id U) = f := S.comp_id f
    exact e.symm.trans (congrArg (t.app V) hc)
  right_inv x := F.res_id x

end OMA.P_mo_442876

theorem OMA.solution : type_of% @OMA.S_mo_442876.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro S U F
    exact ⟨OMA.P_mo_442876.yonedaEquiv S U F⟩
  · intro S D U X Y
    let e := OMA.P_mo_442876.yonedaEquiv S U (D.eHom X Y)
    exact ⟨⟨(D.tensorAdj (yoneda S U) X Y).trans e⟩,
      ⟨(D.cotensorAdj (yoneda S U) X Y).trans e⟩,
      ⟨D.globalEquiv X Y⟩⟩
  · intro S D U b
    exact ⟨b, rfl⟩
  · intro h
    cases h
  · exact ⟨false, true, by intro h; change (false : Bool) = true at h; cases h⟩
  · exact ⟨false, true, by intro h; change (false : Bool) = true at h; cases h⟩
  · intro h
    obtain ⟨a, ha⟩ := h true
    change false = true at ha
    cases ha
