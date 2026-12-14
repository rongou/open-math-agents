import OMAStatements.S_mo_468121
import Mathlib
open CategoryTheory OMA.S_mo_468121
universe u
variable {C D X : Type u} [Category.{u} C] [Category.{u} D] [Category.{u} X] (F : C ⥤ D) (G H : D ⥤ X) (t : F ⋙ G ⟶ F ⋙ H)
private def vtx : Vertex F → X
  | ⟨false,x⟩ => G.obj x
  | ⟨true,x⟩ => H.obj x
private def dgrm : Vertex F ⥤q X where
  obj := vtx F G H
  map {_ _} e := match e with
    | Edge.side false f => G.map f
    | Edge.side true f => H.map f
    | Edge.bridge x => t.app x
private abbrev pth := Paths.lift (dgrm F G H t)
private lemma ps0 {x y : D} (f : x ⟶ y) : (pth F G H t).map (side F false f) = G.map f := by change 𝟙 _ ≫ G.map f = _; simp
private lemma ps1 {x y : D} (f : x ⟶ y) : (pth F G H t).map (side F true f) = H.map f := by change 𝟙 _ ≫ H.map f = _; simp
private lemma pbr (a : C) : (pth F G H t).map (bridge F a) = t.app a := by change 𝟙 _ ≫ t.app a = _; simp
private def rlz : cylinder F ⥤ X := CategoryTheory.Quotient.lift _ (pth F G H t) (by
  intro a b f g h
  cases h with
  | ident i x => cases i <;> simp [ps0, ps1] <;> rfl
  | comp i f g => cases i <;> simp [ps0, ps1] <;> rfl
  | square f =>
    simp only [Functor.map_comp, ps0, ps1, pbr]
    exact t.naturality f)
theorem OMA.solution : type_of% @OMA.S_mo_468121.main := by
  intro C D _ _ F
  constructor
  · intro h
    let T : F ⋙ face F false ⟶ F ⋙ face F true := {app := fun a => (π F).map (bridge F a), naturality := fun a b f => by simpa [face] using CategoryTheory.Quotient.sound _ (Rel.square (F := F) f)}
    obtain ⟨s,hs⟩ := (h (cylinder F)).map_surjective T
    exact ⟨s, fun a => NatTrans.congr_app hs a⟩
  · rintro ⟨s,hs⟩ X _
    constructor
    intro G H t
    let R := rlz F G H t
    refine ⟨{app := fun x => R.map (s.app x), naturality := ?_}, ?_⟩
    · intro x y f
      have h := congrArg R.map (s.naturality f)
      simp only [Functor.map_comp] at h
      change (pth F G H t).map (side F false f) ≫ _ = _ ≫ (pth F G H t).map (side F true f) at h
      simp only [ps0, ps1] at h
      exact h
    · ext a
      change R.map (s.app (F.obj a)) = t.app a
      rw [hs]
      exact pbr F G H t a

