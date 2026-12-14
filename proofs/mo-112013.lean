import OMAStatements.S_mo_112013

open OMA.S_mo_112013
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_112013.main := by
  intro C D instC instD F G e
  constructor
  · intro X Y h
    rcases h with ⟨hXY⟩
    exact ⟨(e.app X).symm ≪≫ G.mapIso hXY ≪≫ e.app Y⟩
  · constructor
    · intro Z
      constructor
      · rintro ⟨X, ⟨hX⟩⟩
        exact ⟨F.mapIso ((G.mapIso hX).symm) ≪≫ F.mapIso (e.app X) ≪≫ hX⟩
      · rintro ⟨hZ⟩
        exact ⟨G.obj Z, ⟨hZ⟩⟩
    · intro Z
      constructor
      · intro hP hQ
        apply hP
        exact ⟨G.obj Z, hQ⟩
      · intro hQ hP
        apply hQ
        rcases hP with ⟨X, ⟨hX⟩⟩
        exact ⟨F.mapIso ((G.mapIso hX).symm) ≪≫ F.mapIso (e.app X) ≪≫ hX⟩
