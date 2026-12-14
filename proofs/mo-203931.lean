import OMAStatements.S_mo_203931
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_203931.main := by
  intro X Y Z U f g y
  constructor
  · intro p
    exact Prod.ext p.2 rfl
  · intro w t h
    have h1 : f w.1.1 = t := congrArg Prod.fst h
    have h2 : y w.1.2 = t := congrArg Prod.snd h
    refine ⟨⟨w.1, h1.trans h2.symm⟩, ⟨rfl, h2⟩, ?_⟩
    rintro q ⟨hq, -⟩
    exact Subtype.ext hq
