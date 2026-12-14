import OMAStatements.S_mo_430049

open CategoryTheory

-- Part 2 is Mathlib's Presieve.isSheafFor_subsieve_aux: (R ⊓ S).pullback g = R.pullback g when S g.
theorem OMA.solution : type_of% @OMA.S_mo_430049.main := fun P _ R S =>
  ⟨fun h => ⟨fun ⟨a, b⟩ => ⟨_, h, 𝟙 _, a, by simpa, by simp⟩, by aesop⟩,
   fun hm hs => Presieve.isSheafFor_subsieve_aux P inf_le_right hm fun _ g hg => by simp [S.pullback_eq_top_of_mem hg, hs g hg]⟩
