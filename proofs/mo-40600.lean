import OMAStatements.S_mo_40600

namespace OMA.S_mo_40600

private def myRank : Vertex → ℕ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 4
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => 2
  | ⟨5, _⟩ => 2
  | ⟨6, _⟩ => 2
  | ⟨7, _⟩ => 3
  | ⟨8, _⟩ => 3
  | ⟨9, _⟩ => 3

private def myR (a b : Vertex) : Bool :=
  if a = b then true
  else if a = 0 then true
  else if b = 1 then true
  else match a.val, b.val with
  | 2, 4 => true | 2, 5 => true | 2, 7 => true | 2, 8 => true | 2, 9 => true
  | 3, 5 => true | 3, 6 => true | 3, 7 => true | 3, 8 => true | 3, 9 => true
  | 4, 7 => true | 4, 9 => true
  | 5, 7 => true | 5, 8 => true
  | 6, 8 => true | 6, 9 => true
  | _, _ => false

end OMA.S_mo_40600

theorem OMA.solution : type_of% @OMA.S_mo_40600.main := by
  refine ⟨OMA.S_mo_40600.myR, OMA.S_mo_40600.myRank, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · dsimp only [OMA.S_mo_40600.Covers]; decide
  · dsimp only [OMA.S_mo_40600.Covers]; decide
  · dsimp only [OMA.S_mo_40600.Covers]; decide
  · refine ⟨2, 3, ?_⟩; decide
