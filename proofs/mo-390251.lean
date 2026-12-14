-- Credit: @zhibuzhibu
import OMAStatements.S_mo_390251

namespace OMA.Work

private theorem zero_reducible :
    OMA.S_mo_390251.ReduciblePoly (0 : Polynomial ℚ) := by
  exact ⟨0, 0, by simp, by simp, by simp⟩

end OMA.Work

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_390251.main) := by
  intro h
  simpa using h (0 : Polynomial ℚ) OMA.Work.zero_reducible
