import OMAStatements.S_mo_390143
open OMA.S_mo_390143
theorem OMA.solution : type_of% @OMA.S_mo_390143.main := fun ⟨K, ⟨g, hg⟩, l⟩ => by
  have u : _ ∨ _ := l H₁ ⟨1, .inr (by simp)⟩ hg
  have v : _ ∨ _ := l H₂ ⟨Equiv.swap 1 2, .inr (by decide)⟩ hg
  clear hg l; revert g; decide
