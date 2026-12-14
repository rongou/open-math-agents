import OMAStatements.S_mo_440972

open OMA.S_mo_440972 in
theorem OMA.solution : type_of% @OMA.S_mo_440972.main := fun n => by
  rw [show (∃ a b, IsPal a ∧ IsPal b ∧ a + b = n) ↔ ∃ a ∈ Finset.range (n + 1), IsPal a ∧ IsPal (n - a) from
    ⟨fun ⟨a, b, h, h', e⟩ => ⟨a, by simp; omega, h, by rwa [← e, Nat.add_sub_cancel_left]⟩,
      fun ⟨a, ha, h, h'⟩ => ⟨a, n - a, h, h', by simp at ha; omega⟩⟩]
  revert n; decide +kernel
