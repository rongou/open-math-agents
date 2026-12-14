import OMAStatements.S_mo_270145

open CategoryTheory CategoryTheory.Limits

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_270145.main) := by
  rintro ⟨C, _, _, ⟨X, hX⟩, hSub⟩
  have hid : (𝟙 (𝟭 C) : 𝟭 C ⟶ 𝟭 C) = (0 : 𝟭 C ⟶ 𝟭 C) := Subsingleton.elim _ _
  have hXid : (𝟙 X : X ⟶ X) = 0 := by
    have h := congrArg (fun η : 𝟭 C ⟶ 𝟭 C => η.app X) hid
    simpa using h
  apply hX
  rw [IsZero.iff_id_eq_zero]
  exact hXid
