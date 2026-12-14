import OMAStatements.S_mo_232254

namespace OMA.R_mo_232254_R1

def H1 : Prop :=
  (OMA.S_mo_232254.HasSylowDegrees (alternatingGroup (Fin 5)) ∧
    OMA.S_mo_232254.HasSylowDegrees (alternatingGroup (Fin 6))) ∧
  (∀ (F : Type) [Field F] [Fintype F],
    let q := Fintype.card F
    4 ≤ q →
    (OMA.S_mo_232254.HasSylowDegrees (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) ↔
      q ∈ ({4, 5, 7, 8, 9, 17} : Finset ℕ)))

def H2 : Prop :=
  ∀ n : ℕ, 7 ≤ n → ¬ OMA.S_mo_232254.HasSylowDegrees (alternatingGroup (Fin n))

theorem main : H1 → H2 → type_of% @OMA.S_mo_232254.main := by
  intro ⟨⟨h5, h6⟩, hpsl⟩ halt7
  refine ⟨?_, hpsl⟩
  intro n hn
  constructor
  · intro hdeg
    by_cases h5' : n = 5
    · exact Or.inl h5'
    · by_cases h6' : n = 6
      · exact Or.inr h6'
      · exact False.elim (halt7 n (by omega) hdeg)
  · rintro (rfl | rfl)
    · exact h5
    · exact h6

end OMA.R_mo_232254_R1
