import OMAStatements.S_mo_334247

open MvPolynomial OMA.S_mo_334247

namespace Mo334247Proof

variable {k : Type} [Field k]

lemma lead_X (i : Fin 2) : IsLead (X i : MvPolynomial (Fin 2) k) (X i) (wdeg (Finsupp.single i 1)) := by
  refine ⟨X_ne_zero i, ?_, ?_⟩
  · intro s hs
    rw [support_X] at hs
    simp at hs
    rw [hs]
  · intro s hs
    simp at hs

lemma mono_X (i : Fin 2) : IsMonomial (X i : MvPolynomial (Fin 2) k) :=
  ⟨Finsupp.single i 1, 1, one_ne_zero, rfl⟩

end Mo334247Proof

open Mo334247Proof

theorem OMA.solution : type_of% @OMA.S_mo_334247.main := by
  intro k _ _
  constructor
  · refine ⟨X 0, X 1 - X 0, X 0, -X 0, 1, 1, ?_, ?_, ?_, ?_, mono_X 0, ?_, by ring⟩
    · refine ⟨1, one_ne_zero, ?_⟩
      simp [pderiv_X]
    · intro h
      have h2 := congrArg Prod.snd h
      simp only at h2
      exact X_ne_zero 0 (sub_eq_self.mp h2)
    · have := lead_X (k := k) 0
      simpa [wdeg] using this
    · refine ⟨neg_ne_zero.mpr (X_ne_zero 0), ?_, ?_⟩
      · intro s hs
        rw [show (-X 0 : MvPolynomial (Fin 2) k) = monomial (Finsupp.single 0 1) (-1) by
          rw [map_neg]; rfl] at hs
        have hs2 := support_monomial_subset hs
        simp at hs2
        rw [hs2]
        simp [wdeg]
      · intro s hs
        rw [show (X 1 - X 0 - -X 0 : MvPolynomial (Fin 2) k) = X 1 by ring, support_X] at hs
        simp at hs
        rw [hs]
        simp [wdeg]
    · exact ⟨Finsupp.single 0 1, -1, by norm_num, by rw [map_neg]; rfl⟩
  · refine ⟨X 1, X 0, X 1, X 0, wdeg (Finsupp.single 1 1), wdeg (Finsupp.single 0 1),
      ?_, ?_, lead_X 1, lead_X 0, mono_X 1, mono_X 0, ?_⟩
    · refine ⟨-1, by norm_num, ?_⟩
      simp [pderiv_X]
    · intro h
      have h2 := congrArg Prod.fst h
      simp only at h2
      have := X_injective (σ := Fin 2) (R := k) h2
      exact absurd this (by decide)
    · simp [wdeg]
