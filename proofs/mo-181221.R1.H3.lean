import OMAReductions.R_mo_181221_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-181221.lean (author @evnsnclr)
-- The declarations below are copied verbatim from that merged proof (only those this step uses), followed by this step's proof.


open OMA.S_mo_181221

section
variable {R C : Type} [CommRing R] [AddCommGroup C] [Module R C]

private abbrev subquotient (N D : Submodule R C) :=
  N ⧸ D.comap N.subtype

private def stepComplex (cut : ℤ) : FilteredComplex ℤ (ℤ × ℤ) where
  d := 0
  d_comp_d := by simp
  F p := if p < cut then ⊥ else ⊤
  mono := by
    intro p q hpq
    split_ifs <;> first | exact bot_le | exact le_top | omega
  d_maps := by intro p x hx; exact Submodule.zero_mem _
  bound_lo := cut - 1
  bound_hi := cut
  eq_bot_of_le := by
    intro p hp
    exact if_pos (by omega)
  eq_top_of_ge := by
    intro p hp
    exact if_neg (by omega)

private theorem pageWitness :
    ∃ (fc₁ fc₂ : FilteredComplex ℤ (ℤ × ℤ)),
      fc₁.d = fc₂.d ∧
      (∀ p : ℤ, p ≠ 1 → fc₁.F p = fc₂.F p) ∧
      (∃ x : EPage fc₁ 1 1, x ≠ 0) ∧ (∀ x : EPage fc₂ 1 1, x = 0) := by
  refine ⟨stepComplex 1, stepComplex 2, rfl, ?_, ?_, ?_⟩
  · intro p hp
    change (if p < 1 then ⊥ else ⊤ : Submodule ℤ (ℤ × ℤ)) =
      (if p < 2 then ⊥ else ⊤)
    split_ifs <;> first | rfl | omega
  · have hn : EPageNum (stepComplex 1) 1 1 = ⊤ := by
      simp [EPageNum, ZPage, stepComplex]
    have hd : EPageDen (stepComplex 1) 1 1 = ⊥ := by
      simp [EPageDen, BPage, stepComplex]
    change ∃ x : subquotient (EPageNum (stepComplex 1) 1 1)
      (EPageDen (stepComplex 1) 1 1), x ≠ 0
    rw [hn, hd]
    let v : (⊤ : Submodule ℤ (ℤ × ℤ)) := ⟨(1, 0), Submodule.mem_top⟩
    refine ⟨Submodule.Quotient.mk v, ?_⟩
    intro hx
    have hm := (Submodule.Quotient.mk_eq_zero _).mp hx
    change (1, 0) ∈ (⊥ : Submodule ℤ (ℤ × ℤ)) at hm
    simp at hm
  · have hn : EPageNum (stepComplex 2) 1 1 = ⊥ := by
      simp [EPageNum, ZPage, stepComplex]
    intro x
    obtain ⟨v, rfl⟩ := (Submodule.Quotient.mk_surjective _) x
    have hv : (v : ℤ × ℤ) = 0 := by
      have hle : EPageNum (stepComplex 2) 1 1 ≤ ⊥ := le_of_eq hn
      have hm : (v : ℤ × ℤ) ∈ (⊥ : Submodule ℤ (ℤ × ℤ)) := hle v.property
      simpa using hm
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    change (v : ℤ × ℤ) ∈ EPageDen (stepComplex 2) 1 1
    rw [hv]
    exact Submodule.zero_mem _

end

-- Step proof (proverF2t for @YevhenDiachenko0): `H3` is the copied root's page witness.
theorem OMA.solution : OMA.R_mo_181221_R1.H3 := pageWitness
