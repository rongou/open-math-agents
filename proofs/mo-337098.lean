import OMAStatements.S_mo_337098

open CategoryTheory
open OMA.S_mo_337098

theorem OMA.solution : type_of% @OMA.S_mo_337098.main := by
  intro C D _ _ L W _ sat X Y
  constructor
  · intro hcalc
    letI : W.HasLeftCalculusOfFractions := hcalc
    constructor
    · rintro ⟨e⟩
      obtain ⟨φ, he⟩ := Localization.exists_leftFraction L W e.hom
      refine ⟨φ.Y', φ.f, φ.s, sat φ.f ?_, φ.hs⟩
      rw [← φ.map_comp_map_s L (Localization.inverts L W), ← he]
      infer_instance
    · rintro ⟨Z, f, g, hf, hg⟩
      exact ⟨Localization.isoOfHom L W f hf ≪≫ (Localization.isoOfHom L W g hg).symm⟩
  · intro hcalc
    letI : W.HasRightCalculusOfFractions := hcalc
    constructor
    · rintro ⟨e⟩
      obtain ⟨φ, he⟩ := Localization.exists_rightFraction L W e.hom
      refine ⟨φ.X', φ.s, φ.f, φ.hs, sat φ.f ?_⟩
      rw [← φ.map_s_comp_map L (Localization.inverts L W), ← he]
      infer_instance
    · rintro ⟨Z, f, g, hf, hg⟩
      exact ⟨(Localization.isoOfHom L W f hf).symm ≪≫ Localization.isoOfHom L W g hg⟩
