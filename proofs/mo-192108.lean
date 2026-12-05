import OMAStatements.S_mo_192108
import Mathlib

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_192108.main := by
  intro A _ _ _ _ _
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' (Subring.center A) A
  have hS := LinearMap.shortExact_shortComplexKer hf
  haveI : Module.Free (Subring.center A) (LinearMap.ker f) := inferInstance
  have h1 : Projective (ModuleCat.of (Subring.center A) (LinearMap.ker f)) :=
    (IsProjective.iff_projective _).1 inferInstance
  have h2 : Projective (ModuleCat.of (Subring.center A) (Fin n → Subring.center A)) :=
    (IsProjective.iff_projective _).1 inferInstance
  have h1' : HasProjectiveDimensionLT (ModuleCat.of (Subring.center A) (LinearMap.ker f)) 1 :=
    inferInstance
  have h2' : HasProjectiveDimensionLT
      (ModuleCat.of (Subring.center A) (Fin n → Subring.center A)) (1 + 1) :=
    inferInstance
  have h3 : HasProjectiveDimensionLT (ModuleCat.of (Subring.center A) A) (1 + 1) :=
    hS.hasProjectiveDimensionLT_X₃ 1 h1' h2'
  have h4 : projectiveDimension (ModuleCat.of (Subring.center A) A) ≤ ((1 : ℕ) : WithBot ℕ∞) :=
    (projectiveDimension_le_iff _ 1).2 h3
  exact_mod_cast h4
