import OMAStatements.S_mo_297253
import Mathlib.Tactic.NormNum

open OMA.S_mo_297253

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_297253.main) := by
  intro h
  let E : ℝ × ℝ := (0, 1)
  have heff : IsEffective E := by
    refine ⟨0, 1, le_rfl, zero_le_one, ?_⟩
    simp [E]
  have hne : E ≠ (0, 0) := by
    intro he
    have hs := congrArg Prod.snd he
    norm_num [E] at hs
  have hinter : inter E E = -1 := by
    norm_num [E, inter]
  have hcup (c : ℂ) : cupDeg2 E c = -c := by
    simp [cupDeg2, hinter]
  have hhl : SatisfiesHardLefschetz E := by
    refine ⟨Function.bijective_id, ?_, ?_⟩
    · intro a b hab
      simpa only [hcup, neg_inj] using hab
    · intro c
      exact ⟨-c, by simp [hcup]⟩
  have hp := (h E heff hne hhl).1
  norm_num [hinter] at hp
