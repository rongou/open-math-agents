import OMAStatements.S_mo_82949
import Mathlib
open OMA.S_mo_82949 Matrix
private noncomputable def s : GL (Fin 2) ℂ := GeneralLinearGroup.mkOfDetNeZero !![0,1;1,0] (by simp [Matrix.det_fin_two])
private noncomputable def h : GO := GeneralLinearGroup.map PowerSeries.C s
private theorem bad : ¬ base (inc h) := by
  rintro ⟨a, ha, hz⟩
  have he := congrArg (fun u : GK => u.val 1 0) ha
  simp [inc] at he
  have hh := HahnSeries.ofPowerSeries_injective he
  rw [hh] at hz
  simp [h, GeneralLinearGroup.map_apply, s, GeneralLinearGroup.mkOfDetNeZero] at hz
private theorem good : base 1 := by
  refine ⟨1, map_one _, ?_⟩
  simp [Matrix.one_apply]
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_82949.main) := by
  rintro ⟨S,H⟩
  have eq := Quot.sound (Rel.balance (1 : GK) ((inc h)⁻¹) h)
  simp at eq
  have hs := (H 1 1).2 ⟨good, good⟩
  rw [← eq] at hs
  exact bad ((H _ _).1 hs).1
