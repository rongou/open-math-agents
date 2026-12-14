import OMAStatements.S_mo_403814
import Mathlib
open OMA.S_mo_403814
private theorem coord_id (k m h p : Spin) (u : Tang) (hn : br m h = 1) : coord k h u * br m p - coord k m u * br h p = coord k p u := by
  calc
    _ = coord k p u * br m h := by unfold coord br; ring
    _ = _ := by rw [hn, mul_one]
private theorem area_id (k m p : Spin) (u : Tang) : area p (barChi k m) u = -(br m p * coord k p u) := by
  unfold area barChi coord br
  dsimp
  ring
theorem OMA.solution : type_of% @OMA.S_mo_403814.main := by
  intro k m p hk hm hp phi u v
  rw [coord_id k m (hat m) p v hm, coord_id k m (hat m) p u hm]
  unfold omega
  rw [area_id, area_id]
  have hz : br (barChi k m).fibre p = 0 := by simp [br, barChi]
  rw [hz]
  ring
