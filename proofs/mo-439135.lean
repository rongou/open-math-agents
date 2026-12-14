import OMAStatements.S_mo_439135
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_439135.main := by
  intro V _ G c a b d hab had hbd hca hcb hcd hnab hnad hnbd
  rintro ⟨f, r, _, _, hf⟩
  have ha := (hf c a hca.ne).mp hca
  have hb := (hf c b hcb.ne).mp hcb
  have hd := (hf c d hcd.ne).mp hcd
  have hab' : r ≤ dist (f a) (f b) := le_of_not_gt (fun h => hnab ((hf a b hab).mpr h))
  have had' : r ≤ dist (f a) (f d) := le_of_not_gt (fun h => hnad ((hf a d had).mpr h))
  have hbd' : r ≤ dist (f b) (f d) := le_of_not_gt (fun h => hnbd ((hf b d hbd).mpr h))
  simp only [Real.dist_eq, abs_lt, le_abs] at ha hb hd hab' had' hbd'
  obtain h | h := hab' <;> obtain k | k := had' <;> obtain l | l := hbd' <;> linarith

