import OMAStatements.S_mo_294379

open OMA.S_mo_294379

namespace OMA.Mo294379

def pointEval : Space Unit ≃ₜ unitInterval where
  toFun f := f.val ()
  invFun t := ⟨fun _ => t, continuous_const.upperSemicontinuous⟩
  left_inv f := Subtype.ext (funext (fun u => by cases u; rfl))
  right_inv _ := rfl
  continuous_toFun := (continuous_apply ()).comp continuous_subtype_val
  continuous_invFun := (continuous_pi (fun _ => continuous_id)).subtype_mk _

end OMA.Mo294379

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_294379.main) := by
  intro homogeneous
  let mid : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  let p := OMA.Mo294379.pointEval
  obtain ⟨h, hh⟩ := homogeneous Unit (p.symm 0) (p.symm mid)
  let e := (p.symm.trans h).trans p
  have hz : e 0 = mid := (congrArg p hh).trans (p.apply_symm_apply mid)
  rcases e.continuous.strictMono_of_inj e.injective with inc | dec
  · have bound := inc.monotone (show (0 : unitInterval) ≤ e.symm 0 from bot_le)
    rw [hz, e.apply_symm_apply] at bound
    change (1 / 2 : ℝ) ≤ 0 at bound
    norm_num at bound
  · have bound := dec.antitone (show (0 : unitInterval) ≤ e.symm 1 from bot_le)
    rw [hz, e.apply_symm_apply] at bound
    change (1 : ℝ) ≤ 1 / 2 at bound
    norm_num at bound
