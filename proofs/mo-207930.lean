import OMAStatements.S_mo_207930
import Mathlib

/-! Disproof. Every generator `p + 1` is a positive rational, and the positive units form a
subgroup of `ℚˣ`, so the closure lies inside it and does not contain `-1`. Hence the closure is
not all of `ℚˣ`. (Elliott's question concerns the positive rationals; as formalized, with all of
`ℚˣ`, the answer is no.) -/

namespace OMA.P_mo_207930
open OMA.S_mo_207930

theorem not_main : ¬ (Subgroup.closure {u : ℚˣ | ∃ p : ℕ, p.Prime ∧ u = shifted p} = ⊤) := by
  intro h
  have hle : Subgroup.closure {u : ℚˣ | ∃ p, p.Prime ∧ u = shifted p} ≤ Units.posSubgroup ℚ := by
    rw [Subgroup.closure_le]
    rintro u ⟨p, _, rfl⟩
    show (0 : ℚ) < ((shifted p : ℚˣ) : ℚ)
    simp only [shifted, Units.val_mk0]
    positivity
  have hm : (-1 : ℚˣ) ∈ Units.posSubgroup ℚ := hle (h ▸ Subgroup.mem_top _)
  have : (0 : ℚ) < ((-1 : ℚˣ) : ℚ) := hm
  norm_num at this

end OMA.P_mo_207930

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_207930.main) := OMA.P_mo_207930.not_main
