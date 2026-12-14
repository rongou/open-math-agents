import OMAStatements.S_mo_513334
import Mathlib

open OMA.S_mo_513334

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_513334.main) := by
  intro h
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  let E : WeierstrassCurve (ZMod 3) := ⟨0,0,0,-1,0⟩
  have he : E.IsElliptic := ⟨isUnit_iff_ne_zero.mpr (by decide)⟩
  have ht : frobTrace E = 0 := by decide
  let π : ℂ := Complex.I * Real.sqrt 3
  have hpi : π^2 = -3 := by
    dsimp [π]
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have heq := h 3 E he π (by rw [ht,hpi]; norm_num) 2 (by decide)
  have hm : π ∈ IntermediateField.adjoin ℚ ({π^2} : Set ℂ) := heq.symm ▸ IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton π)
  have hb : IntermediateField.adjoin ℚ ({π^2} : Set ℂ) ≤ ⊥ := by
    apply IntermediateField.adjoin_le_iff.mpr
    simpa [hpi] using (show (-3 : ℂ) ∈ (⊥ : IntermediateField ℚ ℂ) by norm_num)
  obtain ⟨q,hq⟩ := IntermediateField.mem_bot.mp (hb hm)
  have hi := congrArg Complex.im hq
  simp [π, Complex.mul_im] at hi
  linarith [Real.sqrt_pos.mpr (show (0:ℝ) < 3 by norm_num)]
