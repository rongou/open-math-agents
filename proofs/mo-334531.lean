import OMAStatements.S_mo_334531
import Mathlib
open OMA.S_mo_334531 MeasureTheory Set

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334531.main) := by
  intro h
  let l : ℝ ≃L[ℝ] E 1 := .ofFinrankEq (by simp)
  obtain ⟨m, -, hm, -⟩ := h ℝ ℝ 1 1 one_pos one_pos 0 0 l.toHomeomorph l.toHomeomorph.symm l.map_zero l.symm.map_zero volume (fun i => Icc (-2 ^ i) (2 ^ i)) (fun _ => isCompact_Icc)
    (iUnion_eq_univ_iff.2 fun x => (pow_unbounded_of_one_lt |x| one_lt_two).imp fun _ h => abs_le.1 h.le) 1 le_rfl
  let c (r : ℝ) : Rep volume (0 : ℝ) 1 := ⟨fun _ => r, measurable_const, by simp⟩
  refine edist_ne_top _ _ ((hm (c 0) (c 1)).trans (top_unique ((ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).ge.trans (ENNReal.tsum_le_tsum fun i => ?_))))
  simp [c, Real.volume_Icc]
  rw [← two_mul, ← pow_succ', ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, ← mul_pow, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]
