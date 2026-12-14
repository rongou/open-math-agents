import OMAStatements.S_mo_333916
import Mathlib
open Polynomial
theorem OMA.solution : type_of% @OMA.S_mo_333916.main := by
  refine ⟨?_, fun ⟨e, h⟩ => ?_⟩
  · have : (7 : (ZMod 7)[X]) = 0 := by simpa using (CharP.cast_eq_zero (ZMod 7)[X] 7)
    rw [cyclotomic_three, map_ofNat C 2, map_ofNat C 4]
    linear_combination (X - 1) * this
  · have h3 := e.map_smul 2 1
    simp at h3
    exact (by decide : (1 : ZMod 7) ≠ 0) (e.map_eq_zero_iff.1 ((by decide : ∀ x : ZMod 7, 2*x=4*x → x=0) _ (h3.symm.trans (by simpa using h 1))))
