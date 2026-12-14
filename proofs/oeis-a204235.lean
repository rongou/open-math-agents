import OMAStatements.S_oeis_a204235

-- Original Lean proof by @bnb9001.
-- Previous shortening by @umarsxlim.

open Matrix OMA.S_oeis_a204235 in
theorem OMA.solution : type_of% @OMA.S_oeis_a204235.main := by
  refine fun n hn => ⟨fun ⟨k, hk⟩ => ?_, by rintro (rfl | rfl) <;> decide⟩
  by_contra h
  have e : (a n : ZMod 2) = ((toep n).map (Nat.cast : ℕ → ZMod 2)).det := by
    rw [a, permanent, det_apply', Nat.cast_sum]
    exact Finset.sum_congr rfl fun σ _ => by
      simp [← ZMod.natAbs_mod_two (σ.sign : ℤ)]
  rw [det_zero_of_row_eq (i := ⟨0, by omega⟩) (j := ⟨2, by omega⟩) (by simp [Fin.ext_iff]) ?_, ZMod.natCast_eq_zero_iff] at e
  · omega
  funext j
  simp [toep, show (2 : ZMod 2) = 0 by decide]
