import OMAStatements.S_mo_21577
import Mathlib
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_21577.main) := fun h => by
  have := h (DualNumber ℚ) ℚ (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom (fun r => ⟨.inl r, by simp⟩)
    (by ext; simp [mem_nilradical, TrivSqZeroExt.isNilpotent_iff_isNilpotent_fst])
  rw [IsLocalRing.finrank_cotangentSpace_eq_zero ℚ] at this
  have f := IsLocalRing.finrank_cotangentSpace_eq_zero_iff.1 this.symm
  let := f.toField
  simpa using congrArg TrivSqZeroExt.snd (DualNumber.isNilpotent_eps (R := ℚ)).eq_zero
