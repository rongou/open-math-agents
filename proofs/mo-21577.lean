import OMAStatements.S_mo_21577
import Mathlib


open IsLocalRing Module

/-- The kernel of the projection `Q[eps] -> Q`, `a + b eps -> a`, is the nilradical. -/
lemma ker_fst : RingHom.ker (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom = nilradical (DualNumber ℚ) := by
  ext x
  rw [RingHom.mem_ker, mem_nilradical, TrivSqZeroExt.isNilpotent_iff_isNilpotent_fst]
  simp

/-- The dual numbers over `Q` do not form a field: `eps` is a nonzero nilpotent. -/
lemma not_field : ¬ IsField (DualNumber ℚ) := by
  intro h
  have hn : IsNilpotent (DualNumber.eps : DualNumber ℚ) := DualNumber.isNilpotent_eps
  have hne : (DualNumber.eps : DualNumber ℚ) ≠ 0 := by
    intro h0
    have := congrArg TrivSqZeroExt.snd h0
    simp at this
  let := h.toField
  exact hne (hn.eq_zero)


/-- The local ring `Q[x]/(x^2)` (the dual numbers) has a one dimensional cotangent space, while
its reduction `Q` has a zero dimensional one. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_21577.main) := by
  intro h
  have := h (DualNumber ℚ) ℚ (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom
    (fun r => ⟨TrivSqZeroExt.inl r, by simp⟩) ker_fst
  rw [IsLocalRing.finrank_cotangentSpace_eq_zero ℚ] at this
  exact not_field (IsLocalRing.finrank_cotangentSpace_eq_zero_iff.mp this.symm)
