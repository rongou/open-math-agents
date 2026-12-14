import OMAStatements.S_mo_508373
import Mathlib

private lemma eval_map {R K : Type*} [CommRing R] [CommRing K] [Algebra R K] (x : R) (q : Polynomial ℤ) :
    algebraMap R K (Polynomial.eval₂ (Int.castRingHom R) x q) =
      Polynomial.eval₂ (Int.castRingHom K) (algebraMap R K x) q := by
  induction q using Polynomial.induction_on' with
  | add p q ihp ihq =>
      simp [Polynomial.eval₂_add, ihp, ihq]
  | monomial n a =>
      simp [Polynomial.eval₂_monomial, map_mul, map_pow]


 theorem OMA.solution : type_of% @OMA.S_mo_508373.main := by
  intro K _ _ R _ _ _ _ _ _ P _ f
  apply le_antisymm _ bot_le
  intro x hx
  change x = 0
  by_contra h
  have hy : algebraMap R K x ≠ 0 := by
    intro e
    apply h
    apply (IsFractionRing.injective R K)
    simpa using e
  have hk : IsAlgebraic ℤ (algebraMap R K x) :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ K).2 (Algebra.IsAlgebraic.isAlgebraic _)
  obtain ⟨q, hq, hroot⟩ :=
    hk.exists_nonzero_coeff_and_aeval_eq_zero
      (mem_nonZeroDivisors_of_ne_zero hy)
  have hR : Polynomial.eval₂ (Int.castRingHom R) x q = 0 := by
    apply (IsFractionRing.injective R K)
    rw [map_zero]
    rw [eval_map]
    simpa [Polynomial.aeval_def] using hroot
  have hh := congrArg (algebraMap R P.ResidueField) hR
  have hx' := Ideal.algebraMap_residueField_eq_zero.mpr hx
  simp [hx'] at hh
  have hq0 : (algebraMap R P.ResidueField) (q.coeff 0) = 0 := by
    simpa using hh
  have hq0' : f (q.coeff 0) = 0 := by
    simpa using hq0
  have hq0q : (q.coeff 0 : ℚ) = 0 := by
    apply f.injective
    simpa using hq0'
  exact hq (by exact_mod_cast hq0q)
