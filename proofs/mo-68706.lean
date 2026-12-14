import OMAStatements.S_mo_68706
import Mathlib
open Polynomial
theorem OMA.solution : type_of% @OMA.S_mo_68706.main := by
  refine ⟨?_, ?_⟩
  · intro R S _ _ _ _ x hx
    calc ringKrullDim S ≤ ringKrullDim R[X] := ringKrullDim_le_of_surjective _ hx
      _ = ringKrullDim R + 1 := Polynomial.ringKrullDim_of_isNoetherianRing
  · intro R _ _ _
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
    have inj := IsFractionRing.injective R (FractionRing R)
    have hne : algebraMap R (FractionRing R) π ≠ 0 :=
      (map_ne_zero_iff _ inj).2 hπ.ne_zero
    refine ⟨(algebraMap R (FractionRing R) π)⁻¹, inj, ?_, ?_, ?_, ?_, ?_⟩
    · intro z
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) z
      have hb' : b ≠ 0 := nonZeroDivisors.ne_zero hb
      obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb' hπ
      refine ⟨C (a * ↑u⁻¹) * X ^ n, ?_⟩
      rw [hu]
      simp [map_mul, mul_pow, div_eq_mul_inv]
      ring
    · refine ⟨C π * X - 1, ?_, ?_⟩
      · intro h
        have := congrArg (fun p => p.coeff 1) h
        simp [coeff_one] at this
        exact hπ.ne_zero this
      · simp [hne]
    · intro h
      obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 h
      have : algebraMap R (FractionRing R) (π * y) = algebraMap R (FractionRing R) 1 := by
        rw [map_mul, hy]; simp [hne]
      have := inj this
      exact hπ.not_isUnit (IsUnit.of_mul_eq_one _ this)
    · exact ringKrullDim_eq_zero_of_field _
    · exact?
