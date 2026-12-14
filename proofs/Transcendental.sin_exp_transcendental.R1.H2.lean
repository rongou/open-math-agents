-- Credit: @longvvy
import OMAReductions.R_Transcendental_sin_exp_transcendental_R1
import Mathlib.FieldTheory.AlgebraicClosure

/-! The complex exponential satisfies a quadratic over the field of algebraic numbers
whenever its sine is algebraic. -/

open Polynomial

set_option maxHeartbeats 500000 in
theorem OMA.solution : OMA.R_Transcendental_sin_exp_transcendental_R1.H2 := by
  intro x _ _ hpoly hsin
  let z := Complex.exp (Complex.I * (x : ℂ))
  have hz : z ≠ 0 := Complex.exp_ne_zero _
  have hI : IsAlgebraic ℚ Complex.I := by
    refine ⟨X ^ 2 + 1, ?_, by simp⟩
    intro h
    have hc := congrArg (fun p : ℚ[X] => p.coeff 2) h
    simp [Polynomial.coeff_one] at hc
  have hs : IsAlgebraic ℚ (Real.sin x : ℂ) := hsin.algebraMap
  let K := algebraicClosure ℚ ℂ
  let a : K := ⟨2 * Complex.I * (Real.sin x : ℂ),
    mem_algebraicClosure_iff.mpr (((isAlgebraic_algebraMap (R := ℚ) (A := ℂ) 2).mul hI).mul hs)⟩
  have ha : algebraMap K ℂ a = 2 * Complex.I * (Real.sin x : ℂ) := rfl
  have hd : z - z⁻¹ = algebraMap K ℂ a := by
    rw [ha]
    change Complex.exp (Complex.I * (x : ℂ)) -
      (Complex.exp (Complex.I * (x : ℂ)))⁻¹ = _
    rw [← Complex.exp_neg, mul_comm Complex.I (x : ℂ), ← neg_mul]
    simp only [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_sin]
    ring
  let Q : K[X] := X ^ 2 - C a * X - 1
  have hQ : Q ≠ 0 := by
    intro h
    have hc := congrArg (fun p : K[X] => p.coeff 2) h
    simp [Q, Polynomial.coeff_one] at hc
  have hQz : aeval z Q = 0 := by
    simp only [Q, map_sub, map_pow, map_mul, map_one, aeval_X, aeval_C]
    rw [← hd]
    calc
      z ^ 2 - (z - z⁻¹) * z - 1 = z⁻¹ * z - 1 := by ring
      _ = 0 := by rw [inv_mul_cancel₀ hz, sub_self]
  have : Algebra.IsIntegral ℚ K := ⟨fun y => by
    apply (isIntegral_algHom_iff K.val Subtype.val_injective).mp
    exact (mem_algebraicClosure_iff' (F := ℚ) (E := ℂ)).mp y.property⟩
  have hzalg : IsAlgebraic ℚ z :=
    (isIntegral_trans (R := ℚ) (A := K) z (IsAlgebraic.isIntegral ⟨Q, hQ, hQz⟩)).isAlgebraic
  obtain ⟨P, hP, hPz⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).mpr hzalg
  refine hpoly (P * X ^ 2) (mul_ne_zero hP (pow_ne_zero _ X_ne_zero)) ?_ ?_
  · rw [natDegree_mul hP (pow_ne_zero _ X_ne_zero), natDegree_X_pow]
    omega
  · change aeval z (P * X ^ 2) = 0
    simp [hPz]
