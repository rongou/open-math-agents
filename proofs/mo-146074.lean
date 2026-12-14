import OMAStatements.S_mo_146074
import Mathlib.Algebra.Polynomial.Reverse

open OMA.S_mo_146074 Polynomial

private theorem initialCusp : scaled.trailingCoeff = y ^ 2 := by
  let p : Space[X] := C (y ^ 2) - C (x ^ 3) * X
  have hc : p.coeff 0 = y ^ 2 := by
    simp [p, ← map_pow]
  have hn : p.coeff 0 ≠ 0 := by simp [hc, y]
  have hp : p ≠ 0 := by
    rintro h
    simp_all
  have hs : scaled = p * X ^ 2 := by
    simp only [scaled, cusp, p, mul_pow, map_pow]
    ring
  rw [hs, trailingCoeff, natTrailingDegree_mul_X_pow hp,
    coeff_mul_X_pow, ← trailingCoeff, trailingCoeff_eq_coeff_zero hn, hc]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_146074.main) := by
  rintro ⟨equiv⟩
  let q := Ideal.Quotient.mk (Ideal.span {scaled.trailingCoeff})
  have squareZero : q y ^ 2 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, initialCusp]
    exact Ideal.subset_span rfl
  have eqZero : q y = 0 := by
    apply equiv.symm.injective
    simpa using congrArg equiv.symm squareZero
  rw [Ideal.Quotient.eq_zero_iff_mem, initialCusp, Ideal.mem_span_singleton] at eqZero
  simpa [y] using X_pow_dvd_iff.mp eqZero 1 (by decide)

