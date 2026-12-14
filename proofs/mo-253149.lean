import OMAStatements.S_mo_253149
import Mathlib

-- Credit: @Oceanswave
/-! Direct proof of `mo-253149`: first, `T 1` is a nonconstant unit in `LaurentPolynomial ℂ`.
Second, every unit `f` of `LaurentPolynomial ℂ` clears denominators via `exists_T_pow` to a
divisor of `X ^ (m + n)` in `ℂ[X]`, hence has the form `C a * T k` with `a ≠ 0` by
`dvd_prime_pow Polynomial.prime_X`. If `invert f = C c * f` with `c ≠ 0`, comparing supports
yields `{-k} = {k}`, forcing `k = 0` and `f = C a`. -/

open LaurentPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_253149.main := by
  constructor
  · refine ⟨T 1, isUnit_T 1, fun c hc => ?_⟩
    by_cases hc0 : c = 0
    · subst hc0
      rw [map_zero] at hc
      exact (isUnit_T (R := ℂ) 1).ne_zero hc
    · have h1 : C (1 : ℂ) * T 1 = C c * T 0 := by
        rw [map_one, one_mul, T_zero, mul_one]
        exact hc
      have hsupp := congrArg (fun r : LaurentPolynomial ℂ => r.coeff.support) h1
      rw [support_coeff_C_mul_T_of_ne_zero one_ne_zero 1,
        support_coeff_C_mul_T_of_ne_zero hc0 0] at hsupp
      exact one_ne_zero (Finset.singleton_injective hsupp)
  · rintro f hf ⟨c, hc, hinv⟩
    obtain ⟨g, hfg⟩ := hf.exists_right_inv
    obtain ⟨m, p, hp⟩ := f.exists_T_pow
    obtain ⟨n, q, hq⟩ := g.exists_T_pow
    have hpq : p * q = Polynomial.X ^ (m + n) := by
      apply Polynomial.toLaurent_injective
      calc Polynomial.toLaurent (p * q)
          = Polynomial.toLaurent p * Polynomial.toLaurent q := map_mul _ p q
        _ = (f * T m) * (g * T n) := by rw [hp, hq]
        _ = (f * g) * (T m * T n) := by ring
        _ = 1 * T ((m : ℤ) + (n : ℤ)) := by rw [hfg, ← T_add]
        _ = T ((m + n : ℕ) : ℤ) := by rw [one_mul, Int.natCast_add]
        _ = Polynomial.toLaurent (Polynomial.X ^ (m + n)) :=
              (Polynomial.toLaurent_X_pow (m + n)).symm
    obtain ⟨i, _, hassoc⟩ := (dvd_prime_pow Polynomial.prime_X (m + n)).mp ⟨q, hpq.symm⟩
    obtain ⟨v, hv⟩ := hassoc.symm
    obtain ⟨a, ha_unit, ha⟩ := Polynomial.isUnit_iff.mp v.isUnit
    have ha0 : a ≠ 0 := ha_unit.ne_zero
    have hp_eq : p = Polynomial.C a * Polynomial.X ^ i := by
      rw [← hv, ← ha, mul_comm]
    let k : ℤ := (i : ℤ) - (m : ℤ)
    have hf_eq : f = C a * T k := by
      calc f = (f * T m) * T (-(m : ℤ)) := by
            rw [mul_assoc, ← T_add, add_neg_cancel, T_zero, mul_one]
        _ = Polynomial.toLaurent p * T (-(m : ℤ)) := by rw [← hp]
        _ = (C a * T i) * T (-(m : ℤ)) := by rw [hp_eq, Polynomial.toLaurent_C_mul_X_pow]
        _ = C a * T k := by rw [mul_assoc, ← T_sub]
    have heq : C a * T (-k) = C (c * a) * T k := by
      have h1 := hinv
      rw [hf_eq, map_mul, invert_C, invert_T] at h1
      rw [h1, ← mul_assoc, ← map_mul]
    have hsupp := congrArg (fun r : LaurentPolynomial ℂ => r.coeff.support) heq
    rw [support_coeff_C_mul_T_of_ne_zero ha0 (-k),
      support_coeff_C_mul_T_of_ne_zero (mul_ne_zero hc ha0) k] at hsupp
    have hk : k = 0 := by
      have hneg : -k = k := Finset.singleton_injective hsupp
      omega
    refine ⟨a, ha0, ?_⟩
    rw [hf_eq, hk, T_zero, mul_one]
