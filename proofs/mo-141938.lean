import OMAStatements.S_mo_141938
import Mathlib

/-!
The coefficient formula for Hasse derivatives gives the divided-power law, and in particular
evaluation at 0 composed with the i-th Hasse derivative is the i-th coefficient. A functional
killing the multiples of X^(N+1) is determined by its values on 1, X, ..., X^N, hence is a
combination of the first N+1 coefficients. In characteristic p, the coefficient p-1 of a
derivative carries the factor p = 0, while the coefficient p is nonzero on X^p.
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_141938.main := by
  intro K _ p _ _
  have h2 : ∀ i j : ℕ, (OMA.S_mo_141938.delta K i).comp (hasseDeriv j) =
      ((i + j).choose j : K) • OMA.S_mo_141938.delta K (i + j) := by
    intro i j
    refine LinearMap.ext fun f => ?_
    simp only [LinearMap.comp_apply, OMA.S_mo_141938.delta, lcoeff_apply, LinearMap.smul_apply,
      smul_eq_mul, hasseDeriv_coeff]
  have hZ : ∀ i : ℕ, (OMA.S_mo_141938.delta K 0).comp (hasseDeriv i) =
      OMA.S_mo_141938.delta K i := by
    intro i
    rw [h2, zero_add, Nat.choose_self, Nat.cast_one, one_smul]
  refine ⟨fun N u => ?_, h2, ?_, hZ p, ?_⟩
  · simp_rw [hZ]
    constructor
    · intro hu
      refine ⟨fun i => u (X ^ i), LinearMap.ext fun f => ?_⟩
      have hdiv : X ^ (N + 1) ∣ f - ∑ i ∈ Finset.range (N + 1), C (f.coeff i) * X ^ i := by
        rw [X_pow_dvd_iff]
        intro d hd
        rw [coeff_sub, finsetSum_coeff]
        simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
          Finset.mem_range, hd, ↓reduceIte, sub_self]
      have h0 := hu _ hdiv
      rw [map_sub, sub_eq_zero, map_sum] at h0
      rw [h0, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← smul_eq_C_mul, map_smul]
      simp only [LinearMap.smul_apply, OMA.S_mo_141938.delta, lcoeff_apply, smul_eq_mul]
      exact mul_comm _ _
    · rintro ⟨a, rfl⟩ f hf
      rw [X_pow_dvd_iff] at hf
      rw [LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [LinearMap.smul_apply, OMA.S_mo_141938.delta, lcoeff_apply,
        hf i (Finset.mem_range.mp hi), smul_zero]
  · refine LinearMap.ext fun f => ?_
    have hp : ((p - 1 : ℕ) : K) + 1 = 0 := by
      rw [← Nat.cast_add_one, Nat.sub_add_cancel (Fact.out : p.Prime).one_le,
        CharP.cast_eq_zero]
    simp only [LinearMap.comp_apply, OMA.S_mo_141938.delta, lcoeff_apply, LinearMap.zero_apply,
      coeff_derivative]
    rw [hp, mul_zero]
  · intro h
    have h' := LinearMap.congr_fun h (X ^ p)
    simp [OMA.S_mo_141938.delta] at h'
