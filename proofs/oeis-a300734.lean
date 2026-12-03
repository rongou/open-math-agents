import OMAStatements.S_oeis_a300734
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic

open PowerSeries

namespace OMA.P_oeis_a300734

private lemma dvd_mul_of_sq_sub {n k : ℕ} {a C : ℤ} (hkn : k < n)
    (ha : ((k ^ 2 : ℕ) : ℤ) ∣ a) (hC : ((n ^ 2 : ℕ) : ℤ) ∣ ((n - k : ℕ) : ℤ) * C) :
    ((n ^ 2 : ℕ) : ℤ) ∣ a * C := by
  set d := Nat.gcd (n ^ 2) (n - k)
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ (by omega)
  have hdM := Nat.gcd_dvd_left (n ^ 2) (n - k)
  have hdm := Nat.gcd_dvd_right (n ^ 2) (n - k)
  have hd_k2 : (d : ℤ) ∣ a := dvd_trans (Int.ofNat_dvd.mpr (by
    rw [show k ^ 2 = n ^ 2 - (n + k) * (n - k) by
      have : (n + k) * (n - k) + k ^ 2 = n ^ 2 := by zify [hkn.le]; ring
      omega]
    exact Nat.dvd_sub hdM (dvd_mul_of_dvd_right hdm (n + k)))) ha
  have hM'_C : ((n ^ 2 / d : ℕ) : ℤ) ∣ C := by
    refine (Nat.isCoprime_iff_coprime.mpr (Nat.coprime_div_gcd_div_gcd hd_pos)).dvd_of_dvd_mul_left ?_
    obtain ⟨q, hq⟩ := hC
    have hM : n ^ 2 = d * (n ^ 2 / d) := (Nat.mul_div_cancel' hdM).symm
    have hm : n - k = d * ((n - k) / d) := (Nat.mul_div_cancel' hdm).symm
    rw [hM, hm, Nat.cast_mul, Nat.cast_mul] at hq
    exact ⟨q, mul_left_cancel₀ (by positivity : (d : ℤ) ≠ 0) (by linarith)⟩
  rw [← Nat.mul_div_cancel' hdM, Nat.cast_mul]
  exact mul_dvd_mul hd_k2 hM'_C

theorem solution : type_of% @OMA.S_oeis_a300734.main := by
  intro A hA0 hA1 hEq
  let B : PowerSeries ℤ := Ring.inverse A
  have hB0 : constantCoeff B = 1 := by
    have h := congrArg constantCoeff (Ring.mul_inverse_cancel A (isUnit_iff_constantCoeff.mpr (by rw [hA0]; exact isUnit_one)))
    rwa [map_mul, hA0, one_mul, map_one] at h
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | r
    · omega
    · simp [hA1]
    · set n := r + 2
      have h0 := hEq n (by omega)
      set g : PowerSeries ℤ := X * B ^ (2 * n ^ 2)
      have hg0 : constantCoeff g = 0 := by dsimp only [g]; rw [map_mul, constantCoeff_X, zero_mul]
      have hg : HasSubst g := HasSubst.of_constantCoeff_zero hg0
      rw [coeff_subst' hg] at h0
      simp only [smul_eq_mul] at h0
      rw [show (∑ᶠ d, coeff d A * coeff n (g ^ d)) = ∑ d ∈ Finset.range (n + 1), coeff d A * coeff n (g ^ d) from
        finsum_eq_sum_of_support_subset _ fun d hd => by
          simp only [Function.mem_support, ne_eq, Finset.mem_coe, Finset.mem_range] at hd ⊢
          by_contra hge
          exact hd (by rw [show g ^ d = X ^ d * (B ^ (2 * n ^ 2)) ^ d from mul_pow _ _ _,
            coeff_X_pow_mul', if_neg (by omega), mul_zero])] at h0
      rw [Finset.sum_range_succ, Finset.sum_range_succ'] at h0
      have hterm0 : coeff 0 A * coeff n (g ^ 0) = 0 := by rw [pow_zero, coeff_one, if_neg (by omega), mul_zero]
      have hterm_n : coeff n (g ^ n) = 1 := by
        simp only [g, mul_pow, ← pow_mul, coeff_X_pow_mul', le_rfl, ↓reduceIte, Nat.sub_self,
          coeff_zero_eq_constantCoeff, map_pow, hB0, one_pow]
      rw [hterm0, add_zero, hterm_n, mul_one] at h0
      rw [show coeff n A = - ∑ j ∈ Finset.range (r + 1), coeff (j + 1) A * coeff n (g ^ (j + 1)) by linarith, dvd_neg]
      refine Finset.dvd_sum fun j hj => ?_
      have hkn : j + 1 < n := by have := Finset.mem_range.mp hj; omega
      rw [show coeff n (g ^ (j + 1)) = coeff (n - (j + 1)) (B ^ ((j + 1) * (2 * n ^ 2))) by
        simp only [g, mul_pow, ← pow_mul, mul_comm (2 * n ^ 2) (j + 1), coeff_X_pow_mul', hkn.le, ↓reduceIte]]
      have hC_dvd : ((n ^ 2 : ℕ) : ℤ) ∣ ((n - (j + 1) : ℕ) : ℤ) * coeff (n - (j + 1)) (B ^ ((j + 1) * (2 * n ^ 2))) := by
        set e := (j + 1) * (2 * n ^ 2)
        have hd := congrArg (coeff (n - (j + 1) - 1)) (derivative_pow (R := ℤ) B e)
        rw [coeff_derivative, show n - (j + 1) - 1 + 1 = n - (j + 1) by omega,
          show ((n - (j + 1) - 1 : ℕ) : ℤ) + 1 = ((n - (j + 1) : ℕ) : ℤ) by omega,
          show (e : PowerSeries ℤ) = C (e : ℤ) by simp, mul_assoc, coeff_C_mul] at hd
        refine dvd_trans (Int.ofNat_dvd.mpr (⟨2 * (j + 1), by ring⟩ : n ^ 2 ∣ e))
          ⟨coeff (n - (j + 1) - 1) (B ^ (e - 1) * derivative ℤ B), by linarith⟩
      exact dvd_mul_of_sq_sub hkn (ih (j + 1) hkn (by omega)) hC_dvd

end OMA.P_oeis_a300734

theorem OMA.solution : type_of% @OMA.S_oeis_a300734.main := OMA.P_oeis_a300734.solution
