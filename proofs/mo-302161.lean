import OMAStatements.S_mo_302161
import Mathlib.RingTheory.Localization.FractionRing

open Polynomial OMA.S_mo_302161

theorem OMA.solution : type_of% @OMA.S_mo_302161.main := by
  constructor
  · intro K _ _ t ht
    refine ⟨-C (C t⁻¹), C (C (t⁻¹ / 3)) * C X, C (C (t⁻¹ / 2)) * X, ?_⟩
    have h2 : (2 : Polynomial (Polynomial K)) = C (C 2) := by
      rw [← map_ofNat C, ← map_ofNat C]
    have h3 : (3 : Polynomial (Polynomial K)) = C (C 3) := by
      rw [← map_ofNat C, ← map_ofNat C]
    rw [h2, h3]
    have hinv : t⁻¹ * t = 1 := inv_mul_cancel₀ ht
    have h2ne : (2 : K) ≠ 0 := by norm_num
    have h3ne : (3 : K) ≠ 0 := by norm_num
    have h3c : t⁻¹ / 3 * 3 = t⁻¹ := div_mul_cancel₀ t⁻¹ h3ne
    have h2c : t⁻¹ / 2 * 2 = t⁻¹ := div_mul_cancel₀ t⁻¹ h2ne
    have h1 : (C (C t⁻¹) : Polynomial (Polynomial K)) * C (C t) = 1 := by
      rw [← map_mul, ← map_mul, hinv, map_one, map_one]
    have h3m : (C (C (t⁻¹ / 3)) : Polynomial (Polynomial K)) * C (C 3) = C (C t⁻¹) := by
      rw [← map_mul, ← map_mul, h3c]
    have h2m : (C (C (t⁻¹ / 2)) : Polynomial (Polynomial K)) * C (C 2) = C (C t⁻¹) := by
      rw [← map_mul, ← map_mul, h2c]
    have hX3 : (C X : Polynomial (Polynomial K)) * C (X ^ 2) = C (X ^ 3) := by
      rw [← map_mul]
      ring_nf
    have hring :
        (-C (C t⁻¹) : Polynomial (Polynomial K)) * (X ^ 2 - C (X ^ 3) - C (C t)) +
          C (C (t⁻¹ / 3)) * C X * (-C (C (3 : K)) * C (X ^ 2)) +
          C (C (t⁻¹ / 2)) * X * (C (C (2 : K)) * X) =
        -C (C t⁻¹) * X ^ 2 + C (C t⁻¹) * C (X ^ 3) + (C (C t⁻¹) * C (C t)) -
          (C (C (t⁻¹ / 3)) * C (C (3 : K))) * (C X * C (X ^ 2)) +
          (C (C (t⁻¹ / 2)) * C (C (2 : K))) * X ^ 2 := by ring
    rw [hring, h1, h3m, h2m, hX3]
    ring
  · intro hIC
    have hu2_mem : (X ^ 2 : Polynomial ℂ) ∈ CuspRing := by
      change (X ^ 2 : Polynomial ℂ).coeff 1 = 0
      simp [Polynomial.coeff_X_pow]
    have hu3_mem : (X ^ 3 : Polynomial ℂ) ∈ CuspRing := by
      change (X ^ 3 : Polynomial ℂ).coeff 1 = 0
      simp [Polynomial.coeff_X_pow]
    let u2 : CuspRing := ⟨X ^ 2, hu2_mem⟩
    let u3 : CuspRing := ⟨X ^ 3, hu3_mem⟩
    have hu2_ne : u2 ≠ 0 := by
      intro h0
      have h1 : (X ^ 2 : Polynomial ℂ) = 0 := congrArg Subtype.val h0
      exact pow_ne_zero 2 Polynomial.X_ne_zero h1
    let K := FractionRing CuspRing
    let α : K := algebraMap CuspRing K u3 / algebraMap CuspRing K u2
    have hα_int : IsIntegral CuspRing α := by
      refine ⟨Polynomial.X ^ 2 - Polynomial.C u2, ?_, ?_⟩
      · exact Polynomial.monic_X_pow_sub_C u2 (by norm_num)
      · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
        have hu2_K : algebraMap CuspRing K u2 ≠ 0 := by
          intro h0
          exact hu2_ne (IsFractionRing.injective CuspRing K (by simpa using h0))
        have hrel : u3 ^ 2 = u2 ^ 3 := by
          apply Subtype.ext
          change (X ^ 3 : Polynomial ℂ) ^ 2 = (X ^ 2 : Polynomial ℂ) ^ 3
          ring
        have hrelK : (algebraMap CuspRing K u3) ^ 2 = (algebraMap CuspRing K u2) ^ 3 := by
          rw [← map_pow, ← map_pow, hrel]
        have hα2 : α ^ 2 = algebraMap CuspRing K u2 := by
          dsimp only [α]
          rw [div_pow, div_eq_iff (pow_ne_zero 2 hu2_K), hrelK]
          ring
        rw [hα2, sub_self]
    obtain ⟨y, hy⟩ := hIC.algebraMap_eq_of_integral hα_int
    have hu2_K : algebraMap CuspRing K u2 ≠ 0 := by
      intro h0
      exact hu2_ne (IsFractionRing.injective CuspRing K (by simpa using h0))
    have hyu2_K : algebraMap CuspRing K (y * u2) = algebraMap CuspRing K u3 := by
      rw [map_mul, hy]
      dsimp only [α]
      exact div_mul_cancel₀ _ hu2_K
    have hyu2 : y * u2 = u3 := IsFractionRing.injective CuspRing K hyu2_K
    have hpoly : y.1 * (X ^ 2 : Polynomial ℂ) = X ^ 3 := congrArg Subtype.val hyu2
    have hcoeff := congrArg (fun p : Polynomial ℂ => p.coeff 3) hpoly
    have hlhs : (y.1 * (X ^ 2 : Polynomial ℂ)).coeff 3 = y.1.coeff 1 := by
      simpa using Polynomial.coeff_mul_X_pow y.1 2 1
    have hrhs : (X ^ 3 : Polynomial ℂ).coeff 3 = 1 := by
      simp [Polynomial.coeff_X_pow]
    have hy1 : y.1.coeff 1 = 0 := y.2
    rw [hlhs, hrhs, hy1] at hcoeff
    exact zero_ne_one hcoeff
