import OMAStatements.S_oeis_a228095
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic

namespace OMA.P_oeis_a228095

open OMA.S_oeis_a228095

private lemma prove_a228095 (p : ℕ) [Fact p.Prime] (hp6 : p % 6 = 5) :
    (sunMatrix p).det = 0 := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have : NeZero p := ⟨hp.ne_zero⟩
  have hsum0 : ∑ x : ZMod p, (quadraticChar (ZMod p) x : ℚ) = 0 := by
    have h := congrArg (Int.cast (R := ℚ)) (quadraticChar_sum_zero (F := ZMod p) (by rwa [ZMod.ringChar_zmod_n]))
    simpa using h
  have hcube : Function.Bijective (fun u : ZMod p => u ^ 3) := by
    refine Finite.injective_iff_bijective.mp fun u1 u2 h => ?_
    have hinv : ∀ u : ZMod p, (u ^ 3) ^ ((2 * p - 1) / 3) = u := fun u => by
      rw [← pow_mul, show 3 * ((2 * p - 1) / 3) = 2 * (p - 1) + 1 by omega, pow_succ, mul_comm 2, pow_mul]
      by_cases hu : u = 0
      · subst hu; simp
      · rw [ZMod.pow_card_sub_one_eq_one hu, one_pow, one_mul]
    simpa [hinv] using congrArg (· ^ ((2 * p - 1) / 3)) h
  have hchar : ∑ t : ZMod p, (quadraticChar (ZMod p) (1 + 3 * t + 3 * t ^ 2) : ℚ) * (quadraticChar (ZMod p) t : ℚ) = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), MulChar.map_zero, Int.cast_zero, mul_zero, zero_add]
    have hbij : ∑ t ∈ Finset.univ.erase (0 : ZMod p),
        (quadraticChar (ZMod p) (1 + 3 * t + 3 * t ^ 2) : ℚ) * (quadraticChar (ZMod p) t : ℚ) =
        ∑ u ∈ Finset.univ.erase (1 : ZMod p), (quadraticChar (ZMod p) (u ^ 3 - 1) : ℚ) := by
      refine Finset.sum_bij (fun t _ => 1 + t⁻¹)
        (fun t ht => Finset.mem_erase.mpr ⟨fun h1 => (Finset.mem_erase.mp ht).1 (inv_eq_zero.mp (by linear_combination h1)), Finset.mem_univ _⟩)
        (fun _ _ _ _ h => inv_injective (by linear_combination h))
        (fun u hu => ⟨(u - 1)⁻¹, Finset.mem_erase.mpr ⟨inv_ne_zero (sub_ne_zero.mpr (Finset.mem_erase.mp hu).1), Finset.mem_univ _⟩, by rw [inv_inv]; ring⟩)
        fun t ht => ?_
      have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
      have hid : (1 + 3 * t + 3 * t ^ 2) * t = (t ^ 2) ^ 2 * ((1 + t⁻¹) ^ 3 - 1) := by field_simp [ht0]; ring
      exact_mod_cast (by rw [← map_mul, hid, map_mul, map_pow, quadraticChar_sq_one (pow_ne_zero 2 ht0), one_mul] :
        quadraticChar (ZMod p) (1 + 3 * t + 3 * t ^ 2) * quadraticChar (ZMod p) t = quadraticChar (ZMod p) ((1 + t⁻¹) ^ 3 - 1))
    rw [hbij, show ∑ u ∈ Finset.univ.erase (1 : ZMod p), (quadraticChar (ZMod p) (u ^ 3 - 1) : ℚ) =
        ∑ u : ZMod p, (quadraticChar (ZMod p) (u ^ 3 - 1) : ℚ) by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : ZMod p))]; simp]
    rw [Fintype.sum_bijective _ hcube _ (fun v => (quadraticChar (ZMod p) (v - 1) : ℚ)) (fun _ => rfl),
      Fintype.sum_equiv (Equiv.subRight (1 : ZMod p)) (fun v => (quadraticChar (ZMod p) (v - 1) : ℚ))
        (fun w => (quadraticChar (ZMod p) w : ℚ)) (fun _ => rfl)]
    exact hsum0
  let M : Matrix (Fin p) (Fin p) ℚ := (sunMatrix p).map (Int.castRingHom ℚ)
  let v : Fin p → ℚ := fun j => (quadraticChar (ZMod p) (j.val : ZMod p) : ℚ)
  have hMv : M.mulVec v = 0 := by
    ext i
    simp only [M, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom, sunMatrix, Matrix.of_apply, Pi.zero_apply, v]
    have hfz : ∑ j : Fin p, ((legendreSym p ((i.val : ℤ) ^ 2 + 3 * (i.val : ℤ) * (j.val : ℤ) + 3 * (j.val : ℤ) ^ 2) : ℤ) : ℚ) *
        (quadraticChar (ZMod p) (j.val : ZMod p) : ℚ) =
        ∑ y : ZMod p, (quadraticChar (ZMod p) ((i.val : ZMod p) ^ 2 + 3 * (i.val : ZMod p) * y + 3 * y ^ 2) : ℚ) *
        (quadraticChar (ZMod p) y : ℚ) := by
      refine Fintype.sum_equiv (ZMod.finEquiv p).toEquiv _ _ fun j => ?_
      have hj : ((ZMod.finEquiv p).toEquiv j : ZMod p) = (j.val : ZMod p) := by
        cases p with
        | zero => exact absurd rfl hp.ne_zero
        | succ m => exact (ZMod.natCast_zmod_val ((ZMod.finEquiv (m + 1)) j)).symm
      rw [hj]; change (quadraticChar (ZMod p) (((i.val : ℤ) ^ 2 + 3 * i.val * j.val + 3 * j.val ^ 2 : ℤ) : ZMod p) : ℚ) * _ = _
      push_cast; rfl
    rw [hfz]; set x : ZMod p := (i.val : ZMod p)
    by_cases hx : x = 0
    · rw [hx, ← mul_zero (quadraticChar (ZMod p) 3 : ℚ), ← hsum0, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [show (0 : ZMod p) ^ 2 + 3 * 0 * y + 3 * y ^ 2 = 3 * y ^ 2 by ring, map_mul]
      by_cases hy : y = 0
      · subst hy; simp
      · rw [map_pow, quadraticChar_sq_one hy, mul_one]
    · rw [← Fintype.sum_equiv (Equiv.mulLeft₀ x hx) _ _ (fun _ => rfl), ← mul_zero (quadraticChar (ZMod p) x : ℚ), ← hchar, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [Equiv.mulLeft₀_apply]
      rw [show x ^ 2 + 3 * x * (x * t) + 3 * (x * t) ^ 2 = x ^ 2 * (1 + 3 * t + 3 * t ^ 2) by ring,
        map_mul, map_pow, quadraticChar_sq_one hx, one_mul, map_mul]
      push_cast; ring
  have hdet0 : M.det = 0 := by
    by_contra hne
    have h1 := congrFun (congrArg M⁻¹.mulVec hMv) ⟨1, by omega⟩
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hne), Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    simp [v] at h1
  have hmap : ((sunMatrix p).det : ℚ) = M.det := by simpa [M] using RingHom.map_det (Int.castRingHom ℚ) (sunMatrix p)
  exact_mod_cast hmap.trans hdet0

end OMA.P_oeis_a228095

theorem OMA.solution : type_of% @OMA.S_oeis_a228095.main := OMA.P_oeis_a228095.prove_a228095
