import OMAStatements.S_oeis_a396093
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

namespace OMA.P_oeis_a396093

open OMA.S_oeis_a396093 PowerSeries

private lemma B_op_spec (F : PowerSeries ℤ) (hF : constantCoeff F = 0) :
    (1 - F) ^ 2 * B_op F = F ∧ constantCoeff (B_op F) = 0 := by
  have hu : IsUnit ((1 - F) ^ 2) := isUnit_iff_constantCoeff.mpr (by simp [hF])
  exact ⟨by unfold B_op; rw [← mul_assoc, mul_comm _ F, mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one],
    by simp [B_op, hF]⟩

private lemma coeff_a_mod2 (m : ℕ) :
    (a m : ZMod 2) = if m % 10 = 1 ∨ m % 10 = 3 ∨ m % 10 = 7 ∨ m % 10 = 9 then 1 else 0 := by
  let φ := map (Int.castRingHom (ZMod 2))
  have h2 : (2 : PowerSeries (ZMod 2)) = 0 := by
    rw [← map_ofNat (C (R := ZMod 2)), show (2 : ZMod 2) = 0 by decide, map_zero]
  have h1 := B_op_spec X constantCoeff_X
  have h2' := B_op_spec (B_op X) h1.2
  have h3 := B_op_spec (B_op (B_op X)) h2'.2
  have hmap : ∀ {F G : PowerSeries ℤ}, (1 - F) ^ 2 * G = F → (1 + (φ F) ^ 2) * φ G = φ F :=
    fun {F G} h => by
    have hm := congrArg φ h
    simp only [map_mul, map_pow, map_sub, map_one] at hm
    linear_combination hm + (φ F * φ G) * h2
  have hb1 : (1 + (X : PowerSeries (ZMod 2)) ^ 2) * φ (B_op X) = X := by simpa [φ] using hmap h1.1
  have hb2 : (1 + (φ (B_op X)) ^ 2) * φ (B_op (B_op X)) = φ (B_op X) := hmap h2'.1
  have ha2 : (1 + (φ (B_op (B_op X))) ^ 2) * φ A = φ (B_op (B_op X)) := hmap h3.1
  set b1 := φ (B_op X); set b2 := φ (B_op (B_op X)); set a2 := φ A
  set x : PowerSeries (ZMod 2) := X
  have hs1 : (1 + x ^ 2 + x ^ 4) * b2 = x * (1 + x ^ 2) := by
    linear_combination (1 + x ^ 2) ^ 2 * hb2 - (b2 * ((1 + x ^ 2) * b1 + x) - (1 + x ^ 2)) * hb1 -
      (x ^ 2 * b2) * h2
  have hs2 : (1 + x ^ 2 + x ^ 4 + x ^ 6 + x ^ 8) * a2 = x * (1 + x ^ 6) := by
    linear_combination (1 + x ^ 2 + x ^ 4) ^ 2 * ha2 -
      (a2 * ((1 + x ^ 2 + x ^ 4) * b2 + x * (1 + x ^ 2)) - (1 + x ^ 2 + x ^ 4)) * hs1 -
      ((x ^ 2 + 2 * x ^ 4 + x ^ 6) * a2 - (x ^ 3 + x ^ 5)) * h2
  have hkey : (1 + x ^ 10) * a2 = x + x ^ 3 + x ^ 7 + x ^ 9 := by
    linear_combination (1 + x ^ 2) * hs2 - ((x ^ 2 + x ^ 4 + x ^ 6 + x ^ 8) * a2) * h2
  change coeff m a2 = _
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hc := congrArg (coeff m) hkey
    rw [add_mul, one_mul, map_add, coeff_X_pow_mul'] at hc
    simp only [x, map_add, coeff_X, coeff_X_pow] at hc
    by_cases hm : m < 10
    · rw [if_neg (by omega), add_zero] at hc; rw [hc]; interval_cases m <;> decide
    · rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega)] at hc
      have heq : coeff m a2 = coeff (m - 10) a2 := by
        have : ∀ u v : ZMod 2, u + v = 0 → u = v := by decide
        exact this _ _ (by simpa using hc)
      rw [heq, ih (m - 10) (by omega), show (m - 10) % 10 = m % 10 by omega]

theorem main_proof : type_of% @OMA.S_oeis_a396093.main := by
  have hev : ∀ z : ℤ, Even z ↔ (z : ZMod 2) = 0 := fun z => by
    rw [even_iff_two_dvd, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine ⟨fun n _ => by rw [hev, coeff_a_mod2, if_neg (by omega)], fun n hn => ?_⟩
  rw [hev, coeff_a_mod2]
  constructor
  · intro h
    have hnot : ¬ ((2 * n - 1) % 10 = 1 ∨ (2 * n - 1) % 10 = 3 ∨
        (2 * n - 1) % 10 = 7 ∨ (2 * n - 1) % 10 = 9) := fun hc => by rw [if_pos hc] at h; exact one_ne_zero h
    exact ⟨(n + 2) / 5, by omega, by omega⟩
  · rintro ⟨k, hk, rfl⟩; rw [if_neg (by omega)]

end OMA.P_oeis_a396093

theorem OMA.solution : type_of% @OMA.S_oeis_a396093.main := OMA.P_oeis_a396093.main_proof
