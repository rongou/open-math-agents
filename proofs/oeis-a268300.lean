import OMAStatements.S_oeis_a268300
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

open PowerSeries

namespace OMA.P_oeis_a268300

theorem solution : type_of% @OMA.S_oeis_a268300.main := by
  intro B hB0 hEq
  have hBinv : B * Ring.inverse B = 1 :=
    Ring.mul_inverse_cancel B (isUnit_iff_constantCoeff.mpr (by rw [hB0]; exact isUnit_one))
  let φ4 : PowerSeries ℤ →+* PowerSeries (ZMod 4) := map (Int.castRingHom (ZMod 4))
  have hXφ4 : φ4 X = X := map_X _
  have h40 : (4 : PowerSeries (ZMod 4)) = 0 := by
    rw [← map_ofNat (C (R := ZMod 4)), show (4 : ZMod 4) = 0 by decide, map_zero]
  have hps4 : (2 : PowerSeries (ZMod 4)) * (1 - φ4 B - X * φ4 (Ring.inverse B)) = 0 := by
    ext r
    have h := congrArg (Int.castRingHom (ZMod 4)) (hEq r)
    rw [show Finset.Icc 1 (r + 1) = insert 1 (Finset.Icc 2 (r + 1)) by ext x; simp; omega,
      Finset.prod_insert (by simp), ← coeff_map, map_mul, map_prod] at h
    have htail : ∏ n ∈ Finset.Icc 2 (r + 1),
        φ4 ((1 - (4 : PowerSeries ℤ) ^ n * X ^ n) *
          (1 - (2 : PowerSeries ℤ) ^ (2 * n - 1) * X ^ n * Ring.inverse B) *
          (1 - (2 : PowerSeries ℤ) ^ (2 * n - 1) * X ^ (n - 1) * B)) = 1 :=
      Finset.prod_eq_one fun n hn => by
        have hn2 := (Finset.mem_Icc.mp hn).1
        have h2n : (2 : PowerSeries (ZMod 4)) ^ (2 * n - 1) = 0 := by
          rw [show 2 * n - 1 = 2 + (2 * n - 3) by omega, pow_add,
            show (2 : PowerSeries (ZMod 4)) ^ 2 = 4 by norm_num, h40, zero_mul]
        simp only [map_mul, map_sub, map_one, map_pow, map_ofNat, h40, zero_pow (by omega : n ≠ 0), h2n,
          zero_mul, sub_zero, mul_one]
    have hn1 : φ4 ((1 - (4 : PowerSeries ℤ) ^ 1 * X ^ 1) *
        (1 - (2 : PowerSeries ℤ) ^ (2 * 1 - 1) * X ^ 1 * Ring.inverse B) *
        (1 - (2 : PowerSeries ℤ) ^ (2 * 1 - 1) * X ^ (1 - 1) * B)) =
        1 - 2 * φ4 B - 2 * X * φ4 (Ring.inverse B) := by
      simp only [Nat.reduceSub, pow_one, pow_zero, mul_one,
        map_mul, map_sub, map_one, map_ofNat, hXφ4, h40, zero_mul, sub_zero, one_mul]
      linear_combination (X * φ4 (Ring.inverse B) * φ4 B) * h40
    rw [htail, mul_one, hn1] at h
    rw [show (2 : PowerSeries (ZMod 4)) * (1 - φ4 B - X * φ4 (Ring.inverse B)) =
      1 + (1 - 2 * φ4 B - 2 * X * φ4 (Ring.inverse B)) by ring, map_add, coeff_one, ← h, map_zero]
    split_ifs <;> decide
  have hmul4 : φ4 (2 * (B - B ^ 2 - X)) = 0 := by
    have h1 := congrArg (· * φ4 B) hps4
    have hinv4 : φ4 (Ring.inverse B) * φ4 B = 1 := by rw [← map_mul, mul_comm, hBinv, map_one]
    simp only [map_mul, map_sub, map_pow, map_ofNat, hXφ4]
    linear_combination h1 + 2 * X * hinv4
  let b : PowerSeries (ZMod 2) := map (Int.castRingHom (ZMod 2)) B
  have hsq : b ^ 2 = b.expand 2 (by decide) := by
    simpa [PowerSeries.expand] using (MvPowerSeries.map_frobenius_expand (f := b) 2 (by decide)).symm
  have hb_eq : ∀ r : ℕ, coeff r b + coeff r (b ^ 2) = if r = 1 then (1 : ZMod 2) else 0 := fun r => by
    have h4 := congrArg (coeff r) hmul4
    rw [coeff_map, map_zero] at h4
    have hdiv4 : (4 : ℤ) ∣ 2 * coeff r (B - B ^ 2 - X) := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp h4
      rwa [show (2 : PowerSeries ℤ) * (B - B ^ 2 - X) = C 2 * (B - B ^ 2 - X) by simp, coeff_C_mul] at this
    have h0 : (Int.castRingHom (ZMod 2)) (coeff r (B - B ^ 2 - X)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (by obtain ⟨q, hq⟩ := hdiv4; exact ⟨q, by omega⟩)
    simp only [← coeff_map, map_sub, map_pow, coeff_X] at h0
    have h2 : ∀ x y z : ZMod 2, x - y - z = 0 → x + y = z := by decide
    split_ifs at h0 ⊢ <;> [rw [map_one] at h0; rw [map_zero] at h0] <;> exact h2 _ _ _ h0
  have hb_char : ∀ n : ℕ, coeff n b = 1 ↔ n = 0 ∨ ∃ k : ℕ, n = 2 ^ k := fun n => by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _ | _ | m
      · have h0 : coeff 0 b = 1 := by
          change (Int.castRingHom (ZMod 2)) (coeff 0 B) = 1
          rw [coeff_zero_eq_constantCoeff, hB0, map_one]
        simp [h0]
      · have h := hb_eq 1
        rw [hsq, coeff_expand, if_neg (by decide), add_zero, if_pos rfl] at h
        exact ⟨fun _ => Or.inr ⟨0, rfl⟩, fun _ => h⟩
      · have h := hb_eq (m + 2)
        rw [if_neg (by omega : m + 2 ≠ 1), hsq, coeff_expand] at h
        have h2 : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
        rw [h2 _ _ h]
        by_cases hd : 2 ∣ m + 2
        · rw [if_pos hd, ih ((m + 2) / 2) (by omega)]
          refine ⟨fun h => h.elim (fun h0 => by omega) fun ⟨k, hk⟩ => Or.inr ⟨k + 1, by rw [pow_succ']; omega⟩,
            fun h => h.elim (fun h0 => by omega) fun ⟨k, hk⟩ => ?_⟩
          rcases k with _ | k'
          · simp at hk
          · exact Or.inr ⟨k', by rw [pow_succ'] at hk; omega⟩
        · rw [if_neg hd]
          refine ⟨fun h => absurd h (by decide), fun h => h.elim (fun h0 => by omega) fun ⟨k, hk⟩ => ?_⟩
          rcases k with _ | k'
          · simp at hk
          · rw [pow_succ'] at hk; omega
  intro n
  rw [← hb_char n, ← ZMod.intCast_eq_one_iff_odd]
  rfl

end OMA.P_oeis_a268300

theorem OMA.solution : type_of% @OMA.S_oeis_a268300.main := OMA.P_oeis_a268300.solution
