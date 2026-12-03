import OMAStatements.S_oeis_a111984
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

open PowerSeries

namespace OMA.P_oeis_a111984

theorem solution : type_of% @OMA.S_oeis_a111984.main := by
  intro A S hA0 hS hA3
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let φ : PowerSeries ℤ →+* PowerSeries (ZMod 5) := map (Int.castRingHom (ZMod 5))
  let a5 := φ A; let s5 := φ S
  have ha5_0 : constantCoeff a5 = 1 := by
    dsimp only [a5, φ]; rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff, hA0, map_one]
  have hs5 : ∀ m : ℕ, m % 5 ≠ 0 → m % 5 ≠ 1 → coeff m s5 = 0 := fun m hm0 hm1 => by
    change (Int.castRingHom (ZMod 5)) (coeff m S) = 0
    rw [hS m, map_sum]
    refine Finset.sum_eq_zero fun n _ => ?_
    split_ifs with ht
    · have h2 : (2 * m) % 5 = (n % 5 * (n % 5 + 1)) % 5 := by
        rw [← ht, Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd]
        exact (Nat.ModEq.mul (Nat.mod_modEq n 5).symm ((Nat.mod_modEq n 5).symm.add_right 1))
      have h2n : (2 * n + 1) % 5 = 0 := by
        have := Nat.mod_lt n (by decide : 0 < 5)
        interval_cases h : n % 5 <;> omega
      rw [map_mul, map_natCast, ← ZMod.natCast_mod, h2n, Nat.cast_zero, zero_mul]
    · exact map_zero _
  let H := (Ring.inverse a5).expand 5 (by decide)
  have hHa : H * a5 ^ 5 = 1 := by
    have hp5 : a5 ^ 5 = a5.expand 5 (by decide) := by
      simpa [PowerSeries.expand] using (MvPowerSeries.map_frobenius_expand (f := a5) 5 (by decide)).symm
    rw [hp5, ← map_mul, Ring.inverse_mul_cancel a5 (isUnit_iff_constantCoeff.mpr (by rw [ha5_0]; exact isUnit_one)), map_one]
  have ha5_eq : a5 = H * s5 ^ 2 := by
    have hcube : a5 ^ 3 = s5 := by dsimp [a5, s5]; rw [← map_pow, hA3]
    calc a5 = 1 * a5 := (one_mul _).symm
      _ = H * a5 ^ 5 * a5 := by rw [hHa]
      _ = H * (a5 ^ 3) ^ 2 := by ring
      _ = H * s5 ^ 2 := by rw [hcube]
  intro n
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp ?_
  change coeff (5 * n + 4) a5 = 0
  rw [ha5_eq, coeff_mul]
  refine Finset.sum_eq_zero fun q hq => ?_
  rw [Finset.mem_antidiagonal] at hq
  by_cases hd : 5 ∣ q.1
  · rw [sq, coeff_mul, Finset.sum_eq_zero fun p hp => ?_, mul_zero]
    rw [Finset.mem_antidiagonal] at hp
    by_cases h1 : p.1 % 5 = 0 ∨ p.1 % 5 = 1
    · rw [hs5 p.2 (by omega) (by omega), mul_zero]
    · rw [hs5 p.1 (by omega) (by omega), zero_mul]
  · rw [coeff_expand_of_not_dvd (h := hd), zero_mul]

end OMA.P_oeis_a111984

theorem OMA.solution : type_of% @OMA.S_oeis_a111984.main := OMA.P_oeis_a111984.solution
