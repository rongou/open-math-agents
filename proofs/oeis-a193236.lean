import OMAStatements.S_oeis_a193236
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

open PowerSeries

namespace OMA.P_oeis_a193236

private lemma coeff_mul_of_pow {p : ℕ} [Fact p.Prime] {f h : PowerSeries (ZMod p)} {r : ℕ}
    (hh : ∀ n, n % p = r → coeff n h = 0) {n : ℕ} (hnr : n % p = r) :
    coeff n (f ^ p * h) = 0 := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hexp : f ^ p = f.expand p hp := by
    simpa [PowerSeries.expand] using (MvPowerSeries.map_frobenius_expand (f := f) p hp).symm
  rw [hexp, coeff_mul]
  refine Finset.sum_eq_zero fun q hq => ?_
  rw [Finset.mem_antidiagonal] at hq
  by_cases hd : p ∣ q.1
  · obtain ⟨t, ht⟩ := hd
    rw [hh q.2 (by rw [show n = p * t + q.2 by omega, Nat.mul_add_mod] at hnr; exact hnr), mul_zero]
  · rw [coeff_expand_of_not_dvd (h := hd), zero_mul]

theorem solution : type_of% @OMA.S_oeis_a193236.main := by
  intro A S _ hS hA3S n
  have h2t : ∀ k : ℕ, 2 * (k * (k + 1) / 2) = k * (k + 1) := fun k =>
    Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
  constructor
  · have : Fact (Nat.Prime 5) := ⟨by decide⟩
    let φ : PowerSeries ℤ →+* PowerSeries (ZMod 5) := map (Int.castRingHom (ZMod 5))
    let a5 := φ A; let s5 := φ S
    have ha5s5 : a5 ^ 3 * s5 = 1 := by dsimp [a5, s5]; rw [← map_pow, ← map_mul, hA3S, map_one]
    have hs5 : ∀ m, m % 5 ≠ 0 → m % 5 ≠ 1 → coeff m s5 = 0 := fun m hm0 hm1 => by
      change (Int.castRingHom (ZMod 5)) (coeff m S) = 0
      rw [hS m, map_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      split_ifs with ht
      · have h2 : (2 * m) % 5 = (k % 5 * (k % 5 + 1)) % 5 := by
          rw [← ht, h2t]; exact (Nat.ModEq.mul (Nat.mod_modEq k 5).symm ((Nat.mod_modEq k 5).symm.add_right 1))
        have h2k : (2 * k + 1) % 5 = 0 := by
          have := Nat.mod_lt k (by decide : 0 < 5); interval_cases h : k % 5 <;> omega
        rw [map_mul, map_natCast, ← ZMod.natCast_mod, h2k, Nat.cast_zero, zero_mul]
      · exact map_zero _
    have hs5_cube : ∀ m, m % 5 = 4 → coeff m (s5 ^ 3) = 0 := fun m hm4 => by
      rw [show s5 ^ 3 = s5 * (s5 * s5) by ring, coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.mem_antidiagonal] at hp
      by_cases h1 : p.1 % 5 = 0 ∨ p.1 % 5 = 1
      · rw [coeff_mul, Finset.sum_eq_zero fun q hq => ?_, mul_zero]
        rw [Finset.mem_antidiagonal] at hq
        by_cases hq1 : q.1 % 5 = 0 ∨ q.1 % 5 = 1
        · rw [hs5 q.2 (by omega) (by omega), mul_zero]
        · rw [hs5 q.1 (by omega) (by omega), zero_mul]
      · rw [hs5 p.1 (by omega) (by omega), zero_mul]
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp ?_
    change coeff (5 * n + 4) a5 = 0
    rw [show a5 = (a5 ^ 2) ^ 5 * s5 ^ 3 by grind]
    exact coeff_mul_of_pow hs5_cube (by omega)
  · have : Fact (Nat.Prime 7) := ⟨by decide⟩
    let φ : PowerSeries ℤ →+* PowerSeries (ZMod 7) := map (Int.castRingHom (ZMod 7))
    let a7 := φ A; let s7 := φ S
    have ha7s7 : a7 ^ 3 * s7 = 1 := by dsimp [a7, s7]; rw [← map_pow, ← map_mul, hA3S, map_one]
    have hs7 : ∀ m, m % 7 ≠ 0 → m % 7 ≠ 1 → m % 7 ≠ 3 → coeff m s7 = 0 := fun m hm0 hm1 hm3 => by
      change (Int.castRingHom (ZMod 7)) (coeff m S) = 0
      rw [hS m, map_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      split_ifs with ht
      · have h2 : (2 * m) % 7 = (k % 7 * (k % 7 + 1)) % 7 := by
          rw [← ht, h2t]; exact (Nat.ModEq.mul (Nat.mod_modEq k 7).symm ((Nat.mod_modEq k 7).symm.add_right 1))
        have h2k : (2 * k + 1) % 7 = 0 := by
          have := Nat.mod_lt k (by decide : 0 < 7); interval_cases h : k % 7 <;> omega
        rw [map_mul, map_natCast, ← ZMod.natCast_mod, h2k, Nat.cast_zero, zero_mul]
      · exact map_zero _
    have hs7_sq : ∀ m, m % 7 = 5 → coeff m (s7 ^ 2) = 0 := fun m hm5 => by
      rw [sq, coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.mem_antidiagonal] at hp
      by_cases h1 : p.1 % 7 = 0 ∨ p.1 % 7 = 1 ∨ p.1 % 7 = 3
      · rw [hs7 p.2 (by omega) (by omega) (by omega), mul_zero]
      · rw [hs7 p.1 (by omega) (by omega) (by omega), zero_mul]
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp ?_
    change coeff (7 * n + 5) a7 = 0
    rw [show a7 = a7 ^ 7 * s7 ^ 2 by grind]
    exact coeff_mul_of_pow hs7_sq (by omega)

end OMA.P_oeis_a193236

theorem OMA.solution : type_of% @OMA.S_oeis_a193236.main := OMA.P_oeis_a193236.solution
