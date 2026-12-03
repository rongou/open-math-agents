import OMAStatements.S_oeis_a193237
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

namespace OMA.P_oeis_a193237

open OMA.S_oeis_a193237 PowerSeries

private lemma coeff_pow_prime_zero {p : ℕ} [Fact p.Prime] (f : PowerSeries (ZMod p)) (n : ℕ)
    (hnd : ¬ p ∣ n) : coeff n (f ^ p) = 0 := by
  have hp : p.Prime := Fact.out
  have h : f ^ p = expand p hp.ne_zero (f.map (frobenius (ZMod p) p)) := by
    simpa [PowerSeries.expand] using (MvPowerSeries.map_frobenius_expand (f := f) p hp.ne_zero).symm
  rw [h]; exact coeff_expand_of_not_dvd p hp.ne_zero _ hnd

private lemma coeff_mul_zero {p : ℕ} {g h : PowerSeries (ZMod p)} {r : ℕ}
    (hg : ∀ n, ¬ p ∣ n → coeff n g = 0) (hh : ∀ n, n % p = r → coeff n h = 0)
    (n : ℕ) (hn : n % p = r) : coeff n (g * h) = 0 := by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun q hq => ?_
  have := Finset.mem_antidiagonal.mp hq
  by_cases hd : p ∣ q.1
  · obtain ⟨t, ht⟩ := hd
    have hq2 : q.2 % p = r := by
      rw [show n = p * t + q.2 by omega, Nat.mul_add_mod] at hn; exact hn
    rw [hh q.2 hq2, mul_zero]
  · rw [hg q.1 hd, zero_mul]

private lemma eight_tri_add_one (k : ℕ) : 8 * (k * (k + 1) / 2) + 1 = (2 * k + 1) ^ 2 := by
  have h2 : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
  nlinarith

theorem solution : type_of% @OMA.S_oeis_a193237.main := by
  intro A S _ hS hA3S n
  constructor
  · have : Fact (Nat.Prime 5) := ⟨by decide⟩
    let a5 : PowerSeries (ZMod 5) := map (Int.castRingHom (ZMod 5)) A
    let s5 : PowerSeries (ZMod 5) := map (Int.castRingHom (ZMod 5)) S
    have hs5 : ∀ m : ℕ, m % 5 ≠ 0 → m % 5 ≠ 1 → coeff m s5 = 0 := fun m hm0 hm1 => by
      rw [coeff_map, hS m, map_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      split_ifs with ht
      · have h8 := congrArg (· % 5) (eight_tri_add_one k)
        rw [ht, sq, Nat.mul_mod] at h8
        have h2k : (2 * k + 1) % 5 = 0 := by
          set r := (2 * k + 1) % 5
          have : r < 5 := Nat.mod_lt _ (by decide)
          interval_cases r <;> omega
        rw [map_mul, map_natCast, ← ZMod.natCast_mod, h2k, Nat.cast_zero, zero_mul]
      · exact map_zero _
    have hcube : ∀ m : ℕ, m % 5 = 4 → coeff m (s5 ^ 3) = 0 := fun m hm4 => by
      rw [show s5 ^ 3 = s5 * (s5 * s5) by ring, coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      have := Finset.mem_antidiagonal.mp hp
      by_cases h1 : p.1 % 5 = 0 ∨ p.1 % 5 = 1
      · rw [coeff_mul, Finset.sum_eq_zero fun q hq => by
          have := Finset.mem_antidiagonal.mp hq
          by_cases h2 : q.1 % 5 = 0 ∨ q.1 % 5 = 1
          · rw [hs5 q.2 (by omega) (by omega), mul_zero]
          · rw [hs5 q.1 (by omega) (by omega), zero_mul], mul_zero]
      · rw [hs5 p.1 (by omega) (by omega), zero_mul]
    have ha5 : a5 = (a5 ^ 2) ^ 5 * s5 ^ 3 := by
      have h1 : a5 ^ 3 * s5 = 1 := by rw [← map_pow, ← map_mul, hA3S, map_one]
      calc a5 = a5 * (a5 ^ 3 * s5) ^ 3 := by rw [h1, one_pow, mul_one]
        _ = (a5 ^ 2) ^ 5 * s5 ^ 3 := by ring
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp ?_
    change coeff (5 * n + 4) a5 = 0
    rw [ha5]
    exact coeff_mul_zero (coeff_pow_prime_zero (a5 ^ 2)) hcube (5 * n + 4) (by omega)
  · have : Fact (Nat.Prime 7) := ⟨by decide⟩
    let a7 : PowerSeries (ZMod 7) := map (Int.castRingHom (ZMod 7)) A
    let s7 : PowerSeries (ZMod 7) := map (Int.castRingHom (ZMod 7)) S
    have hs7 : ∀ m : ℕ, m % 7 ≠ 0 → m % 7 ≠ 1 → m % 7 ≠ 3 → coeff m s7 = 0 := fun m hm0 hm1 hm3 => by
      rw [coeff_map, hS m, map_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      split_ifs with ht
      · have h8 := congrArg (· % 7) (eight_tri_add_one k)
        rw [ht, sq, Nat.mul_mod] at h8
        have h2k : (2 * k + 1) % 7 = 0 := by
          set r := (2 * k + 1) % 7
          have : r < 7 := Nat.mod_lt _ (by decide)
          interval_cases r <;> omega
        rw [map_mul, map_natCast, ← ZMod.natCast_mod, h2k, Nat.cast_zero, zero_mul]
      · exact map_zero _
    have hsq : ∀ m : ℕ, m % 7 = 5 → coeff m (s7 ^ 2) = 0 := fun m hm5 => by
      rw [sq, coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      have := Finset.mem_antidiagonal.mp hp
      by_cases h1 : p.1 % 7 = 0 ∨ p.1 % 7 = 1 ∨ p.1 % 7 = 3
      · rw [hs7 p.2 (by omega) (by omega) (by omega), mul_zero]
      · rw [hs7 p.1 (by omega) (by omega) (by omega), zero_mul]
    have ha7 : a7 = a7 ^ 7 * s7 ^ 2 := by
      have h1 : a7 ^ 3 * s7 = 1 := by rw [← map_pow, ← map_mul, hA3S, map_one]
      calc a7 = a7 * (a7 ^ 3 * s7) ^ 2 := by rw [h1, one_pow, mul_one]
        _ = a7 ^ 7 * s7 ^ 2 := by ring
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp ?_
    change coeff (7 * n + 5) a7 = 0
    rw [ha7]
    exact coeff_mul_zero (coeff_pow_prime_zero a7) hsq (7 * n + 5) (by omega)

end OMA.P_oeis_a193237

theorem OMA.solution : type_of% @OMA.S_oeis_a193237.main := OMA.P_oeis_a193237.solution
