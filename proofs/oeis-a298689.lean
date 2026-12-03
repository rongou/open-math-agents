import OMAStatements.S_oeis_a298689
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace OMA.P_oeis_a298689

open OMA.S_oeis_a298689 PowerSeries

private lemma choose_sq_even (n : ℕ) (hn : 2 ≤ n) : 2 ∣ Nat.choose (n ^ 2) n := by
  have h1 : Nat.choose (n ^ 2) n = n * Nat.choose (n ^ 2 - 1) (n - 1) := by
    have h := Nat.add_one_mul_choose_eq (n ^ 2 - 1) (n - 1)
    have hsq : 1 ≤ n ^ 2 := by nlinarith
    rw [Nat.sub_add_cancel hsq, Nat.sub_add_cancel (by omega)] at h
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < n) (by linarith [show n ^ 2 = n * n by ring])
  rw [h1]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · exact dvd_mul_of_dvd_left ⟨m, rfl⟩ _
  · have h2 : Nat.choose ((2 * m + 1) ^ 2 - 1) (2 * m) =
        (2 * m + 2) * Nat.choose ((2 * m + 1) ^ 2 - 2) (2 * m - 1) := by
      have h := Nat.add_one_mul_choose_eq ((2 * m + 1) ^ 2 - 2) (2 * m - 1)
      have hsq : 2 ≤ (2 * m + 1) ^ 2 := by nlinarith
      rw [show (2 * m + 1) ^ 2 - 2 + 1 = (2 * m + 1) ^ 2 - 1 by omega,
        show 2 * m - 1 + 1 = 2 * m by omega] at h
      have hfac : (2 * m + 1) ^ 2 - 1 = (2 * m) * (2 * m + 2) := by
        zify [show 1 ≤ (2 * m + 1) ^ 2 by omega]; ring
      exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2 * m) (by
        have h' : (2 * m * (2 * m + 2)) * Nat.choose ((2 * m + 1) ^ 2 - 2) (2 * m - 1) =
            Nat.choose ((2 * m + 1) ^ 2 - 1) (2 * m) * (2 * m) := by rwa [← hfac]
        linarith)
    rw [show 2 * m + 1 - 1 = 2 * m by omega, h2]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left ⟨m + 1, by ring⟩ _) _

open Classical in
theorem main_proof :
    ∀ A R : PowerSeries ℤ, SatisfiesA298689 A R →
      ∀ m : ℕ, 1 ≤ m → (Odd (coeff m A) ↔ ∃ k : ℕ, m = 2 ^ k) := by
  intro A R ⟨hAR, hcoeff⟩ m hm
  set Am : PowerSeries (ZMod 2) := map (Int.castRingHom (ZMod 2)) A
  set Rm : PowerSeries (ZMod 2) := map (Int.castRingHom (ZMod 2)) R
  have hARm : Am * Rm = 1 := by rw [← map_mul, hAR, map_one]
  have hAm_eq : Am = 1 + X * Rm := by
    ext n
    rw [coeff_map, hcoeff n, map_sum, map_add, coeff_one]
    cases n with
    | zero => simp
    | succ r =>
      have hsplit : ∑ k ∈ Finset.range (r + 2),
          (Int.castRingHom (ZMod 2)) ((Nat.choose (k ^ 2) k : ℤ) * coeff (r + 1 - k) (R ^ (k ^ 2))) =
          ∑ k ∈ Finset.range 2,
          (Int.castRingHom (ZMod 2)) ((Nat.choose (k ^ 2) k : ℤ) * coeff (r + 1 - k) (R ^ (k ^ 2))) := by
        symm
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hnot => ?_
        rw [Finset.mem_range] at hk hnot
        rw [map_mul, map_natCast, (ZMod.natCast_eq_zero_iff _ 2).mpr (choose_sq_even k (by omega)), zero_mul]
      rw [hsplit, Finset.sum_range_succ, Finset.sum_range_one, coeff_succ_X_mul]
      simp [Rm, coeff_map]
  have hAm_sq : Am ^ 2 = Am + X := by
    have := congrArg (Am * ·) hAm_eq
    rw [mul_add, mul_one, ← mul_assoc, mul_comm Am X, mul_assoc, hARm, mul_one, ← sq] at this
    exact this
  let B : PowerSeries (ZMod 2) := mk fun n => if n = 0 ∨ ∃ k : ℕ, n = 2 ^ k then 1 else 0
  have hB_sq : B ^ 2 = B + X := by
    have hsq : B ^ 2 = expand 2 (by decide) B := by
      simpa [PowerSeries.expand] using (MvPowerSeries.map_frobenius_expand (f := B) 2 (by decide)).symm
    ext n
    rw [hsq, map_add, coeff_X]
    rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
    · rw [coeff_expand_mul, if_neg (by omega), add_zero]
      have h : (2 * j = 0 ∨ ∃ k : ℕ, 2 * j = 2 ^ k) ↔ (j = 0 ∨ ∃ k : ℕ, j = 2 ^ k) :=
        ⟨fun h => h.elim (fun hz => Or.inl (by omega)) fun ⟨k, hk⟩ => by
          cases k with | zero => simp at hk | succ k => rw [pow_succ] at hk; exact Or.inr ⟨k, by omega⟩,
         fun h => h.elim (fun hz => Or.inl (by omega)) fun ⟨k, hk⟩ => Or.inr ⟨k + 1, by rw [pow_succ]; omega⟩⟩
      simp only [B, coeff_mk, h]
    · rw [coeff_expand_of_not_dvd 2 (by decide) B (by omega)]
      have h : (2 * j + 1 = 0 ∨ ∃ k : ℕ, 2 * j + 1 = 2 ^ k) ↔ j = 0 :=
        ⟨fun h => h.elim (fun hz => by omega) fun ⟨k, hk⟩ => by
          cases k with | zero => simp at hk; omega | succ k => rw [pow_succ] at hk; omega,
         fun hj => Or.inr ⟨0, by omega⟩⟩
      simp only [B, coeff_mk, h, show (2 * j + 1 = 1) ↔ j = 0 by omega]
      split_ifs <;> decide
  have h2 : (2 : PowerSeries (ZMod 2)) = 0 := by
    ext k; rw [show (2 : PowerSeries (ZMod 2)) = C (2 : ZMod 2) from rfl, coeff_C, map_zero]
    split_ifs <;> decide
  have hfac : (Am - B) * (Am - B - 1) = 0 := by
    have hdiff : (Am - B) ^ 2 = Am - B := by
      calc (Am - B) ^ 2 = Am ^ 2 - 2 * Am * B + B ^ 2 := by ring
        _ = (Am + X) + (B + X) := by rw [h2, zero_mul, zero_mul, sub_zero, hAm_sq, hB_sq]
        _ = (Am - B) + 2 * (B + X) := by ring
        _ = Am - B := by rw [h2, zero_mul, add_zero]
    calc (Am - B) * (Am - B - 1) = (Am - B) ^ 2 - (Am - B) := by ring
      _ = 0 := by rw [hdiff, sub_self]
  have hu : IsUnit (Am - B - 1) := by
    rw [isUnit_iff_constantCoeff]
    have hA0 : constantCoeff Am = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply, hAm_eq]; simp
    have hB0 : constantCoeff B = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply]; simp [B]
    simp [hA0, hB0]
  have hEq : Am = B := sub_eq_zero.mp (hu.mul_left_eq_zero.mp hfac)
  have hc := congrArg (coeff m) hEq
  rw [coeff_map] at hc
  simp only [B, coeff_mk, show m ≠ 0 by omega, false_or] at hc
  rw [ZMod.intCast_eq_one_iff_odd.symm]
  change (Int.castRingHom (ZMod 2)) (coeff m A) = 1 ↔ _
  rw [hc]; split_ifs <;> simp_all

end OMA.P_oeis_a298689

theorem OMA.solution : type_of% @OMA.S_oeis_a298689.main := OMA.P_oeis_a298689.main_proof
