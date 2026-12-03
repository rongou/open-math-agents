import OMAStatements.S_oeis_a292782
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace OMA.P_oeis_a292782

open OMA.S_oeis_a292782

private def total (R : Type*) [CommRing R] (l e : ℕ) : R :=
  ∑ k ∈ Finset.range l, (-1 : R) ^ k * (k : R) ^ e

private lemma dvd_total_iff (m l e : ℕ) : (m : ℤ) ∣ total ℤ l e ↔ total (ZMod m) l e = 0 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [total]

private lemma half_block (m e : ℕ) (hm : 0 < m) : (m : ℤ) ∣ total ℤ (2 * m) e := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rw [dvd_total_iff]
    have htr : total (ZMod m) (2 * m) e = (1 + (-1 : ZMod m) ^ m) * total (ZMod m) m e := by
      unfold total
      rw [two_mul, Finset.sum_range_add, add_mul, one_mul, Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun k _ => by
        simp only [pow_add, Nat.cast_add, ZMod.natCast_self, zero_add]; ring)
    rw [htr]
    rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
    · obtain ⟨c, hc⟩ := ih j (by omega) (by omega)
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 * j)).mpr
        (⟨c, by rw [hc]; push_cast; ring⟩ : ((2 * j : ℕ) : ℤ) ∣ 2 * total ℤ (2 * j) e)
      rw [Int.cast_mul, Int.cast_ofNat, (by simp [total] : ((total ℤ (2 * j) e : ℤ) : ZMod (2 * j)) = total (ZMod (2 * j)) (2 * j) e)] at hz
      rwa [Even.neg_one_pow ⟨j, by omega⟩, one_add_one_eq_two]
    · rw [Odd.neg_one_pow ⟨j, rfl⟩, add_neg_cancel, zero_mul]

private lemma reflection {R : Type*} [CommRing R] (q e : ℕ) (hq : Odd q)
    (hp : ∀ k ≤ q, ((q - k : ℕ) : R) ^ e = (k : R) ^ e) : total R (q + 1) e = 0 := by
  obtain ⟨u, rfl⟩ := hq
  refine Finset.sum_involution (fun k _ => 2 * u + 1 - k) (fun k hk => ?_)
    (fun k hk _ => by have := Finset.mem_range.mp hk; omega)
    (fun k _ => Finset.mem_range.mpr (by omega))
    (fun k hk => by have := Finset.mem_range.mp hk; omega)
  have hle : k ≤ 2 * u + 1 := by have := Finset.mem_range.mp hk; omega
  have hs : (-1 : R) ^ (2 * u + 1 - k) = -((-1 : R) ^ k) := by
    rcases Nat.even_or_odd' k with ⟨t, rfl | rfl⟩
    · rw [Odd.neg_one_pow ⟨u - t, by omega⟩, Even.neg_one_pow ⟨t, by omega⟩]
    · rw [Even.neg_one_pow ⟨u - t, by omega⟩, Odd.neg_one_pow ⟨t, rfl⟩, neg_neg]
  rw [hs, hp k hle]; ring

theorem main_proof (n : ℕ) (hn : 2 ≤ n) :
    (((n * (n - 1) / 2 : ℕ) : ℤ) ∣ a n) ∧ (Odd n → ((n ^ 2 * (n - 1) / 2 : ℕ) : ℤ) ∣ a n) := by
  rcases Nat.even_or_odd' n with ⟨t, rfl | rfl⟩
  · have hpart := half_block t (2 * (2 * t)) (by omega)
    have hother : ((2 * t - 1 : ℕ) : ℤ) ∣ total ℤ (2 * t) (2 * (2 * t)) := by
      rw [show 2 * t = (2 * t - 1) + 1 by omega, dvd_total_iff]
      refine reflection (2 * t - 1) _ ⟨t - 1, by omega⟩ fun k hk => ?_
      rw [Nat.cast_sub hk, ZMod.natCast_self, zero_sub, pow_mul, neg_sq, ← pow_mul]
    have hbez : IsCoprime (t : ℤ) ((2 * t - 1 : ℕ) : ℤ) :=
      ⟨2, -1, by rw [Nat.cast_sub (by omega : 1 ≤ 2 * t)]; push_cast; ring⟩
    have hfac : 2 * t * (2 * t - 1) / 2 = t * (2 * t - 1) := by
      rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
    exact ⟨by rw [hfac, Nat.cast_mul]; exact dvd_mul_of_dvd_right (hbez.mul_dvd hpart hother) _,
      fun ⟨j, hj⟩ => by omega⟩
  · set m := 2 * t + 1
    have hfull : (t : ℤ) ∣ total ℤ m (2 * m) := by
      rw [dvd_total_iff]
      simpa only [m, total, Finset.sum_range_succ, Nat.cast_mul, ZMod.natCast_self,
        mul_zero, zero_pow (by omega : 2 * (2 * t + 1) ≠ 0), add_zero] using
        (dvd_total_iff t (2 * t) (2 * m)).mp (half_block t (2 * m) (by omega))
    have hsq : ((m ^ 2 : ℕ) : ℤ) ∣ total ℤ m (2 * m) := by
      let R := ZMod (m ^ 2)
      have hz : (m : R) ^ 2 = 0 := by change (m : ZMod (m ^ 2)) ^ 2 = 0; rw [← Nat.cast_pow, ZMod.natCast_self]
      have hnil : ∀ (x : R) (k : ℕ), (x + m) ^ (k + 1) = x ^ (k + 1) + (k + 1 : R) * x ^ k * m := fun x k => by
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ _ (k + 1), ih, pow_succ x (k + 1), pow_succ x k]; push_cast; linear_combination ((k : R) + 1) * x ^ k * hz
      have hfull' : total R (m + 1) (2 * m) = 0 := reflection m _ ⟨t, rfl⟩ fun k hk => by
        have hs : ((m - k : ℕ) : R) ^ m = (-(k : R)) ^ m := by
          have h := hnil (-(k : R)) (2 * t)
          have hm : ((2 * t : ℕ) : R) + 1 = (m : R) := by simp [m]
          rw [show 2 * t + 1 = m from rfl, hm] at h
          rw [Nat.cast_sub hk, show (m : R) - k = -(k : R) + m by ring, h]
          linear_combination (-(k : R)) ^ (2 * t) * hz
        rw [Nat.mul_comm 2 m, pow_mul, hs, ← pow_mul, Nat.mul_comm m 2, pow_mul, neg_sq, ← pow_mul]
      rw [dvd_total_iff]
      simpa only [total, Finset.sum_range_succ, show (m : R) ^ (2 * m) = 0 by rw [pow_mul, hz, zero_pow (by omega)],
        mul_zero, add_zero] using hfull'
    rw [Nat.cast_pow] at hsq
    have hbez : IsCoprime (t : ℤ) ((m : ℤ) ^ 2) := ⟨-4 * t - 4, 1, by simp only [m]; push_cast; ring⟩
    have hf : ∀ x : ℕ, x * (m - 1) / 2 = t * x := fun x => by
      rw [show m - 1 = 2 * t by omega, show x * (2 * t) = 2 * (t * x) by ring, Nat.mul_div_cancel_left _ (by decide)]
    rw [hf, hf, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
    exact ⟨(show (t : ℤ) * m ∣ t * (m : ℤ) ^ 2 from ⟨m, by ring⟩).trans (dvd_mul_of_dvd_right (hbez.mul_dvd hfull hsq) _),
      fun _ => dvd_mul_of_dvd_right (hbez.mul_dvd hfull hsq) _⟩

end OMA.P_oeis_a292782

theorem OMA.solution : type_of% @OMA.S_oeis_a292782.main := OMA.P_oeis_a292782.main_proof
