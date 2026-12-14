import OMAStatements.S_mo_310919
import Mathlib

open ArithmeticFunction Finset

theorem OMA.solution : type_of% @OMA.S_mo_310919.main := by
  intro p k m hp hp4 hk4 hm hodd h
  rw [isMultiplicative_sigma.map_mul_of_coprime (hm.pow _ _), sigma_apply_prime_pow hp] at h
  simp only [mul_one] at h
  let s := ∑ i ∈ range (k + 1), p ^ i
  let z := sigma 1 (m ^ 2)
  change s * z = 2 * (p ^ k * m ^ 2) at h
  have hb (a : ZMod 8) (h2 : a ^ 2 = 1) (h4 : 2 + 2 * a = 4) (t : ℕ) :
      (∑ i ∈ range (4 * t + 2), a ^ i) = 4 * (t : ZMod 8) + a + 1 := by
    induction t with
    | zero => simp [sum_range_succ]; ring
    | succ t ih =>
      rw [show 4 * (t + 1) + 2 = (4 * t + 2) + 1 + 1 + 1 + 1 by omega]
      simp only [sum_range_succ, ih, Nat.cast_succ]
      have he : a ^ (4 * t + 2) = 1 := by rw [show 4 * t + 2 = 2 * (2 * t + 1) by omega, pow_mul, h2, one_pow]
      simp only [pow_succ _ (4 * t + 2), pow_succ _ ((4 * t + 2) + 1), pow_succ _ ((4 * t + 2) + 1 + 1),
        he, one_mul, sq a ▸ h2]
      linear_combination h4
  have hp8' : p % 8 = 1 ∨ p % 8 = 5 := by omega
  have hs8 : s % 8 = (4 * (k / 4) + p + 1) % 8 := by
    have hpk : (p : ZMod 8) = 1 ∨ (p : ZMod 8) = 5 :=
      hp8'.imp (ZMod.natCast_eq_natCast_iff' p _ 8).2 (ZMod.natCast_eq_natCast_iff' p _ 8).2
    refine (ZMod.natCast_eq_natCast_iff' _ _ 8).1 ?_
    dsimp [s]; push_cast; rw [show k + 1 = 4 * (k / 4) + 2 by omega]
    exact hb _ (by rcases hpk with h' | h' <;> rw [h'] <;> decide)
      (by rcases hpk with h' | h' <;> rw [h'] <;> decide) (k / 4)
  have hpk : p ^ k % 4 = 1 := by simp [Nat.pow_mod, hp4]
  have hm2 : m ^ 2 % 4 = 1 := by
    have : m % 2 = 1 := Nat.odd_iff.1 ((Nat.odd_pow_iff (by decide)).1 (Nat.odd_mul.1 hodd).2)
    rw [Nat.pow_mod]; rcases (show m % 4 = 1 ∨ m % 4 = 3 by omega) with hm4 | hm4 <;> rw [hm4]
  have he : ((s % 8) * (z % 8)) % 8 = 2 := by
    rw [← Nat.mul_mod, h, show 2 * (p ^ k * m ^ 2) % 8 = 2 * ((p ^ k * m ^ 2) % 4) by omega, Nat.mul_mod, hpk, hm2]
  change (z % 4 = 1 ↔ p % 8 = k % 8) ∧ (z % 4 = 3 ↔ p % 8 = (k + 4) % 8)
  rcases hp8' with hp8 | hp8 <;>
    rcases (show k % 8 = 1 ∨ k % 8 = 5 by omega) with hk8 | hk8 <;>
    all_goals (first | rw [show s % 8 = 2 by omega] at he | rw [show s % 8 = 6 by omega] at he) <;> omega

