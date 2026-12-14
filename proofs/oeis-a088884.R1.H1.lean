import OMAReductions.R_oeis_a088884_R1
import Mathlib

-- Step oeis-a088884.R1.H1: hypothesis H1 of reduction oeis-a088884.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_oeis_a088884


theorem OMA.solution : OMA.R_oeis_a088884_R1.H1 := by
  intro p hp hq hne
  rcases hp.eq_two_or_odd with rfl | ho
  · change Nat.Prime 20 at hq
    exact absurd hq (by decide)
  have hn : ¬ 3 ∣ p := fun h =>
    hne ((Nat.dvd_prime_two_le hp (by decide : 2 ≤ 3)).mp h).symm
  have hr := Nat.ofDigits_modEq' 10 1 3 (by decide) (Nat.digits 10 p).reverse
  rw [Nat.ofDigits_one, List.sum_reverse] at hr
  have ht := (show Nat.ModEq 3 10 1 by decide).pow (Nat.digits 10 p).length
  have hc : Nat.ModEq 3 (OMA.S_oeis_a088884.concatRev p) (p + p) := by
    simpa only [OMA.S_oeis_a088884.concatRev, one_pow, mul_one] using
      ((Nat.ModEq.refl p).mul ht).add (hr.trans (Nat.modEq_three_digits_sum p).symm)
  have hl : 1 ≤ (Nat.digits 10 p).length :=
    List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hp.ne_zero)
  have hb : 20 ≤ OMA.S_oeis_a088884.concatRev p := by
    unfold OMA.S_oeis_a088884.concatRev
    exact le_trans (Nat.mul_le_mul hp.two_le
      (show 10 ≤ 10 ^ (Nat.digits 10 p).length by
        simpa using Nat.pow_le_pow_right (by decide : 0 < 10) hl)) (Nat.le_add_right _ _)
  have hnq : ¬ 3 ∣ OMA.S_oeis_a088884.concatRev p - 2 := by
    intro h
    have := (Nat.dvd_prime_two_le hq (by decide : 2 ≤ 3)).mp h
    omega
  unfold Nat.ModEq at hc
  have hm : p % 3 = 2 := by
    rw [Nat.add_mod] at hc
    have hh : (OMA.S_oeis_a088884.concatRev p - 2) % 3 ≠ 0 :=
      fun h => hnq (Nat.dvd_of_mod_eq_zero h)
    by_contra h
    have hu : p % 3 = 1 := by omega
    rw [hu] at hc
    omega
  have he : p % 6 % 3 = 2 := by rw [Nat.mod_mod_of_dvd p (by decide : 3 ∣ 6), hm]
  have hf : p % 6 % 2 = 1 := by rw [Nat.mod_mod_of_dvd p (by decide : 2 ∣ 6), ho]
  generalize hx : p % 6 = x at he hf ⊢
  have hx' : x < 6 := hx ▸ Nat.mod_lt p (by decide : 0 < 6)
  interval_cases x <;> simp_all
