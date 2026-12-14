import OMAReductions.R_oeis_a014197_R1_H1_R1_H2_R1
import Mathlib

open OMA.R_oeis_a014197_R1_H1_R1_H2_R1 in
theorem OMA.solution : OMA.R_oeis_a014197_R1_H1_R1_H2_R1.H2 := by
  intro x hx _ h8 hSquares h5 h11
  have h4 : 4 ∣ x := (by decide : 4 ∣ 8).trans h8
  have h25 : 25 ∣ x := hSquares 5 (by simp) h5
  have h100 : 100 ∣ x := (by decide : Nat.Coprime 4 25).mul_dvd_of_dvd_of_dvd h4 h25
  obtain ⟨k, hk⟩ := h100
  let m := 10 * k
  have hxm : x = 10 * m := hk.trans (Nat.mul_assoc 10 10 k)
  rw [hxm] at hx h11 ⊢
  have hm : m ≠ 0 := by
    intro hm0
    simp [hm0] at hx
  have h11m : ¬ 11 ∣ m := fun h => h11 (h.trans (dvd_mul_left m 10))
  refine ⟨11 * m, Nat.mul_pos (by decide) (Nat.pos_of_ne_zero hm), ?_, ?_⟩
  · intro heq
    exact h11 (heq ▸ dvd_mul_right 11 m)
  · rw [Nat.totient_mul_of_prime_of_not_dvd (by norm_num) h11m,
      tot_mul_sub 10 m (by decide) hm (Nat.primeFactors_mono (dvd_mul_right 10 k) hm)]
