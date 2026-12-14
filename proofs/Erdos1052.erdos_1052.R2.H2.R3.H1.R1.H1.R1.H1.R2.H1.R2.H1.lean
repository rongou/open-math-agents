import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R3.H2.R2.H2.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R3.H2.R2.H2.R2
-- Credit: @muhuuh
-- Take the 2-adic valuation of the balance. Both factors on the left are nonzero, so their valuations add.
-- The right side is 2^(a+1) · (c · ∏ p) with c · ∏ p odd (every p ∈ S is an odd prime), so it is a + 1.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R2.H1 := by
  intro c a S hc ha hS hbal
  have hodd : ∀ s ∈ S, Odd s := by
    intro s hs
    refine (hS s hs).1.odd_of_ne_two ?_
    rintro rfl
    exact (hS 2 hs).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c)
  have hPodd : Odd (∏ s ∈ S, s) :=
    Finset.prod_induction _ Odd (fun _ _ hx hy => hx.mul hy) odd_one hodd
  have hm : Odd (c * ∏ s ∈ S, s) := hc.mul hPodd
  have hU : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) ≠ 0 :=
    (Finset.prod_pos (fun _ _ => by positivity)).ne'
  have hP : (∏ p ∈ S, (1 + p)) ≠ 0 := (Finset.prod_pos (fun _ _ => by positivity)).ne'
  have h := congrArg (fun n : ℕ => n.factorization 2) hbal
  rw [Nat.factorization_mul hU hP, Finsupp.add_apply] at h
  rw [h]
  have e : 2 * (2 ^ a * c) * ∏ s ∈ S, s = 2 ^ (a + 1) * (c * ∏ s ∈ S, s) := by ring
  rw [e, Nat.factorization_mul (by positivity) hm.pos.ne', Finsupp.add_apply,
    Nat.factorization_pow, Finsupp.smul_apply, Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (Nat.two_dvd_ne_zero.mpr (Nat.odd_iff.mp hm))]
  simp
