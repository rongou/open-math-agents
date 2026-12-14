import OMAReductions.R_oeis_a242483_R2_H1_R1
import Mathlib

-- Step oeis-a242483.R2.H1.R1.H1: hypothesis H1 of reduction oeis-a242483.R2.H1.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_oeis_a242483


namespace OMA.AuxStep

theorem card_odd (m : ℕ) (hm : m ≠ 0) : Odd (Nat.divisors (m*m)).card := by
  have h := Nat.card_divisors (n := m*m) (by positivity)
  rw [h]
  apply Finset.prod_induction _ Odd (fun a b ha hb => ha.mul hb) odd_one
  intro p hp
  have : (m*m).factorization p = 2 * m.factorization p := by
    rw [Nat.factorization_mul hm hm]; simp; ring
  rw [this]
  exact ⟨m.factorization p, by ring⟩

theorem sigma_odd (m : ℕ) (hm : Odd m) : Odd (OMA.S_oeis_a242483.sigma (m*m)) := by
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  unfold OMA.S_oeis_a242483.sigma
  have hc := card_odd m hm0
  rw [Nat.odd_iff] at hc ⊢
  rw [Finset.sum_nat_mod]
  have : ∀ d ∈ Nat.divisors (m*m), d % 2 = 1 := by
    intro d hd
    have hdv : d ∣ m*m := Nat.dvd_of_mem_divisors hd
    exact Nat.odd_iff.mp (Odd.of_dvd_nat (hm.mul hm) hdv)
  rw [Finset.sum_congr rfl this]
  simpa using hc

end OMA.AuxStep

theorem OMA.solution : OMA.R_oeis_a242483_R2_H1_R1.H1 := by
  unfold OMA.R_oeis_a242483_R2_H1_R1.H1
  intro n hn hodd ⟨m, hm⟩ heq
  subst hm
  have hmo : Odd m := by
    rcases Nat.even_or_odd m with h | h
    · exact absurd (hodd) (by rw [Nat.not_odd_iff_even]; exact h.mul_right m)
    · exact h
  have := OMA.AuxStep.sigma_odd m hmo
  rw [heq] at this
  exact (Nat.not_odd_iff_even.mpr (even_two_mul _)) this
