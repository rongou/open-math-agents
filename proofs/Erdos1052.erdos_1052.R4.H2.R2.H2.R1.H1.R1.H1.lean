import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R1_H1_R1
import Mathlib.NumberTheory.Multiplicity

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R1_H1_R1.H1 := by
  intro q e
  split_ifs with h
  · obtain ⟨hq, he⟩ := h
    simp only [Nat.factorization_def _ Nat.prime_three]
    have hsum : 3 ∣ q + 1 := by omega
    have hq' : ¬ 3 ∣ q := by omega
    simpa only [one_pow, Nat.add_comm 1] using
      (padicValNat.pow_add_pow (by decide : Odd 3) hsum hq' he)
  · apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    apply h
    have hz : (1 : ZMod 3) + (q : ZMod 3) ^ e = 0 := by
      exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).2 hd
    have hres : (q : ZMod 3) = ((q % 3 : ℕ) : ZMod 3) := by simp
    have hlt := Nat.mod_lt q (by decide : 0 < 3)
    interval_cases hr : q % 3
    · rw [hres] at hz
      cases e <;> norm_num at hz <;> exact False.elim ((by decide : (2 : ZMod 3) ≠ 0) hz)
    · rw [hres] at hz
      norm_num at hz <;> exact False.elim ((by decide : (2 : ZMod 3) ≠ 0) hz)
    · refine ⟨rfl, ?_⟩
      by_contra hn
      obtain ⟨k, hk⟩ := (Nat.not_odd_iff_even.mp hn)
      rw [hres, hk, ← two_mul, pow_mul] at hz
      have hs : ((2 : ℕ) : ZMod 3) ^ 2 = 1 := by decide
      rw [hs, one_pow] at hz
      norm_num at hz <;> exact False.elim ((by decide : (2 : ZMod 3) ≠ 0) hz)
