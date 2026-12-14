import OMAReductions.R_oeis_a245322_R1
import Mathlib

-- Step oeis-a245322.R1.H1: hypothesis H1 of reduction oeis-a245322.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_oeis_a245322


namespace OMA.AuxStep
open OMA.S_oeis_a245322

lemma po1 (n : ℕ) : partOdd (n + 1) 1 = if Even n then 1 else 0 := by
  rw [partOdd]
  have h0 : ∀ k, partOdd k 0 = if k = 0 then 1 else 0 := by
    intro k; cases k <;> simp [partOdd]
  simp only [h0]
  by_cases he : Even n
  · obtain ⟨r, hr⟩ := he
    rw [Finset.sum_eq_single r]
    · have : n - 2 * r = 0 := by omega
      simp [this, ← two_mul, hr]
    · intro j hj hne
      have hj' := Finset.mem_range.mp hj
      have : n - 2 * j ≠ 0 := by omega
      simp [this]
    · intro h; simp at h; omega
  · rw [if_neg he]
    apply Finset.sum_eq_zero
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have : n - 2 * j ≠ 0 := by
      intro h; apply he; exact ⟨j, by omega⟩
    simp [this]

lemma amod (n : ℕ) (hn : 1 ≤ n) :
    ∃ k : ℤ, a n = (-1 : ℤ) ^ ((n - 1) / 2) * (partOdd n 1 : ℤ) + 2 * k := by
  unfold a
  have h1 : 1 ∈ Finset.range (n + 1) := by simp; omega
  rw [← Finset.add_sum_erase _ _ h1]
  have : (2 : ℤ) ∣ ∑ m ∈ (Finset.range (n + 1)).erase 1,
      (-1 : ℤ) ^ ((n - m) / 2) * ((m ^ n * m.factorial * partOdd n m : ℕ) : ℤ) := by
    apply Finset.dvd_sum
    intro m hm
    have hm1 : m ≠ 1 := (Finset.mem_erase.mp hm).1
    apply Dvd.dvd.mul_left
    have : (2 : ℕ) ∣ m ^ n * m.factorial * partOdd n m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · subst h
        have hn0 : n ≠ 0 := by omega
        simp [hn0]
      · apply Dvd.dvd.mul_right
        apply Dvd.dvd.mul_left
        exact Nat.dvd_factorial (by norm_num) (by omega)
    exact_mod_cast this
  obtain ⟨k, hk⟩ := this
  refine ⟨k, ?_⟩
  rw [hk]
  simp

end OMA.AuxStep

theorem OMA.solution : OMA.R_oeis_a245322_R1.H1 := by
  unfold OMA.R_oeis_a245322_R1.H1
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  rw [e1]
  obtain ⟨k1, hk1⟩ := OMA.AuxStep.amod (2 * (m + 1)) (by omega)
  obtain ⟨k2, hk2⟩ := OMA.AuxStep.amod (2 * m + 1) (by omega)
  have p1 : OMA.S_oeis_a245322.partOdd (2 * (m + 1)) 1 = 0 := by
    have : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [this, OMA.AuxStep.po1]
    have : ¬ Even (2 * m + 1) := by simp
    simp [this]
  have p2 : OMA.S_oeis_a245322.partOdd (2 * m + 1) 1 = 1 := by
    have : 2 * m + 1 = (2 * m) + 1 := rfl
    rw [OMA.AuxStep.po1]
    simp
  refine ⟨?_, ?_⟩
  · rw [hk1, p1]; exact ⟨k1, by push_cast; ring⟩
  · rw [hk2, p2]
    rcases neg_one_pow_eq_or ℤ ((2 * m + 1 - 1) / 2) with h | h
    · rw [h]; exact ⟨k2, by push_cast; ring⟩
    · rw [h]; exact ⟨k2 - 1, by push_cast; ring⟩
