import OMAReductions.R_oeis_a001277_R1
import Mathlib

-- Step oeis-a001277.R1.H1

namespace OMA.A001277H1Aux

open OMA.S_oeis_a001277 Finset

theorem closed (b : ℕ) : ∀ r, avoid r b = ∑ j ∈ range (b+1), (-1:ℤ)^j * (b.choose j) * ((r-j).factorial : ℤ) := by
  induction b with
  | zero => intro r; simp [avoid]
  | succ b ih =>
    intro r
    rw [avoid, ih, ih, sum_range_succ' _ (b+1)]
    simp only [Nat.choose_succ_succ, Nat.cast_add, mul_add, add_mul, sum_add_distrib]
    rw [sum_range_succ (fun j => (-1:ℤ)^(j+1) * ((b.choose (j+1) : ℕ):ℤ) * _)]
    simp [Nat.choose_succ_self, pow_succ, Nat.sub_sub, sum_range_succ' (fun j => (-1:ℤ)^j * (b.choose j:ℤ) * ((r-j).factorial:ℤ))]
    ring_nf

theorem asc (n k : ℕ) (h : k ≤ n) : n.choose k * (n-k).factorial = (k+1).ascFactorial (n-k) := by
  have h1 := Nat.factorial_mul_ascFactorial k (n-k)
  have h2 := Nat.choose_mul_factorial_mul_factorial h
  rw [Nat.add_sub_cancel' h] at h1
  have hk := Nat.factorial_pos k
  apply Nat.eq_of_mul_eq_mul_left hk
  rw [h1, ← h2]; ring

theorem dd (n : ℕ) : avoid n n = (numDerangements n : ℤ) := by
  rw [closed, numDerangements_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [mul_assoc, ← asc n k (by simp at hk; omega)]
  push_cast; ring

theorem a_eq (n : ℕ) : a n = ∑ r ∈ range n, (r:ℤ) * avoid r (r-1) := by
  unfold a
  simp only [sum_const, card_range, nsmul_eq_mul]
  rcases n with _ | n
  · simp
  rw [sum_range_succ', Finset.sum_Ico_eq_sum_range]
  simp only [Nat.cast_zero, zero_mul, add_zero]
  rw [show n + 1 - 1 = n by omega, ← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  simp at hi
  rw [show n + 1 - (1 + (n - 1 - i)) = i + 1 by omega]

theorem fb_succ (n : ℕ) : fixedBlock (n+1) = fixedBlock n + (n+1) * avoid n n := by
  unfold fixedBlock; rw [Finset.sum_range_succ]; simp

theorem split (s : ℕ) : avoid (s+1) s = avoid (s+1) (s+1) + avoid s s := by
  rw [avoid]; simp

theorem mainH1 : ∀ n : ℕ, 2 ≤ n → a n = if Even n then fixedBlock n else fixedBlock n - 1 := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simp [a_eq, fixedBlock, sum_range_succ, avoid]
  | succ m hm ih =>
    obtain ⟨s, rfl⟩ : ∃ s, m = s + 1 := ⟨m-1, by omega⟩
    rw [a_eq, sum_range_succ, ← a_eq, ih, fb_succ (s+1), show s+1-1 = s by omega, split]; simp only [dd]
    have hd := numDerangements_succ s
    rcases Nat.even_or_odd s with he | ho
    · have h1 : ¬ Even (s+1) := by rw [Nat.even_add_one]; simpa
      have h2 : Even (s+1+1) := by rw [Nat.even_add_one, Nat.even_add_one]; simpa
      simp only [h1, h2, if_false, if_true]
      rw [he.neg_one_pow] at hd; push_cast; linear_combination (-1:ℤ) * hd
    · have h1 : Even (s+1) := by rw [Nat.even_add_one]; simpa using Nat.not_even_iff_odd.mpr ho
      have h2 : ¬ Even (s+1+1) := by rw [Nat.even_add_one]; simpa
      simp only [h1, h2, if_false, if_true]
      rw [ho.neg_one_pow] at hd; push_cast; linear_combination (-1:ℤ) * hd

end OMA.A001277H1Aux

theorem OMA.solution : OMA.R_oeis_a001277_R1.H1 := by
  unfold OMA.R_oeis_a001277_R1.H1
  exact OMA.A001277H1Aux.mainH1
