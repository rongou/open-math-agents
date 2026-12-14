import OMAReductions.R_oeis_a400984_R1_H1_R1

-- Step oeis-a400984.R1.H1.R1.H1
-- Credit: @shingokmg
-- Method: T never creates a multiple of 3 (for odd x, 2 T x = 3x + 1; for even x, 3 | x/2
-- implies 3 | x), so the trajectory of k ≡ 2 (mod 3) avoids the multiple of 3 k + 1.

namespace OMA.P_oeis_a400984_R1_H1_R1_H1

lemma T_not_dvd (x : ℕ) (h : x % 3 ≠ 0) : OMA.S_oeis_a400984.T x % 3 ≠ 0 := by
  unfold OMA.S_oeis_a400984.T
  split_ifs with h2 <;> omega

lemma iter_not_dvd (k : ℕ) (h : k % 3 ≠ 0) :
    ∀ j, (OMA.S_oeis_a400984.T^[j] k) % 3 ≠ 0 := by
  intro j
  induction j with
  | zero => simpa using h
  | succ j ih => rw [Function.iterate_succ_apply']; exact T_not_dvd _ ih

end OMA.P_oeis_a400984_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a400984_R1_H1_R1.H1 := by
  intro k hk j hj
  have := OMA.P_oeis_a400984_R1_H1_R1_H1.iter_not_dvd k (by omega) j
  rw [hj] at this
  omega
