import OMAReductions.R_oeis_a109326_R1_H1_R1

-- Step oeis-a109326.R1.H1.R1.H1: positivity of the proposed closed-form number.

open OMA.S_oeis_a109326

theorem OMA.solution : OMA.R_oeis_a109326_R1_H1_R1.H1 := by
  intro n hn
  have h0 : 0 ∈ Finset.range (n - 2) := Finset.mem_range.mpr (by omega)
  have hle := Finset.single_le_sum (f := fun k => 10 ^ (2 ^ k + 1)) (fun _ _ => Nat.zero_le _) h0
  have h100 : 100 ≤ ∑ k ∈ Finset.range (n - 2), 10 ^ (2 ^ k + 1) := by simpa using hle
  show 0 < (∑ k ∈ Finset.range (n - 2), 10 ^ (2 ^ k + 1)) + n - 82
  omega
