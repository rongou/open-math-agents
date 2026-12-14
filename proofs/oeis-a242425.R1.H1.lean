import OMAReductions.R_oeis_a242425_R1
-- Step oeis-a242425.R1.H1: hypothesis H1 of reduction oeis-a242425.R1
-- Credit: @muhuuh

/-!
A finite check: for each prime `5 < p ≤ 400` explicit `0 < k` with `k ^ 2 < p` and prime
`q < p` with `k ^ 2 * q ≡ 1 [MOD p]`; the other values are not prime.
-/

theorem OMA.solution : OMA.R_oeis_a242425_R1.H1 := by
  intro p hp hprime h5
  interval_cases p
  · norm_num at hprime
  · exact ⟨2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · exact ⟨3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨2, 13, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · exact ⟨2, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨4, 13, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨3, 13, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · exact ⟨3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨4, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨2, 31, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · exact ⟨2, 11, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨4, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨5, 17, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨6, 41, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · exact ⟨7, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨2, 17, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨6, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · exact ⟨6, 71, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨4, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨3, 37, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨2, 67, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨2, 73, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨4, 19, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · exact ⟨3, 23, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨6, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · exact ⟨3, 97, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨8, 83, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨3, 113, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨4, 41, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨2, 103, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · exact ⟨3, 31, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨6, 29, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · exact ⟨7, 37, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨10, 11, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨2, 41, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨8, 107, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨6, 149, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨5, 43, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · exact ⟨5, 29, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨5, 107, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · exact ⟨3, 43, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨4, 37, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · exact ⟨10, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨2, 53, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨6, 31, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨3, 101, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · exact ⟨4, 43, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨10, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨15, 17, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · exact ⟨2, 181, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨5, 241, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨2, 193, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨8, 37, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨7, 11, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · exact ⟨3, 241, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨8, 13, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨2, 211, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · exact ⟨2, 71, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨5, 211, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨12, 113, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨8, 277, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · exact ⟨4, 137, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨9, 227, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨2, 83, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨6, 103, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨6, 241, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · exact ⟨6, 223, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨3, 157, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨13, 17, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨4, 23, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨3, 83, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨3, 337, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨9, 331, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨3, 173, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨3, 353, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
