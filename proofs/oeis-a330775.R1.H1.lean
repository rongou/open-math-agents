import OMAReductions.R_oeis_a330775_R1
-- Step oeis-a330775.R1.H1: hypothesis H1 of reduction oeis-a330775.R1
-- Credit: @muhuuh

/-!
A finite check: every prime `p ≤ 400` has an explicit even `0 < m ≤ p` with `m * p + 1` prime;
the other values are not prime (all facts by `norm_num`).
-/

theorem OMA.solution : OMA.R_oeis_a330775_R1.H1 := by
  intro p hp hprime
  interval_cases p
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨2, ⟨1, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, ⟨1, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · exact ⟨2, ⟨1, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · exact ⟨4, ⟨2, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨2, ⟨1, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · exact ⟨4, ⟨2, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨6, ⟨3, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · exact ⟨10, ⟨5, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨2, ⟨1, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨2, ⟨1, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · exact ⟨10, ⟨5, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨4, ⟨2, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨2, ⟨1, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · exact ⟨4, ⟨2, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨6, ⟨3, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨2, ⟨1, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨12, ⟨6, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · exact ⟨6, ⟨3, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨4, ⟨2, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨8, ⟨4, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · exact ⟨4, ⟨2, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨4, ⟨2, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨2, ⟨1, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨2, ⟨1, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨4, ⟨2, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨6, ⟨3, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · exact ⟨6, ⟨3, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨6, ⟨3, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · exact ⟨10, ⟨5, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨2, ⟨1, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨4, ⟨2, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨2, ⟨1, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨6, ⟨3, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · exact ⟨4, ⟨2, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨8, ⟨4, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · exact ⟨6, ⟨3, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨10, ⟨5, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨4, ⟨2, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨14, ⟨7, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨2, ⟨1, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨2, ⟨1, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · exact ⟨6, ⟨3, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨2, ⟨1, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · exact ⟨4, ⟨2, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨18, ⟨9, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · exact ⟨4, ⟨2, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨10, ⟨5, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨12, ⟨6, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨24, ⟨12, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · exact ⟨12, ⟨6, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨2, ⟨1, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨2, ⟨1, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · exact ⟨6, ⟨3, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨2, ⟨1, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨6, ⟨3, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨6, ⟨3, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨8, ⟨4, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · exact ⟨6, ⟨3, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨4, ⟨2, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨2, ⟨1, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · exact ⟨6, ⟨3, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨2, ⟨1, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨4, ⟨2, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨6, ⟨3, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · exact ⟨6, ⟨3, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨26, ⟨13, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨6, ⟨3, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨10, ⟨5, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨6, ⟨3, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · exact ⟨10, ⟨5, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨14, ⟨7, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨2, ⟨1, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨6, ⟨3, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨4, ⟨2, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨12, ⟨6, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨12, ⟨6, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨24, ⟨12, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
  · exact ⟨6, ⟨3, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime
