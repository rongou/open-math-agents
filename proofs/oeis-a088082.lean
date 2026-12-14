import OMAStatements.S_oeis_a088082
open OMA.S_oeis_a088082
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a088082.main) := fun h => by
  have u : Good 5 3 := fun r hr => by
    obtain ⟨a, b⟩ := Finset.mem_Icc.1 hr
    interval_cases r
    exacts [⟨2, 3, by decide⟩, ⟨3, 5, by decide⟩, ⟨2, 5, by decide⟩]
  have v : Good 7 4 := fun r hr => by
    obtain ⟨a, b⟩ := Finset.mem_Icc.1 hr
    interval_cases r
    exacts [⟨2, 3, by decide⟩, ⟨3, 5, by decide⟩, ⟨2, 5, by decide⟩, ⟨3, 7, by decide⟩]
  obtain ⟨q, q', a, -, b, c, d⟩ := (show A088081 4 ∈ _ from Nat.sInf_mem ⟨7, by decide, v⟩).2 4 (by decide)
  have := a.two_le
  have := Nat.le_of_dvd (by omega) d
  exact absurd (h 3 (by decide) ((Nat.sInf_le ⟨by decide, u⟩ : A088081 3 ≤ 5).trans_lt (by omega : 5 < A088081 4))) (by decide)
