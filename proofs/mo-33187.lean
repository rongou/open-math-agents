import OMAStatements.S_mo_33187

theorem OMA.solution : type_of% @OMA.S_mo_33187.main := by
  intro S _ η s fiber singular strata hηs hsclos hηsing hssing hclosed hdisj hchar hfiber hη1 hs2
  obtain ⟨n, hn, hηn⟩ := (hchar η).mp hηsing
  have hn1 : n = 1 := by
    have : fiber η = n := hfiber η n hηn
    omega
  have hηstr : η ∈ strata 1 := by
    simpa [hn1] using hηn
  have hsub : ({η} : Set S) ⊆ strata 1 := by
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    simpa [hx] using hηstr
  have hsstr1 : s ∈ strata 1 := by
    apply (hclosed 1).closure_subset
    exact closure_mono hsub hsclos
  obtain ⟨m, hm, hsm⟩ := (hchar s).mp hssing
  have hm2 : m = 2 := by
    have : fiber s = m := hfiber s m hsm
    omega
  have hsstr2 : s ∈ strata 2 := by
    simpa [hm2] using hsm
  exact (Set.disjoint_left.1 (hdisj 1 2 (by omega))) hsstr1 hsstr2
