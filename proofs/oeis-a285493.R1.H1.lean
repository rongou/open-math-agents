import OMAReductions.R_oeis_a285493_R1

-- Step oeis-a285493.R1.H1: hypothesis H1 of reduction oeis-a285493.R1
-- Credit: @markgoho
-- H1 := ∀ a : ℕ → ℕ, Spec a →     Set.MapsTo a {n | 0 < n} {k | 0 < k} ∧ Set.InjOn a {n | 0 < n}

theorem OMA.solution : OMA.R_oeis_a285493_R1.H1 := by
  intro a hs
  refine ⟨fun n hn => (hs n hn).1, ?_⟩
  intro m hm n hn h
  by_contra hne
  rcases lt_or_gt_of_ne hne with h1 | h1
  · exact (hs n hn).2.1 m hm h1 h
  · exact (hs m hm).2.1 n hn h1 h.symm
