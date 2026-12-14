import OMAReductions.R_oeis_a087713_R1_H1_R1

-- Step oeis-a087713.R1.H1.R1.H2
-- Credit: @shingokmg
-- Method: q ≠ 0 forces the prime-factor set to be nonempty, and a finset sup is attained by a member.

open OMA.S_oeis_a087713 in
theorem OMA.solution : OMA.R_oeis_a087713_R1_H1_R1.H2 := by
  intro p q _ hq hterm
  unfold termAtPrime at hterm
  set s := ((p - 1) * (p + 1)).primeFactors with hs
  have hne : s.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [h, Finset.sup_empty] at hterm
    exact hq.ne_zero (by simpa using hterm.symm)
  obtain ⟨r, hr, hreq⟩ := Finset.exists_mem_eq_sup s hne id
  rw [hreq] at hterm
  simp only [id] at hterm
  rw [← hterm]
  exact Nat.dvd_of_mem_primeFactors hr
