import OMAStatements.S_oeis_a293858

open OMA.S_oeis_a293858

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_oeis_a293858.main := by
  refine ⟨?_, by decide, by decide, by decide⟩
  intro n hn h
  obtain ⟨q, hq, hqp, hqc⟩ := h
  have hs : (goodPrimes n).Nonempty := by
    refine ⟨q, ?_⟩
    simp [goodPrimes, hqp, hqc, hq]
  have hm : nearest n ∈ goodPrimes n := by
    have hh := Finset.sup_mem_of_nonempty (f := id) hs
    simpa [nearest] using hh
  have hp : nearest n ≤ n / 2 ∧ (nearest n).Prime ∧ (n - nearest n).Prime := by
    simpa [goodPrimes] using hm
  have hmax : ∀ r : ℕ, r ≤ n / 2 → r.Prime → (n - r).Prime → r ≤ nearest n := by
    intro r hr hrp hrc
    have hmem : r ∈ goodPrimes n := by simp [goodPrimes, hr, hrp, hrc]
    exact Finset.le_sup (f := id) hmem
  let P := (failedPrimes n).sort (· ≥ ·)
  have hmem : ∀ r : ℕ, r ∈ P ↔ r.Prime ∧ nearest n < r ∧ r ≤ n / 2 := by
    intro r
    simp only [P, Finset.mem_sort, failedPrimes, Finset.mem_filter, Finset.mem_range]
    rw [Nat.lt_succ_iff]
    tauto
  refine ⟨nearest n, P, rfl, hp.1, hp.2.1, hp.2.2,
    Finset.sortedGT_sort _, hmem, ?_, ?_, Finset.length_sort _, ?_⟩
  · intro r hr hc
    obtain ⟨hrp, hlt, hle⟩ := (hmem r).mp hr
    exact (not_lt_of_ge (hmax r hle hrp hc)) hlt
  · intro r hr hrp hrc
    have := hmax r hr hrp hrc
    omega
  · intro hprime
    have heq : n - n / 2 = n / 2 := by
      obtain ⟨k, hk⟩ := hn
      omega
    have hle := hmax (n / 2) le_rfl hprime (by simpa [heq] using hprime)
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r hr
    obtain ⟨_, hlt, hbound⟩ := (hmem r).mp hr
    omega
