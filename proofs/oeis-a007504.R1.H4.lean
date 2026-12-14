import OMAReductions.R_oeis_a007504_R1

-- Step H4 of reduction oeis-a007504.R1 (reductions/oeis-a007504.R1.lean)
-- Credit: @julianibarz

private theorem brown_subset_sum (S : Finset ℕ)
    (h : ∀ d ∈ S, d ≤ 1 + ∑ e ∈ S.filter (fun e => e < d), e) :
    ∀ m : ℕ, m ≤ ∑ d ∈ S, d → ∃ D : Finset ℕ, D ⊆ S ∧ m = ∑ d ∈ D, d := by
  induction S using Finset.induction_on_max with
  | empty =>
    intro m hm
    refine ⟨∅, Finset.Subset.rfl, ?_⟩
    simpa using hm
  | insert a S hmax ih =>
    have ha : a ∉ S := fun ha => (lt_irrefl a) (hmax a ha)
    have hsmall : ∀ d ∈ S, d ≤ 1 + ∑ e ∈ S.filter (fun e => e < d), e := by
      intro d hd
      have had : ¬ a < d := not_lt_of_ge (hmax d hd).le
      simpa only [Finset.filter_insert, if_neg had] using
        h d (Finset.mem_insert_of_mem hd)
    have hgap : a ≤ 1 + ∑ d ∈ S, d := by
      simpa only [Finset.filter_insert, lt_irrefl, if_false,
        Finset.filter_true_of_mem hmax] using h a (Finset.mem_insert_self a S)
    intro m hm
    rw [Finset.sum_insert ha] at hm
    by_cases hcovered : m ≤ ∑ d ∈ S, d
    · obtain ⟨D, hD, hsum⟩ := ih hsmall m hcovered
      exact ⟨D, hD.trans (Finset.subset_insert a S), hsum⟩
    · obtain ⟨D, hD, hsum⟩ := ih hsmall (m - a) (by omega)
      refine ⟨insert a D, Finset.insert_subset_insert a hD, ?_⟩
      rw [Finset.sum_insert (fun hd => ha (hD hd))]
      omega

theorem OMA.solution : OMA.R_oeis_a007504_R1.H4 := by
  intro q hq h
  refine ⟨hq, fun m _ hm => brown_subset_sum q.divisors h m ?_⟩
  have hmem := Nat.mem_divisors_self q (Nat.ne_of_gt hq)
  exact hm.trans (Finset.single_le_sum (fun d _ => Nat.zero_le d) hmem)
