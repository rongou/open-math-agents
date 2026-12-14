import OMAStatements.S_mo_100903

open OMA.S_mo_100903

theorem OMA.solution : type_of% @OMA.S_mo_100903.main := by
  intro M S μ hpos
  classical
  have hμ : ∑ s : S, μ s = 1 := by
    have h := μ.tsum_coe
    rwa [tsum_fintype] at h
  have hsum : ∑ p : Fin M → S, ∏ i, μ (p i) = 1 := by
    have h := Finset.prod_univ_sum (fun _ : Fin M => (Finset.univ : Finset S)) (fun _ s => μ s)
    simp only [Fintype.piFinset_univ, hμ, Finset.prod_const_one] at h
    exact h.symm
  have hM : ∀ p : Fin M → S, (M : ℤ) ≤ position p Prod.fst M := by
    intro p
    have h1 : ∀ i : Fin M, (1 : ℤ) ≤ (p i).val.1 := fun i => hpos (p i)
    have h2 := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin M))) => h1 i)
    simp only [position, Fin.is_lt, if_true]
    simpa using h2
  have hex : ∀ p : Fin M → S, ∃ k, (M : ℤ) ≤ position p Prod.fst k := fun p => ⟨M, hM p⟩
  refine ⟨PMF.ofFintype (fun p => ∏ i, μ (p i)) hsum, fun p => Nat.find (hex p), ?_, ?_, ?_⟩
  · intro p
    simp [PMF.ofFintype_apply]
  · intro p
    refine ⟨Nat.find_min' (hex p) (hM p), Nat.find_spec (hex p), ?_⟩
    intro k hk
    exact lt_of_not_ge (Nat.find_min (hex p) hk)
  · intro y
    rw [PMF.map_apply, tsum_fintype]
    apply Finset.sum_congr rfl
    intro p _
    have hT : Nat.find (hex p) ≤ M := Nat.find_min' (hex p) (hM p)
    have hc : (M : ℤ) ≤ position p Prod.fst (Nat.find (hex p)) ∧
        ∀ j < Nat.find (hex p), position p Prod.fst j < (M : ℤ) :=
      ⟨Nat.find_spec (hex p), fun j hj => lt_of_not_ge (Nat.find_min (hex p) hj)⟩
    rw [Finset.sum_eq_single (Nat.find (hex p))]
    · rw [PMF.ofFintype_apply]
      by_cases hy : position p Prod.snd (Nat.find (hex p)) = y
      · rw [if_pos hy.symm, if_pos ⟨hc.1, hc.2, hy⟩]
      · rw [if_neg (fun h => hy h.symm), if_neg (fun h => hy h.2.2)]
    · intro b _ hb
      rw [if_neg]
      intro h
      apply hb
      apply le_antisymm
      · by_contra hlt
        exact absurd hc.1 (not_le.2 (h.2.1 _ (lt_of_not_ge hlt)))
      · exact Nat.find_min' (hex p) h.1
    · intro h
      exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hT)) h
