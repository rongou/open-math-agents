import OMAStatements.S_mo_152285

open OMA.S_mo_152285

theorem OMA.solution : type_of% @OMA.S_mo_152285.main := by
  intro R _ A I J s t dM dN f _ _ _ _ _ hMs hNs
  classical
  obtain ⟨rM, hM⟩ := hMs
  obtain ⟨rN, hN⟩ := hNs
  let F : ∀ i : I, (∀ j : I, rM j < rM i → ℕ) → ℕ := fun i rec =>
    max ((dM (Finsupp.single i 1)).support.sup
        (fun j => if h : rM j < rM i then rec j h + 1 else 0))
      ((f (Finsupp.single i 1)).support.sup (fun j => rN j + 1))
  let g : I → ℕ := (InvImage.wf rM wellFounded_lt).fix F
  have hg : ∀ i, g i = F i (fun j _ => g j) := fun i => WellFounded.fix_eq _ _ _
  refine ⟨Sum.elim g rN, ?_⟩
  rintro (i | i) (j | j) h
  · simp only [coneCol, Finsupp.sumElim_apply, Sum.elim_inl, Finsupp.neg_apply, ne_eq,
      neg_eq_zero] at h
    have hr := hM i j h
    have hmem : j ∈ (dM (Finsupp.single i 1)).support := Finsupp.mem_support_iff.mpr h
    have := Finset.le_sup (f := fun j => if h : rM j < rM i then g j + 1 else 0) hmem
    simp only [hr, dif_pos] at this
    show g j < g i
    rw [hg i]
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans this (le_max_left _ _))
  · simp only [coneCol, Finsupp.sumElim_apply, Sum.elim_inr, ne_eq] at h
    have hmem : j ∈ (f (Finsupp.single i 1)).support := Finsupp.mem_support_iff.mpr h
    have := Finset.le_sup (f := fun j => rN j + 1) hmem
    show rN j < g i
    rw [hg i]
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans this (le_max_right _ _))
  · simp [coneCol, Finsupp.sumElim_apply] at h
  · simp only [coneCol, Finsupp.sumElim_apply, Sum.elim_inr, ne_eq] at h
    exact hN i j h
