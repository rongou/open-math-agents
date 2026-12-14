import OMAStatements.S_arxiv_2005_05637

open OMA.S_arxiv_2005_05637

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_05637.main := by
  intro R A V _ _ _ edge c connected
  let B := Algebra.adjoin R {x : A | ∃ u v, edge u v ∧ x = c v - c u}
  have h : ∀ u v : V, c v - c u ∈ B := by
    intro u v
    have huv := connected u v
    induction huv with
    | rel x y e => exact Algebra.subset_adjoin ⟨x, y, e, rfl⟩
    | refl x => simpa only [sub_self] using B.zero_mem
    | symm x y _ ih =>
      rw [← neg_sub]
      exact B.neg_mem ih
    | trans x y z _ _ ih₁ ih₂ =>
      rw [← sub_add_sub_cancel (c z) (c y) (c x)]
      exact B.add_mem ih₂ ih₁
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro x ⟨u, v, _, rfl⟩
    exact h u v
  · apply Algebra.adjoin_le
    rintro x ⟨u, v, _, rfl⟩
    by_cases huv : u = v
    · subst v
      rw [sub_self]
      exact Subalgebra.zero_mem _
    · exact Algebra.subset_adjoin ⟨u, v, huv, rfl⟩
