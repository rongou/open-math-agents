import OMAReductions.R_mo_373083_R1

-- Step mo-373083.R1.H2: hypothesis H2 of reduction mo-373083.R1
-- Credit: @MatEE404
-- H2 := the weighted binomial formula for a Boolean interval [s, t].
-- Proof: z ↦ z \ s is a bijection from [s, t] onto the subsets of t \ s, preserving the
-- exponents, and the sum over subsets is the binomial theorem Finset.sum_pow_mul_eq_add_pow.

theorem OMA.solution : OMA.R_mo_373083_R1.H2 := by
  intro n s t hst a b
  classical
  have hst' : s ⊆ t := hst
  rw [← Finset.card_sdiff_of_subset hst', ← Finset.sum_pow_mul_eq_add_pow a b (t \ s)]
  apply Finset.sum_nbij' (fun z => z \ s) (fun u => s ∪ u)
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset] at hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset]
    exact Finset.sdiff_subset_sdiff hz.2 le_rfl
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset] at hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset]
    exact ⟨Finset.subset_union_left, Finset.union_subset hst' (hu.trans Finset.sdiff_subset)⟩
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset] at hz
    exact Finset.union_sdiff_of_subset hz.1
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset] at hu
    rw [Finset.union_sdiff_left]
    apply Finset.sdiff_eq_self_of_disjoint
    exact Finset.disjoint_of_subset_left hu Finset.sdiff_disjoint
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    have h1 : s ⊆ z := hz.1
    have h2 : z ⊆ t := hz.2
    have c1 := Finset.card_le_card h1
    have c2 := Finset.card_le_card h2
    rw [Finset.card_sdiff_of_subset h1, Finset.card_sdiff_of_subset hst']
    congr 2
    omega
