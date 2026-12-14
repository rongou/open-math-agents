import OMAStatements.S_arxiv_2604_16653

open MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_16653.main := by
  intro X Y _ _ _ _ _ _ _ _ μ f g hgen hfg
  classical
  obtain ⟨m, a, xs, _, hinj, hμ⟩ := hgen
  have hμapp : ∀ s : Set X, μ s = ∑ i, if xs i ∈ s then a i else 0 := by
    intro s
    rw [hμ, Measure.finsetSum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [Measure.smul_apply, Measure.dirac_apply, smul_eq_mul]
    by_cases h : xs i ∈ s <;> simp [h]
  have hae : ∀ h : X → Y, AEMeasurable h μ := by
    intro h
    rw [hμ, ← Measure.sum_fintype]
    exact AEMeasurable.sum_measure (fun _ => aemeasurable_dirac.smul_measure _)
  have hmapapp : ∀ (h : X → Y) (y : Y),
      Measure.map h μ {y} = ∑ i, if h (xs i) = y then a i else 0 := by
    intro h y
    rw [Measure.map_apply_of_aemeasurable (hae h) (measurableSet_singleton y), hμapp]
    rfl
  intro x hx
  obtain ⟨i0, rfl⟩ : ∃ i0, xs i0 = x := by
    by_contra hne
    push_neg at hne
    rw [Measure.mem_support_iff_forall] at hx
    have hU : (Set.range xs)ᶜ ∈ nhds x := by
      refine IsOpen.mem_nhds ?_ ?_
      · exact (Set.finite_range xs).isClosed.isOpen_compl
      · rintro ⟨i, hi⟩
        exact hne i hi
    have h0 := hx _ hU
    rw [hμapp] at h0
    simp at h0
  have key := congrArg (fun ν => ν {f (xs i0)}) hfg
  simp only [hmapapp] at key
  have hS : (Finset.univ.filter fun i => f (xs i) = f (xs i0)) =
      (Finset.univ.filter fun i => g (xs i) = f (xs i0)) := by
    apply hinj
    simp only [Finset.sum_filter]
    exact key
  have hmem : i0 ∈ Finset.univ.filter fun i => g (xs i) = f (xs i0) := by
    rw [← hS]
    simp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  exact hmem.symm

