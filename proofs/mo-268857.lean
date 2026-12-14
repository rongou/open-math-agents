import OMAStatements.S_mo_268857

open Set OMA.S_mo_268857

theorem OMA.part1 (X : Type*) [TopologicalSpace X] [IrreducibleSpace X] :
    HausdorffExponentials X := by
  intro Y _ _
  obtain ⟨x0⟩ := (inferInstance : Nonempty X)
  refine ⟨⟨Prod.fst, continuous_fst⟩, ?_⟩
  intro Z _ f
  have hconst : ∀ (z : Z) (x : X),
      f (z, x) = f (z, x0) := by
    intro z x
    have hc : Continuous (fun x : X => f (z, x)) := by fun_prop
    have hirr : IsPreirreducible (range (fun x : X => f (z, x))) := by
      rw [← image_univ]
      exact (IrreducibleSpace.isIrreducible_univ X).isPreirreducible.image _ hc.continuousOn
    exact hirr.subsingleton (mem_range_self x) (mem_range_self x0)
  refine ⟨⟨fun z => f (z, x0), by fun_prop⟩, ?_, ?_⟩
  · intro z x
    simp only [ContinuousMap.coe_mk]
    exact (hconst z x).symm
  · intro g hg
    ext z
    simp only [ContinuousMap.coe_mk] at hg ⊢
    exact hg z x0

theorem OMA.irr : @IrreducibleSpace ℝ (cocountable ℝ) := by
  let _ := cocountable ℝ
  refine { isPreirreducible_univ := ?_, toNonempty := ⟨0⟩ }
  · intro u v hu hv ⟨a, _, ha⟩ ⟨b, _, hb⟩
    rcases hu with rfl | hu
    · simp at ha
    rcases hv with rfl | hv
    · simp at hb
    by_contra h
    rw [univ_inter, not_nonempty_iff_eq_empty] at h
    apply Cardinal.not_countable_real
    have : (u ∩ v)ᶜ.Countable := by rw [compl_inter]; exact hu.union hv
    rwa [h, compl_empty] at this

theorem OMA.notcore : ¬ @CoreCompact ℝ (cocountable ℝ) := by
  let _ := cocountable ℝ
  intro hcc
  obtain ⟨V, hV, h0V, hW⟩ := hcc univ (Or.inr (by simp)) 0 trivial
  have hVc : Vᶜ.Countable := hV.resolve_left (by rintro rfl; simp at h0V)
  have hVinf : V.Infinite := by
    intro hfin
    apply Cardinal.not_countable_real
    have := hfin.countable.union hVc
    rwa [union_compl_self] at this
  let e := hVinf.natEmbedding
  let K : ℕ → Set ℝ := fun n => {y | ∃ m, n ≤ m ∧ y = (e m : ℝ)}
  have hKc : ∀ n, (K n).Countable := by
    intro n
    apply (countable_range (fun m => (e m : ℝ))).mono
    rintro y ⟨m, _, rfl⟩
    exact mem_range_self m
  have hdir : Directed (· ⊆ ·) (fun n => (K n)ᶜ) := by
    intro a b
    refine ⟨max a b, ?_, ?_⟩
    · intro y hy ⟨m, hm, hym⟩
      exact hy ⟨m, le_trans (le_max_left _ _) hm, hym⟩
    · intro y hy ⟨m, hm, hym⟩
      exact hy ⟨m, le_trans (le_max_right _ _) hm, hym⟩
  have hop : ∀ n, IsOpen ((K n)ᶜ) := by
    intro n
    right
    simpa using hKc n
  have hcov : (univ : Set ℝ) ⊆ ⋃ n, (K n)ᶜ := by
    intro y _
    rw [mem_iUnion]
    by_cases hy : ∃ m, y = (e m : ℝ)
    · obtain ⟨m, rfl⟩ := hy
      refine ⟨m + 1, ?_⟩
      rintro ⟨k, hk, hkm⟩
      have : m = k := e.injective (Subtype.ext hkm)
      omega
    · refine ⟨0, ?_⟩
      rintro ⟨k, _, hk⟩
      exact hy ⟨k, hk⟩
  obtain ⟨n, hn⟩ := hW ℕ (fun n => (K n)ᶜ) hdir hop hcov
  have h1 : (e n : ℝ) ∈ V := (e n).2
  exact hn h1 ⟨n, le_rfl, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_268857.main := by
  refine ⟨fun X _ _ => OMA.part1 X, ?_, OMA.notcore⟩
  let _ := cocountable ℝ
  have := OMA.irr
  exact OMA.part1 ℝ
