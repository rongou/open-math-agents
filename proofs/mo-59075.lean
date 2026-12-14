import OMAStatements.S_mo_59075

theorem OMA.solution : type_of% @OMA.S_mo_59075.main := by
  dsimp only
  refine ⟨isClosed_singleton, fun h => ?_⟩
  let a : MeasurableSpace (ℝ → Set.Icc (0 : ℝ) 1) :=
    { MeasurableSet' := fun s =>
        ∃ C : Set ℝ, C.Countable ∧ ∀ x y : ℝ → Set.Icc (0 : ℝ) 1,
          (∀ r ∈ C, x r = y r) → (x ∈ s ↔ y ∈ s)
      measurableSet_empty := ⟨∅, Set.countable_empty, fun _ _ _ => Iff.rfl⟩
      measurableSet_compl := fun _ ⟨C, hC, h⟩ =>
        ⟨C, hC, fun x y hxy => (h x y hxy).not⟩
      measurableSet_iUnion := fun f hf => by
        choose C hC hfC using hf
        refine ⟨⋃ n, C n, Set.countable_iUnion hC, fun x y hxy => ?_⟩
        simp only [Set.mem_iUnion]
        exact exists_congr fun n => hfC n x y fun r hr => hxy r (Set.mem_iUnion_of_mem n hr) }
  have b : (MeasurableSpace.pi : MeasurableSpace (ℝ → Set.Icc (0 : ℝ) 1)) ≤ a := by
    refine iSup_le fun r s hs => ?_
    rcases hs with ⟨t, _, rfl⟩
    exact ⟨{r}, Set.countable_singleton r, fun x y hxy => by
      simp only [Set.mem_preimage]
      rw [hxy r (Set.mem_singleton r)]⟩
  obtain ⟨C, c, d⟩ := b _ h
  have e : ∃ r : ℝ, r ∉ C := by
    by_contra h
    push Not at h
    have f : C = Set.univ := Set.eq_univ_iff_forall.mpr h
    rw [f] at c
    exact not_countable (Set.countable_univ_iff.mp c)
  obtain ⟨r, hr⟩ := e
  let z : ℝ → Set.Icc (0 : ℝ) 1 := fun _ => ⟨0, by norm_num⟩
  let y : ℝ → Set.Icc (0 : ℝ) 1 := Function.update z r ⟨1, by norm_num⟩
  have g : ∀ c ∈ C, y c = z c := fun c hc => by
    simp only [y]
    exact Function.update_of_ne (ne_of_mem_of_not_mem hc hr) _ z
  have k : y ∈ ({z} : Set (ℝ → Set.Icc (0 : ℝ) 1)) :=
    (d y z g).mpr (Set.mem_singleton z)
  have l : y r = z r := congrFun (Set.mem_singleton_iff.mp k) r
  have m : 1 = 0 := by
    have h := congrArg Subtype.val l
    simp [y, z] at h
  exact one_ne_zero m
