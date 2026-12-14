import OMAStatements.S_mo_231796

open OMA.S_mo_231796

theorem OMA.solution : type_of% @OMA.S_mo_231796.main := by
  let toX : LimC → ℕ × Bool := fun x =>
    let n := baseProj ∅ (limProj ∅ x)
    (x.1 {n}).1
  let fromX : ℕ × Bool → LimC := fun p =>
    ⟨fun J => ⟨(p.1, if p.1 ∈ J then p.2 else false), fun hn => by simp [hn]⟩,
      fun {J J'} h => by
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · dsimp only [transition]
          by_cases hn : p.1 ∈ J
          · simp [hn, h hn]
          · simp [hn]⟩
  have hbase_eq : ∀ (x : LimC) (J : Finset ℕ), baseProj J (limProj J x) = baseProj ∅ (limProj ∅ x) := by
    intro x J
    have h := congrArg (fun y : C ∅ => y.1.1) (x.2 (Finset.empty_subset J))
    simpa [baseProj, limProj, transition] using h
  have hleft : ∀ x : LimC, fromX (toX x) = x := by
    intro x
    apply Subtype.ext
    funext J
    apply Subtype.ext
    have h0 : (toX x).1 = baseProj ∅ (limProj ∅ x) := by
      dsimp only [toX]
      exact hbase_eq x {baseProj ∅ (limProj ∅ x)}
    have hJ : baseProj J (limProj J x) = (toX x).1 := by
      rw [h0]
      exact hbase_eq x J
    apply Prod.ext
    · exact hJ.symm
    · dsimp only [fromX]
      by_cases hn : (toX x).1 ∈ J
      · rw [if_pos hn]
        have hsub : ({baseProj ∅ (limProj ∅ x)} : Finset ℕ) ⊆ J := by
          rw [Finset.singleton_subset_iff, ← h0]
          exact hn
        have hcompat := congrArg (fun y : C {baseProj ∅ (limProj ∅ x)} => y.1.2) (x.2 hsub)
        dsimp only [toX, transition] at hcompat ⊢
        have hmem : (x.1 J).1.1 ∈ ({baseProj ∅ (limProj ∅ x)} : Finset ℕ) := by
          rw [Finset.mem_singleton]
          exact hbase_eq x J
        rw [if_pos hmem] at hcompat
        exact hcompat.symm
      · rw [if_neg hn]
        have hn' : (x.1 J).1.1 ∉ J := by
          change baseProj J (limProj J x) ∉ J
          rw [hJ]
          exact hn
        exact ((x.1 J).2 hn').symm
  have hright : ∀ p : ℕ × Bool, toX (fromX p) = p := by
    intro p
    dsimp only [toX, fromX, baseProj, limProj]
    simp
  let e : LimC ≃ ℕ × Bool :=
    { toFun := toX
      invFun := fromX
      left_inv := hleft
      right_inv := hright }
  refine ⟨e, ?_, ?_⟩
  · intro J x
    change baseProj J (limProj J x) = (toX x).1
    rw [hbase_eq x J]
    exact (hbase_eq x {baseProj ∅ (limProj ∅ x)}).symm
  · rintro ⟨J, f, _, hfac⟩
    obtain ⟨n, hn⟩ := J.exists_notMem
    have h1 := hfac (fromX (n, false))
    have h2 := hfac (fromX (n, true))
    have heq : limProj J (fromX (n, false)) = limProj J (fromX (n, true)) := by
      apply Subtype.ext
      simp [limProj, fromX, hn]
    rw [heq] at h1
    have hcontra : e (fromX (n, false)) = e (fromX (n, true)) := h1.symm.trans h2
    simp only [e, Equiv.coe_fn_mk, hright] at hcontra
    exact Bool.false_ne_true (congrArg Prod.snd hcontra)
