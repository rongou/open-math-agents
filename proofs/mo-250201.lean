import OMAStatements.S_mo_250201

theorem OMA.solution : type_of% @OMA.S_mo_250201.main := by
  classical
  intro L _
  constructor
  · rintro ⟨n, ⟨e⟩⟩
    let f (i) : LatticeHom L ℝ :=
      ⟨⟨fun x => e x i, fun x y => congrFun (map_sup e x y) i⟩,
        fun x y => congrFun (map_inf e x y) i⟩
    refine ⟨n, f, e.injective, ?_, ?_⟩
    · intro i a
      exact ⟨e.symm (fun _ => a), congrFun (e.apply_symm_apply _) i⟩
    · intro i j hij a b
      let v (k : Fin (n + 1)) := if k = i then a else b
      refine ⟨e.symm v, ?_, ?_⟩ <;> simp [f, v, hij.symm]
  · rintro ⟨n, f, hinj, hone, htwo⟩
    let F (x) (i) := f i x
    have onto : Function.Surjective F := by
      intro v
      have pair (i j) : ∃ x, f i x = v i ∧ f j x = v j := by
        by_cases h : i = j
        · subst j
          obtain ⟨x, hx⟩ := hone i (v i)
          exact ⟨x, hx, hx⟩
        · exact htwo i j h _ _
      choose w hw₁ hw₂ using pair
      let row (i : Fin (n + 1)) := Finset.univ.inf' Finset.univ_nonempty (w i)
      have upper (i k : Fin (n + 1)) : f k (row i) ≤ v k := by
        rw [← hw₂ i k]
        exact OrderHomClass.mono (f k) (Finset.inf'_le _ (Finset.mem_univ k))
      have diag (k : Fin (n + 1)) : v k ≤ f k (row k) := by
        dsimp only [row]
        rw [map_finset_inf', Finset.le_inf'_iff]
        intro j _
        exact (hw₁ k j).ge
      refine ⟨Finset.univ.sup' Finset.univ_nonempty row, funext fun k => ?_⟩
      change f k _ = v k
      rw [map_finset_sup']
      exact le_antisymm (Finset.sup'_le _ _ (fun i _ => upper i k))
        ((diag k).trans (Finset.le_sup' ((f k) ∘ row) (Finset.mem_univ k)))
    refine ⟨n, ⟨⟨Equiv.ofBijective F ⟨hinj, onto⟩, ?_⟩⟩⟩
    intro x y
    change (∀ i, f i x ≤ f i y) ↔ x ≤ y
    constructor
    · intro h
      apply inf_eq_left.mp
      apply hinj
      exact funext fun i => (map_inf (f i) x y).trans (inf_eq_left.mpr (h i))
    · exact fun h i => OrderHomClass.mono (f i) h

