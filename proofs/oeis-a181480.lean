import OMAStatements.S_oeis_a181480

open OMA.S_oeis_a181480

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a181480.main) := by
  intro h
  let μ : YoungDiagram := YoungDiagram.ofRowLens [1] (by decide)
  have hcells : μ.cells = {(0, 0)} := by decide
  have hcard : μ.cells.card = 1 := by simp [hcells]
  have hrows : μ.rowLens.length ≤ 8 := by
    dsimp [μ]
    rw [YoungDiagram.rowLens_length_ofRowLens (by simp)]
    decide
  have hm (i j : ℕ) (hij : (i,j) ∈ μ) : i = 0 ∧ j = 0 := by
    have hh : (i,j) ∈ μ.cells := hij
    simpa [hcells] using hh
  let T (k : ℕ) : SemistandardYoungTableau μ :=
    { entry := fun i j => if i = 0 ∧ j = 0 then k else 0
      row_weak' := by
        intro i j1 j2 hj hc
        have := (hm i j2 hc).2
        omega
      col_strict' := by
        intro i1 i2 j hi hc
        have := (hm i2 j hc).1
        omega
      zeros' := by
        intro i j hn
        split
        · rename_i he
          obtain ⟨rfl, rfl⟩ := he
          exfalso
          apply hn
          change (0,0) ∈ μ.cells
          simp [hcells]
        · rfl }
  let w (k : ℕ) (i : Fin 8) : ℕ :=
    (μ.cells.filter (fun c => T k c.1 c.2 = i.val)).card
  have hw (k : ℕ) (hk : k < 8) : HasWeight μ (w k) := by
    refine ⟨T k, ?_, fun i => rfl⟩
    rintro ⟨i,j⟩ hj
    obtain ⟨rfl,rfl⟩ := hm i j hj
    change (if (0 : ℕ) = 0 ∧ (0 : ℕ) = 0 then k else 0) < 8
    simpa using hk
  obtain ⟨e⟩ := h 1 (by decide)
  let a : {v : YoungDiagram × (Fin 8 → ℕ) // v.1.cells.card = 1 ∧ v.1.rowLens.length ≤ 8 ∧ HasWeight v.1 v.2} :=
    ⟨(μ,w 0), hcard, hrows, hw 0 (by decide)⟩
  let b : {v : YoungDiagram × (Fin 8 → ℕ) // v.1.cells.card = 1 ∧ v.1.rowLens.length ≤ 8 ∧ HasWeight v.1 v.2} :=
    ⟨(μ,w 1), hcard, hrows, hw 1 (by decide)⟩
  have hc : coefficient (1 - 1) = 1 := by decide
  have he : e.symm a = e.symm b := by
    apply Fin.ext
    have ha := (e.symm a).isLt
    have hb := (e.symm b).isLt
    omega
  have hab := e.symm.injective he
  have hh := congrArg (fun v => v.val.2 (0 : Fin 8)) hab
  change w 0 0 = w 1 0 at hh
  have hT (k : ℕ) : T k 0 0 = k := by
    change (if (0 : ℕ) = 0 ∧ (0 : ℕ) = 0 then k else 0) = k
    simp
  simp [w, hcells, Finset.filter_singleton, hT] at hh
