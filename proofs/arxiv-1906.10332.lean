import OMAStatements.S_arxiv_1906_10332

open OMA.S_arxiv_1906_10332

theorem OMA.solution : type_of% @OMA.S_arxiv_1906_10332.main := by
  intro V _ _ G _
  classical
  set p := Fintype.card V
  set q := Fintype.card G.edgeSet
  let eV := Fintype.equivFin V
  let eE := Fintype.equivFin G.edgeSet
  -- the edge sum at a vertex, with edge e labelled p + eE e (shifted by one)
  let S : V → ℕ := fun u =>
    ∑ e ∈ Finset.univ.filter (fun e : G.edgeSet => u ∈ (e : Sym2 V)), (p + (eE e : ℕ) + 1)
  let t : Fin p → ℕ := S ∘ eV.symm
  let π := Tuple.sort t
  have hmono : Monotone (t ∘ π) := Tuple.monotone_sort t
  let σ := eV.trans π.symm
  let f := (Equiv.sumCongr σ eE).trans finSumFinEquiv
  refine ⟨f, ?_⟩
  have hw : ∀ u, weight G f u = (σ u : ℕ) + 1 + S u := by
    intro u
    simp only [weight, f, S, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
      Sum.map_inr, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd,
      Fin.val_natAdd]
  have hS : ∀ u, S u = (t ∘ π) (σ u) := by
    intro u
    simp [t, σ, Function.comp]
  intro u v huv hEq
  have hσ := fun h => G.ne_of_adj huv (σ.injective h)
  rw [hw, hw, hS, hS] at hEq
  rcases lt_or_gt_of_ne hσ with h | h
  · have := hmono h.le
    have : ((σ u : ℕ)) < σ v := h
    omega
  · have := hmono h.le
    have : ((σ v : ℕ)) < σ u := h
    omega


