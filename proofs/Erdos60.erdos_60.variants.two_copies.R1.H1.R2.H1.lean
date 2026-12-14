import OMAReductions.R_Erdos60_erdos_60_variants_two_copies_R1_H1_R2

-- Step Erdos60.erdos_60.variants.two_copies.R1.H1.R2.H1: hypothesis H1 of reduction Erdos60.erdos_60.variants.two_copies.R1.H1.R2
-- Credit: @MatEE404
-- H1 := for a nonedge uv of a four-cycle-free graph, #(paths u a b v) + #(N(u) ∩ D(v)) = deg u.
-- Proof: a vertex a other than v has at most one common neighbour with v (two would give a
-- four-cycle). So the map (a, b) ↦ a is a bijection from the three-edge paths onto the
-- neighbours of u outside D(v) (a neighbour of u is never v since uv is not an edge), and
-- N(u) \ D(v) together with N(u) ∩ D(v) has deg u elements.

open SimpleGraph Finset

theorem OMA.solution : OMA.R_Erdos60_erdos_60_variants_two_copies_R1_H1_R2.H1 := by
  intro n F _ hfree u v huv
  classical
  have huniq : ∀ x w w' : Fin n, x ≠ v → F.Adj x w → F.Adj w v → F.Adj x w' → F.Adj w' v →
      w = w' := by
    intro x w w' hxv h1 h2 h3 h4
    by_contra hww
    apply hfree
    let f : Fin 4 → Fin n := ![x, w, v, w']
    have hinj : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢ <;>
        first
        | exact h1.ne hij | exact h1.ne hij.symm | exact h3.ne hij | exact h3.ne hij.symm
        | exact h2.ne hij | exact h2.ne hij.symm | exact h4.ne hij | exact h4.ne hij.symm
        | exact hxv hij | exact hxv hij.symm | exact hww hij | exact hww hij.symm
    have hhom : ∀ j k : Fin 4, (cycleGraph 4).Adj j k → F.Adj (f j) (f k) := by
      intro j k hjk
      fin_cases j <;> fin_cases k <;>
        first
        | exact absurd hjk (by decide)
        | (simp only [f]; try simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
           first
           | exact h1 | exact h1.symm | exact h2 | exact h2.symm
           | exact h3 | exact h3.symm | exact h4 | exact h4.symm)
    exact ⟨⟨⟨f, fun {j k} hjk => hhom j k hjk⟩, hinj⟩⟩
  intro P D
  have hP : P.card = (F.neighborFinset u \ D).card := by
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      simp only [P, D, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [D, Finset.mem_sdiff, mem_neighborFinset, Finset.mem_filter, Finset.mem_univ,
        true_and, not_and, not_not]
      exact ⟨hp.1, fun _ => ⟨p.2, hp.2.1, hp.2.2⟩⟩
    · intro p hp q hq hpq
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
      have hav : p.1 ≠ v := by
        intro h
        apply huv
        rw [← h]
        exact hp.1
      have h2 : p.2 = q.2 := huniq p.1 p.2 q.2 hav hp.2.1 hp.2.2 (hpq ▸ hq.2.1) hq.2.2
      exact Prod.ext hpq h2
    · intro a ha
      simp only [D, Finset.mem_sdiff, mem_neighborFinset, Finset.mem_filter, Finset.mem_univ,
        true_and, not_and, not_not] at ha
      have hav : a ≠ v := by
        intro h
        apply huv
        rw [← h]
        exact ha.1
      obtain ⟨y, hay, hyv⟩ := ha.2 hav
      refine ⟨(a, y), ?_, rfl⟩
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨ha.1, hay, hyv⟩
  rw [hP, Finset.card_sdiff_add_card_inter, card_neighborFinset_eq_degree]
