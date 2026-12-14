import OMAReductions.R_Erdos60_erdos_60_variants_two_copies_R1_H1_R2

-- Step Erdos60.erdos_60.variants.two_copies.R1.H1.R2.H2: hypothesis H2 of reduction Erdos60.erdos_60.variants.two_copies.R1.H1.R2
-- Credit: @MatEE404
-- H2 := in a four-cycle-free graph, |D(v)| + 1 + sum over neighbours w of v of (deg w - 1) = n.
-- Proof: a vertex x other than v has at most one common neighbour with v (two would give a
-- four-cycle x w v w'). So the sets N(w) minus v, for w adjacent to v, are pairwise disjoint,
-- their union is the set E of vertices other than v with a two-step walk to v, and each has
-- deg w - 1 elements. D(v) and E partition the n - 1 vertices other than v.

open SimpleGraph Finset

theorem OMA.solution : OMA.R_Erdos60_erdos_60_variants_two_copies_R1_H1_R2.H2 := by
  intro n F _ hfree v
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
  intro D
  set E : Finset (Fin n) :=
    Finset.univ.filter fun x : Fin n => x ≠ v ∧ ∃ y, F.Adj x y ∧ F.Adj y v with hE
  have hDE : D.card + E.card = n - 1 := by
    have hdisj : Disjoint D E := by
      rw [Finset.disjoint_left]
      intro x hxD hxE
      simp only [D, E, Finset.mem_filter, Finset.mem_univ, true_and] at hxD hxE
      exact hxD.2 hxE.2
    have hunion : D ∪ E = Finset.univ.erase v := by
      ext x
      simp only [D, E, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, and_true]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
  have hEsum : E.card = ∑ w ∈ F.neighborFinset v, (F.degree w - 1) := by
    have hbu : E = (F.neighborFinset v).biUnion fun w => (F.neighborFinset w).erase v := by
      ext x
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        mem_neighborFinset, Finset.mem_erase]
      constructor
      · rintro ⟨hxv, y, hxy, hyv⟩
        exact ⟨y, hyv.symm, hxv, hxy.symm⟩
      · rintro ⟨y, hvy, hxv, hyx⟩
        exact ⟨hxv, y, hyx.symm, hvy.symm⟩
    rw [hbu, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun w hw => ?_
      rw [mem_neighborFinset] at hw
      rw [Finset.card_erase_of_mem ((mem_neighborFinset _ _ _).2 hw.symm), card_neighborFinset_eq_degree]
    · intro w hw w' hw' hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx hx'
      rw [Finset.mem_erase, mem_neighborFinset] at hx hx'
      rw [Finset.mem_coe, mem_neighborFinset] at hw hw'
      exact hne (huniq x w w' hx.1 hx.2.symm hw.symm hx'.2.symm hw'.symm)
  have hn : 1 ≤ n := by
    have := v.isLt
    omega
  rw [← hEsum]
  omega
