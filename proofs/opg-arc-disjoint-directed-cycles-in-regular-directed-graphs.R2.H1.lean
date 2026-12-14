import OMAReductions.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R2

theorem OMA.solution : OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R2.H1 := by
  intro V _ _ _ G _ k hk loop out _
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with h | h
  · subst h
    have e : (0 + 1).choose 2 = 0 := rfl
    exact ⟨fun _ => 0, fun _ => Fin.elim0, fun j => absurd j.isLt (by omega),
      fun i => absurd i.isLt (by omega)⟩
  subst h
  have e : (1 + 1).choose 2 = 1 := rfl
  have nx : ∀ v, ∃ w, G.Adj v w := by
    intro v
    obtain ⟨w, hw⟩ := Finset.card_eq_one.1 (out v)
    have : w ∈ Finset.univ.filter (fun w => G.Adj v w) := by rw [hw]; exact Finset.mem_singleton_self _
    exact ⟨w, (Finset.mem_filter.1 this).2⟩
  choose f hf using nx
  obtain ⟨v0⟩ := (inferInstance : Nonempty V)
  obtain ⟨x, hx⟩ : ∃ x, x ∈ Function.periodicPts f := by
    obtain ⟨a, b, hab, h⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => f^[n] v0)
    have key : ∀ a b : ℕ, a < b → f^[a] v0 = f^[b] v0 → ∃ x, x ∈ Function.periodicPts f := by
      intro a b c h
      refine ⟨f^[a] v0, b - a, by omega, ?_⟩
      show f^[b - a] (f^[a] v0) = f^[a] v0
      rw [← Function.iterate_add_apply, show b - a + a = b by omega, ← h]
    rcases lt_or_gt_of_ne hab with c | c
    · exact key a b c h
    · exact key b a c h.symm
  have pos : 0 < Function.minimalPeriod f x := Function.minimalPeriod_pos_of_mem_periodicPts hx
  have two : 2 ≤ Function.minimalPeriod f x := by
    by_contra c
    have h1 : Function.minimalPeriod f x = 1 := by omega
    have h2 : f x = x := Function.minimalPeriod_eq_one_iff_isFixedPt.1 h1
    have h3 := hf x
    rw [h2] at h3
    exact loop x h3
  have cy : ∃ m, ∃ c : Fin m → V,
      OMA.S_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs.IsDirectedCycle G c := by
    refine ⟨Function.minimalPeriod f x, fun i => f^[i.val] x, two, ?_, ?_⟩
    · intro i j h
      exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod i.isLt j.isLt h)
    · intro i
      have : f^[(finRotate (Function.minimalPeriod f x) i).val] x = f (f^[i.val] x) := by
        rw [← Function.iterate_succ_apply' f]
        obtain ⟨n, hn⟩ : ∃ n, Function.minimalPeriod f x = n + 1 :=
          ⟨Function.minimalPeriod f x - 1, by omega⟩
        have val : (finRotate (Function.minimalPeriod f x) i).val
            = (i.val + 1) % Function.minimalPeriod f x := by
          have aux : ∀ (m : ℕ), m = n + 1 → ∀ j : Fin m, (finRotate m j).val = (j.val + 1) % m := by
            intro m hm j
            subst hm
            rw [finRotate_succ_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
          exact aux _ hn i
        rw [val, Function.iterate_mod_minimalPeriod_eq]
      show G.Adj (f^[i.val] x) (f^[(finRotate (Function.minimalPeriod f x) i).val] x)
      rw [this]
      exact hf _
  obtain ⟨m, c, hc⟩ := cy
  refine ⟨fun _ => m, fun _ => c, fun _ => hc, fun i j h => ?_⟩
  exact absurd (Fin.ext (by have := i.isLt; have := j.isLt; omega) : i = j) h
