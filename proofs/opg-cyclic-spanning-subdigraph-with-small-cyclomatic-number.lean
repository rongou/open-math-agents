import OMAStatements.S_opg_cyclic_spanning_subdigraph_with_small_cyclomatic_number

/-!
The four-vertex counterexample and first merged refutation are due to @PetrouilFan (#26859).
This proof counts one incoming arc at each vertex of an arbitrary spanning subdigraph
with nontrivial strong components. The two Boolean layers can only be crossed upwards.
The refutation concerns the formal statement's component-count version of the cyclomatic number.
-/

open OMA.S_opg_cyclic_spanning_subdigraph_with_small_cyclomatic_number

namespace CyclomaticBound

/-- Each vertex has a predecessor, and different heads give different arcs. -/
theorem card_le_arcs {V : Type} [Fintype V] (H : Digraph V)
    (hn : AllStrongComponentsNontrivial H) : Fintype.card V ≤ numArcs H := by
  classical
  have pred (v : V) : ∃ u, H.Adj u v := by
    obtain ⟨b, hb, _, p⟩ := hn v
    rcases p.cases_tail with he | ⟨u, _, hu⟩
    · exact (hb he.symm).elim
    · exact ⟨u, hu⟩
  choose f hf using pred
  exact Finset.card_le_card_of_injOn (fun v => (f v, v))
    (fun v _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf v⟩)
    (fun _ _ _ _ h => congrArg Prod.snd h)

/-- Two bidirected pairs, with all cross-arcs going from the lower to the upper pair. -/
abbrev V := Bool × Bool

def D : Digraph V := ⟨fun u v => u ≠ v ∧ u.1 ≤ v.1⟩

theorem nontrivial_components : AllStrongComponentsNontrivial D := by
  rintro ⟨a,b⟩
  have h : (a, !b) ≠ (a, b) := by cases b <;> decide +revert
  exact ⟨_, h, .single ⟨h.symm, le_rfl⟩, .single ⟨h, le_rfl⟩⟩

theorem stability_le : stabilityNumber D ≤ 1 := by
  apply csSup_le'
  rintro _ ⟨S, rfl, hS⟩
  exact Finset.card_le_one.mpr fun u hu v hv => by
    by_contra h
    rcases le_total u.1 v.1 with e | e
    · exact hS u hu v hv h ⟨h, e⟩
    · exact hS v hv u hu (Ne.symm h) ⟨Ne.symm h, e⟩

theorem two_components {W : Type} [Fintype W] (H : Digraph W) {lo hi : W}
    (sep : ¬ SameStrongComponent H lo hi) : 2 ≤ numStrongComponents H := by
  classical
  let C (v : W) := Finset.univ.filter (SameStrongComponent H v)
  refine Finset.one_lt_card.mpr ⟨C lo, Finset.mem_image_of_mem C (Finset.mem_univ lo),
    C hi, Finset.mem_image_of_mem C (Finset.mem_univ hi), fun e => sep ?_⟩
  exact (Finset.mem_filter.mp (e.symm ▸ (show hi ∈ C hi from
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl, .refl⟩))).2

end CyclomaticBound

open CyclomaticBound in
theorem OMA.disproof :
    ¬ (type_of% @OMA.S_opg_cyclic_spanning_subdigraph_with_small_cyclomatic_number.main) := by
  intro h
  obtain ⟨H, sub, _, hn, bound⟩ := h V D (fun _ h => h.1 rfl) nontrivial_components
  have arcs := card_le_arcs H hn
  have : 2 ≤ numStrongComponents H := by
    refine two_components H (lo := (false, false)) (hi := (true, false)) fun h => ?_
    have hle := Relation.ReflTransGen.lift (p := (· ≤ ·)) Prod.fst
      (fun u v e => (sub u v e).2) _ _ h.2
    rw [Relation.reflTransGen_eq_self] at hle
    exact (by decide : ¬ true ≤ false) hle
  unfold cyclomaticNumber at bound
  have := stability_le
  omega

