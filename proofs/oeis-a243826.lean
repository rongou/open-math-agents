import OMAStatements.S_oeis_a243826

namespace OMA.P_oeis_a243826

open OMA.S_oeis_a243826

private theorem maximum_one : maximum 1 = 0 := by
  classical
  apply Nat.eq_zero_of_le_zero
  unfold maximum
  apply Finset.sup_le
  intro g hg
  have h := (Finset.mem_filter.mp hg).2
  have ha (p : Fin 1 × Fin 1) : across g p ≠ true := by
    intro hp
    have hw := (h.2.1 p hp).1
    simp [white] at hw
  have hd (p : Fin 1 × Fin 1) : down g p ≠ true := by
    intro hp
    have hw := (h.2.2.1 p hp).1
    simp [white] at hw
  simp [clues, ha, hd]

private def full : Grid 5 := fun _ => true

private theorem linePath {α : Type} {R : α → α → Prop} (f : Fin 5 → α)
    (step : ∀ i j : Fin 5, i.val + 1 = j.val → R (f i) (f j)) (i : Fin 5) :
    Relation.ReflTransGen R (f 0) (f i) := by
  obtain ⟨i, hi⟩ := i
  induction i with
  | zero => exact .refl
  | succ i ih =>
    exact (ih (by omega)).tail (step ⟨i, by omega⟩ ⟨i + 1, hi⟩ rfl)

private theorem full_legal : legal full := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  let : Std.Symm (adjacent full) := ⟨fun _ _ h => by
    rcases h with ⟨hp, hq, ⟨hr, hc⟩ | ⟨hc, hr⟩⟩
    · exact ⟨hq, hp, Or.inl ⟨hr.symm, hc.symm⟩⟩
    · exact ⟨hq, hp, Or.inr ⟨hc.symm, hr.symm⟩⟩⟩
  have toCell (p : Fin 5 × Fin 5) :
      Relation.ReflTransGen (adjacent full) (0, 0) p := by
    have vertical := linePath (R := adjacent full) (fun i => (i, 0))
      (fun _ _ h => ⟨rfl, rfl, Or.inr ⟨rfl, Or.inl h⟩⟩) p.1
    have horizontal := linePath (R := adjacent full) (fun j => (p.1, j))
      (fun _ _ h => ⟨rfl, rfl, Or.inl ⟨rfl, Or.inl h⟩⟩) p.2
    exact vertical.trans horizontal
  intro p q _ _
  exact (Std.Symm.symm _ _ (toCell p)).trans (toCell q)

private theorem ten_le_maximum_five : 10 ≤ maximum 5 := by
  classical
  have hcount : clues full = 10 := by decide
  rw [← hcount]
  unfold maximum
  exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, full_legal⟩)

end OMA.P_oeis_a243826

open OMA.S_oeis_a243826 OMA.P_oeis_a243826 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a243826.main) := by
  intro h
  have hfive := h.1 5 (by decide) (by decide) (by decide) (by decide)
  change maximum 5 = maximum 1 + 8 - 0 at hfive
  rw [maximum_one] at hfive
  have hl := ten_le_maximum_five
  omega
