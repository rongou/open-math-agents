import OMAReductions.R_Erdos1029_erdos_1029_R1_H2_R3

-- Step Erdos1029.erdos_1029.R1.H2.R3.H1: hypothesis H1 of reduction Erdos1029.erdos_1029.R1.H2.R3
-- Greedy derandomisation: induct on the number of uncoloured edges, always taking the branch where Φ stays below c.

open SimpleGraph

theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R1_H2_R3.H1 := by
  intro N E Φ c h0 hstep
  have key : ∀ n : ℕ, ∀ R B : Finset (Fin N × Fin N), R ⊆ E → B ⊆ E → Disjoint R B →
      (E \ (R ∪ B)).card = n → Φ R B < c → ∃ R', R' ⊆ E ∧ Φ R' (E \ R') < c := by
    intro n
    induction n with
    | zero =>
      intro R B hR hB hd hn hc
      refine ⟨R, hR, ?_⟩
      have hEq : E \ R = B := by
        have eq : E = R ∪ B := Finset.Subset.antisymm
          (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hn))
          (Finset.union_subset hR hB)
        rw [eq, Finset.union_sdiff_cancel_left hd]
      rw [hEq]; exact hc
    | succ n ih =>
      intro R B hR hB hd hn hc
      have hne : R ∪ B ≠ E := by
        intro h
        rw [h, Finset.sdiff_self, Finset.card_empty] at hn
        omega
      obtain ⟨e, he, hmin⟩ := hstep R B hR hB hd hne
      have heE : e ∈ E := (Finset.mem_sdiff.mp he).1
      have heRB : e ∉ R ∪ B := (Finset.mem_sdiff.mp he).2
      have heR : e ∉ R := fun h => heRB (Finset.mem_union_left _ h)
      have heB : e ∉ B := fun h => heRB (Finset.mem_union_right _ h)
      have hlt : min (Φ (insert e R) B) (Φ R (insert e B)) < c := lt_of_le_of_lt hmin hc
      rcases min_lt_iff.mp hlt with h | h
      · apply ih (insert e R) B (Finset.insert_subset heE hR) hB
          (Finset.disjoint_insert_left.mpr ⟨heB, hd⟩) _ h
        have : E \ (R ∪ B) = insert e (E \ (insert e R ∪ B)) := by
          ext x; by_cases hx : x = e <;> simp [hx, heE, heR, heB]
        rw [this, Finset.card_insert_of_notMem (by simp)] at hn
        omega
      · apply ih R (insert e B) hR (Finset.insert_subset heE hB)
          (Finset.disjoint_insert_right.mpr ⟨heR, hd⟩) _ h
        have : E \ (R ∪ B) = insert e (E \ (R ∪ insert e B)) := by
          ext x; by_cases hx : x = e <;> simp [hx, heE, heR, heB]
        rw [this, Finset.card_insert_of_notMem (by simp)] at hn
        omega
  exact key _ ∅ ∅ (Finset.empty_subset _) (Finset.empty_subset _) (Finset.disjoint_empty_left _)
    rfl h0
