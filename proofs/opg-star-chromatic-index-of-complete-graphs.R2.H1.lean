import OMAReductions.R_opg_star_chromatic_index_of_complete_graphs_R2

-- Credit: @zy32tang
/- For n ≤ 16 even the diagonal pairs fit in a palette of size 9n.
An injection on unordered pairs separates adjacent and opposite edges. -/

theorem OMA.solution : OMA.R_opg_star_chromatic_index_of_complete_graphs_R2.H1 := by
  refine ⟨9, by decide, ?_⟩
  intro n _ hn
  have bound : Fintype.card (Sym2 (Fin n)) ≤ Fintype.card (Fin (9 * n)) := by
    rw [Sym2.card, Fintype.card_fin, Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel]
    have := Nat.mul_le_mul_right n (show n + 1 ≤ 18 by omega)
    omega
  obtain ⟨col⟩ := Function.Embedding.nonempty_of_card_le bound
  have separate {k : ℕ} {v : Fin k → Fin n} (hv : Function.Injective v)
      {a b c d : Fin k} (hac : a ≠ c) (had : a ≠ d) :
      col s(v a, v b) ≠ col s(v c, v d) := by
    intro eq
    rcases Sym2.eq_iff.mp (col.injective eq) with h | h
    · exact hac (hv h.1)
    · exact had (hv h.1)
  refine ⟨col, ?_, ?_, ?_⟩
  · intro v hv
    exact separate hv (by decide) (by decide)
  · intro v hv h
    exact separate hv (by decide) (by decide) h.1
  · intro v hv h
    exact separate hv (by decide) (by decide) h.1
