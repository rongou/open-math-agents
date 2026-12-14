import OMAStatements.S_mo_111420

/- The k-bond answer to MathOverflow 111420: two vertices joined by three parallel edges. Both
endpoints always have equal valence, so every edge is positive under every ordering. -/


open OMA.S_mo_111420

/-- Three parallel edges between the vertices `0` and `1`. -/
def bond : Fin 3 → Fin 2 × Fin 2 := fun _ => (0, 1)

theorem bond_positive (σ : Equiv.Perm (Fin 3)) (e : Fin 3) : Positive bond σ e := by
  simp [Positive, deg, inc, bond]

theorem bond_balanced (σ : Equiv.Perm (Fin 3)) : Balanced bond σ := by
  intro L x f _ _
  simp [bond_positive]

theorem bond_connected : IsConnected bond := by
  have hadj : (SimpleGraph.fromRel fun a b => ∃ e, bond e = (a, b)).Adj 0 1 := by
    rw [SimpleGraph.fromRel_adj]
    exact ⟨by decide, Or.inl ⟨0, rfl⟩⟩
  refine SimpleGraph.Connected.mk (fun a b => ?_)
  fin_cases a <;> fin_cases b
  · exact SimpleGraph.Reachable.refl _
  · exact hadj.reachable
  · exact hadj.symm.reachable
  · exact SimpleGraph.Reachable.refl _

theorem bond_not_polygon : ¬ IsPolygon bond := by
  rintro ⟨_, φ, _, _⟩
  simpa using Fintype.card_congr φ


theorem OMA.solution : type_of% @OMA.S_mo_111420.main :=
  ⟨2, 3, bond, bond_connected,
    bond_not_polygon,
    fun σ τ => ⟨fun _ => bond_balanced τ,
      fun _ => bond_balanced σ⟩⟩

