import OMAStatements.S_mo_448440

open OMA.S_mo_448440

theorem OMA.solution : type_of% @OMA.S_mo_448440.main := by
  intro G _ _ hbounded H hproper r hfix
  have hstep : IsProperRetract H (⊤ : Subgroup G) :=
    ⟨hproper, r.comp (⊤ : Subgroup G).subtype, hfix⟩
  have extend : ∀ k ∈ retractChainLengths H,
      k + 1 ∈ retractChainLengths (⊤ : Subgroup G) := by
    intro k hk
    obtain ⟨hpos, L, hstart, hnext⟩ := hk
    let M : ℕ → Subgroup G
      | 0 => ⊤
      | i + 1 => L i
    refine ⟨by omega, M, rfl, ?_⟩
    intro i hi
    cases i with
    | zero =>
        change IsProperRetract (L 0) ⊤
        rw [hstart]
        exact hstep
    | succ i =>
        exact hnext i (by omega)
  have hupper : BddAbove (retractChainLengths H) := by
    obtain ⟨b, hb⟩ := hbounded
    refine ⟨b, ?_⟩
    intro k hk
    exact (Nat.le_succ k).trans (hb (extend k hk))
  have hnonempty : (retractChainLengths H).Nonempty := by
    refine ⟨1, le_rfl, fun _ => H, rfl, ?_⟩
    intro i hi
    omega
  have hmax : retractChainLength H ∈ retractChainLengths H :=
    Nat.sSup_mem hnonempty hupper
  exact le_csSup hbounded (extend _ hmax)

