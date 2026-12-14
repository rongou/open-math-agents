import OMAStatements.S_mo_420992

/-!
# Reduction R1 for mo-420992 (finite minimal nonsolvable groups)

Credit: @bigdegenenergy (reduction design); Leyli Jafari (MathOverflow question);
John G. Thompson (classification of minimal simple groups).

H1 (Frattini reduction, provable now): a finite group `G` is minimal nonsolvable iff
`G ⧸ Φ(G)` is a simple group that is minimal nonsolvable.
* (→) `Φ(G)` is nilpotent, hence solvable, so `G ⧸ Φ(G)` is nonsolvable; proper subgroups of
  the quotient lift to proper subgroups of `G`. If `N` is a normal subgroup of `G` with
  `N ≠ G`, `N` is solvable; if `N` were not inside `Φ(G)`, some maximal `M` has `N M = G`,
  so `G ⧸ N ≅ M ⧸ (M ⊓ N)` is solvable and `G` would be solvable. Hence every proper normal
  subgroup lies in `Φ(G)`, i.e. `G ⧸ Φ(G)` is simple.
* (←) `G` is nonsolvable since its quotient is; for `H < G`, `H Φ(G) < G` (Frattini
  non-generator property), so the image of `H` is solvable and `H ⊓ Φ(G)` is solvable.

H2 (open remainder, Thompson's N-group work): a finite group is simple and minimal
nonsolvable (a minimal simple group) iff it is of Thompson type. The simplicity
assumption is necessary: `SL(2,5)` is minimal nonsolvable but is not simple.

Combination: rewrite with H1, then apply H2 to `G ⧸ Φ(G)`.
-/

namespace OMA.R_mo_420992_R1

def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G],
    OMA.S_mo_420992.MinimalNonsolvable G ↔
      (IsSimpleGroup (G ⧸ frattini G) ∧ OMA.S_mo_420992.MinimalNonsolvable (G ⧸ frattini G))

def H2 : Prop :=
  ∀ (Q : Type) [Group Q] [Finite Q],
    (IsSimpleGroup Q ∧ OMA.S_mo_420992.MinimalNonsolvable Q) ↔ OMA.S_mo_420992.IsThompsonType Q

theorem main : H1 → H2 → type_of% @OMA.S_mo_420992.main := by
  intro h1 h2 G _ _
  rw [h1 G]
  exact h2 (G ⧸ frattini G)

end OMA.R_mo_420992_R1
