import OMAStatements.S_wp_ryser_s_conjecture

/-!
# Ryser's conjecture: split into Kőnig's theorem (`r = 2`) and uniformity `r ≥ 3`

Ryser's conjecture asserts that every finite `r`-partite `r`-uniform hypergraph (`r ≥ 2`) admits a
vertex transversal `T` and a matching `M` satisfying `|T| ≤ (r - 1) |M|`.

* `H1` is the classical `r = 2` special case (Kőnig's theorem for finite bipartite graphs): every
  finite `2`-partite `2`-uniform hypergraph has a transversal `T` and a matching `M` with
  `|T| ≤ |M|`.
* `H2` is the complementary higher-uniformity remainder `r ≥ 3`, which includes Aharoni's theorem
  (`r = 3`) and the open cases `r ≥ 4`.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_wp_ryser_s_conjecture_R3

/-- Kőnig's theorem (`r = 2` case of Ryser's conjecture): every finite `2`-partite `2`-uniform
hypergraph admits a transversal `T` and a matching `M` with `|T| ≤ |M|`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (part : V → Fin 2)
    (H : Finset (Finset V)),
    (∀ e ∈ H, ∀ i : Fin 2, ∃! v, v ∈ e ∧ part v = i) →
      ∃ T : Finset V, (∀ e ∈ H, (e ∩ T).Nonempty) ∧
        ∃ M ⊆ H, (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧ T.card ≤ M.card

/-- Complementary higher-uniformity case (`r ≥ 3`): Ryser's conjecture for finite `r`-partite
`r`-uniform hypergraphs of uniformity at least `3`. -/
def H2 : Prop :=
  ∀ (r : ℕ), 3 ≤ r → ∀ (V : Type) [Fintype V] [DecidableEq V] (part : V → Fin r)
    (H : Finset (Finset V)),
    (∀ e ∈ H, ∀ i : Fin r, ∃! v, v ∈ e ∧ part v = i) →
      ∃ T : Finset V, (∀ e ∈ H, (e ∩ T).Nonempty) ∧
        ∃ M ⊆ H, (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧ T.card ≤ (r - 1) * M.card

theorem main : H1 → H2 → type_of% @OMA.S_wp_ryser_s_conjecture.main := by
  intro h1 h2 r hr
  obtain rfl | hr3 : r = 2 ∨ 3 ≤ r := by omega
  · intro V _ _ part H hH
    obtain ⟨T, hT, M, hMH, hMdisj, hcard⟩ := h1 V part H hH
    exact ⟨T, hT, M, hMH, hMdisj, by simpa using hcard⟩
  · exact h2 r hr3

end OMA.R_wp_ryser_s_conjecture_R3
