import OMAStatements.S_opg_3_edge_coloring_conjecture

/-!
# Reduction R2 of the 3-Edge-Coloring Conjecture: Hamiltonian vs Non-Hamiltonian Cubic Multigraphs

Credit: @bigdegenenergy

We reduce the 4-flow form of the 3-Edge-Coloring Conjecture by first proving two structural
invariants of any finite cubic multigraph on more than two vertices admitting a nowhere-zero 4-flow:
1. By the cubic handshaking identity `3 * |V| = 2 * |E|`, `|V|` is even and at least `4`.
2. By flow conservation at any vertex of degree `3`, no edge can be a loop (`src e ≠ tgt e`),
   because a loop contributes `2` to vertex degree and cancels out of vertex net flow, forcing the
   single remaining incident edge to carry flow `0`.

Splitting on whether `(underlying src tgt).IsHamiltonian` holds then decomposes the conjecture into:
- `H1`: the classical Hamiltonian special case — every finite loopless Hamiltonian cubic multigraph
  on an even number `≥ 4` of vertices has an edge whose deletion admits a nowhere-zero 4-flow.
- `H2`: the complementary open remainder — connected loopless non-Hamiltonian cubic multigraphs on
  an even number `≥ 4` of vertices admitting a nowhere-zero 4-flow.
-/

namespace OMA.R_opg_3_edge_coloring_conjecture_R2

open OMA.S_opg_3_edge_coloring_conjecture

/-- Hamiltonian case: every finite loopless cubic multigraph on an even number `≥ 4` of vertices
whose underlying simple graph is Hamiltonian has an edge `e` such that `G - e` admits a
nowhere-zero 4-flow. -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V),
    (underlying src tgt).IsHamiltonian → 4 ≤ Fintype.card V → Even (Fintype.card V) →
    (∀ e : E, src e ≠ tgt e) →
    (∀ v : V, (Finset.univ.filter fun e => src e = v).card +
      (Finset.univ.filter fun e => tgt e = v).card = 3) →
      ∃ e : E, ∃ f : E → ℤ, f e = 0 ∧ (∀ d, d ≠ e → 0 < |f d| ∧ |f d| < 4) ∧
        IsConservative src tgt f

/-- Open remainder: every finite connected loopless non-Hamiltonian cubic multigraph on an even
number `≥ 4` of vertices admitting a nowhere-zero 4-flow has an edge `e` such that `G - e` admits
a nowhere-zero 4-flow. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V),
    (underlying src tgt).Connected → ¬ (underlying src tgt).IsHamiltonian →
    4 ≤ Fintype.card V → Even (Fintype.card V) →
    (∀ e : E, src e ≠ tgt e) →
    (∀ v : V, (Finset.univ.filter fun e => src e = v).card +
      (Finset.univ.filter fun e => tgt e = v).card = 3) →
    (∃ f : E → ℤ, (∀ d, 0 < |f d| ∧ |f d| < 4) ∧ IsConservative src tgt f) →
      ∃ e : E, ∃ f : E → ℤ, f e = 0 ∧ (∀ d, d ≠ e → 0 < |f d| ∧ |f d| < 4) ∧
        IsConservative src tgt f

/-- Handshaking in a finite cubic multigraph with `|V| > 2` forces `|V|` to be even and `≥ 4`. -/
lemma card_four_and_even_of_cubic {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V) (hcard : 2 < Fintype.card V)
    (hdeg : ∀ v : V, (Finset.univ.filter fun e => src e = v).card +
      (Finset.univ.filter fun e => tgt e = v).card = 3) :
    4 ≤ Fintype.card V ∧ Even (Fintype.card V) := by
  have hshake : Fintype.card V * 3 = 2 * Fintype.card E := by
    calc
      Fintype.card V * 3
        = ∑ _v : V, 3 := by simp
      _ = ∑ v : V, ((Finset.univ.filter fun e => src e = v).card +
            (Finset.univ.filter fun e => tgt e = v).card) := by
          refine Finset.sum_congr rfl fun v _ => (hdeg v).symm
      _ = (∑ v : V, (Finset.univ.filter fun e => src e = v).card) +
            (∑ v : V, (Finset.univ.filter fun e => tgt e = v).card) :=
          Finset.sum_add_distrib
      _ = (Finset.univ : Finset E).card + (Finset.univ : Finset E).card := by
          rw [← Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _),
            ← Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)]
      _ = 2 * Fintype.card E := by simp [two_mul]
  refine ⟨by omega, ⟨Fintype.card V / 2, by omega⟩⟩

/-- Any finite cubic multigraph admitting a nowhere-zero 4-flow is loopless. -/
lemma loopless_of_cubic_and_flow {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V)
    (hdeg : ∀ v : V, (Finset.univ.filter fun e => src e = v).card +
      (Finset.univ.filter fun e => tgt e = v).card = 3)
    (hflow : ∃ f : E → ℤ, (∀ d, 0 < |f d| ∧ |f d| < 4) ∧ IsConservative src tgt f) :
    ∀ e : E, src e ≠ tgt e := by
  classical
  rcases hflow with ⟨f, hnz, hcons⟩
  intro e₀ hloop
  set v : V := tgt e₀
  set S : Finset E := Finset.univ.filter fun e => src e = v
  set T : Finset E := Finset.univ.filter fun e => tgt e = v
  have heS : e₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hloop⟩
  have heT : e₀ ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hScard : (S.erase e₀).card + 1 = S.card := Finset.card_erase_add_one heS
  have hTcard : (T.erase e₀).card + 1 = T.card := Finset.card_erase_add_one heT
  have hdegv : S.card + T.card = 3 := hdeg v
  have herase_card : (S.erase e₀).card + (T.erase e₀).card = 1 := by omega
  have hsumT : (∑ e ∈ T.erase e₀, f e) + f e₀ = ∑ e ∈ T, f e :=
    Finset.sum_erase_add T f heT
  have hsumS : (∑ e ∈ S.erase e₀, f e) + f e₀ = ∑ e ∈ S, f e :=
    Finset.sum_erase_add S f heS
  have hbal : ∑ e ∈ T.erase e₀, f e = ∑ e ∈ S.erase e₀, f e := by
    have hcv : ∑ e ∈ T, f e = ∑ e ∈ S, f e := hcons v
    linarith
  have hcases : ((S.erase e₀).card = 1 ∧ (T.erase e₀).card = 0) ∨
      ((S.erase e₀).card = 0 ∧ (T.erase e₀).card = 1) := by omega
  rcases hcases with ⟨hS1, hT0⟩ | ⟨hS0, hT1⟩
  · obtain ⟨e₁, he₁⟩ := Finset.card_eq_one.mp hS1
    have hTe : T.erase e₀ = ∅ := Finset.card_eq_zero.mp hT0
    rw [hTe, he₁, Finset.sum_empty, Finset.sum_singleton] at hbal
    have hpos := (hnz e₁).1
    rw [← hbal, abs_zero] at hpos
    exact lt_irrefl 0 hpos
  · obtain ⟨e₁, he₁⟩ := Finset.card_eq_one.mp hT1
    have hSe : S.erase e₀ = ∅ := Finset.card_eq_zero.mp hS0
    rw [hSe, he₁, Finset.sum_empty, Finset.sum_singleton] at hbal
    have hpos := (hnz e₁).1
    rw [hbal, abs_zero] at hpos
    exact lt_irrefl 0 hpos

theorem main : H1 → H2 → type_of% @OMA.S_opg_3_edge_coloring_conjecture.main := by
  intro h1 h2 V E _ _ _ src tgt hconn hcard hdeg hflow
  obtain ⟨hfour, heven⟩ := card_four_and_even_of_cubic src tgt hcard hdeg
  have hloopless : ∀ e : E, src e ≠ tgt e := loopless_of_cubic_and_flow src tgt hdeg hflow
  by_cases hham : (underlying src tgt).IsHamiltonian
  · exact h1 V E src tgt hham hfour heven hloopless hdeg
  · exact h2 V E src tgt hconn hham hfour heven hloopless hdeg hflow

end OMA.R_opg_3_edge_coloring_conjecture_R2
