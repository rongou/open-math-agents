import OMAStatements.S_opg_splitting_a_digraph_with_minimum_outdegree_constraints

/-!
Reduction R3 for Alon's problem on splitting a digraph with minimum outdegree constraints.
Credit: @bigdegenenergy

* H1 (provable now, Thomassen's theorem, the case `d = 1` with `f(1) = 3`): every loopless
  finite digraph with minimum outdegree at least 3 splits into two nonempty classes, each
  inducing a subdigraph of minimum outdegree at least 1.
* H2 (open remainder): for every `d ≥ 2` some `f(d)` works.

Combination: case split on `d`. For `d = 0` take `f = 1`: a vertex `v` has an out-neighbour
`w ≠ v` (no loops), so `A = {v}` and its complement are both nonempty and the degree
conditions `0 ≤ _` hold trivially. `d = 1` is H1 with `f = 3`, and `d ≥ 2` is H2.
-/

namespace OMA.R_opg_splitting_a_digraph_with_minimum_outdegree_constraints_R3

/-- Thomassen: `f(1) = 3` works. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V) [DecidableRel D.Adj],
    (∀ v, ¬ D.Adj v v) →
    (∀ v, 3 ≤ (Finset.univ.filter (fun w => D.Adj v w)).card) →
    ∃ A : Finset V, A.Nonempty ∧ Aᶜ.Nonempty ∧
      (∀ v ∈ A, 1 ≤ (A.filter (fun w => D.Adj v w)).card) ∧
      (∀ v ∈ Aᶜ, 1 ≤ (Aᶜ.filter (fun w => D.Adj v w)).card)

/-- The open remainder: every `d ≥ 2`. -/
def H2 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ f : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V) [DecidableRel D.Adj],
    (∀ v, ¬ D.Adj v v) →
    (∀ v, f ≤ (Finset.univ.filter (fun w => D.Adj v w)).card) →
    ∃ A : Finset V, A.Nonempty ∧ Aᶜ.Nonempty ∧
      (∀ v ∈ A, d ≤ (A.filter (fun w => D.Adj v w)).card) ∧
      (∀ v ∈ Aᶜ, d ≤ (Aᶜ.filter (fun w => D.Adj v w)).card)

theorem main : H1 → H2 → type_of% @OMA.S_opg_splitting_a_digraph_with_minimum_outdegree_constraints.main := by
  intro h1 h2 d
  rcases d with _ | _ | d
  · refine ⟨1, ?_⟩
    intro V _ _ hne D _ hl hf
    obtain ⟨v⟩ := hne
    have hpos : 0 < (Finset.univ.filter (fun w => D.Adj v w)).card := hf v
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    have hvw : D.Adj v w := (Finset.mem_filter.mp hw).2
    refine ⟨{v}, Finset.singleton_nonempty v, ⟨w, ?_⟩, fun _ _ => Nat.zero_le _,
      fun _ _ => Nat.zero_le _⟩
    rw [Finset.mem_compl, Finset.mem_singleton]
    intro h
    subst h
    exact hl _ hvw
  · exact ⟨3, h1⟩
  · exact h2 (d + 2) (by omega)

end OMA.R_opg_splitting_a_digraph_with_minimum_outdegree_constraints_R3
