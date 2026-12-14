import OMAStatements.S_wp_lovasz_conjecture_on_hamiltonian_paths_in_symmetric_graphs

/-!
# Lovász conjecture: reduction to the abelian Cayley graph case plus remainder

Credit: @bigdegenenergy

H1 (classical, provable now): a finite connected graph on which some commutative group
structure on its vertex set acts by translations as automorphisms (i.e. a connected Cayley
graph of a finite abelian group, with connection set `{s | G.Adj 0 s}`) has a Hamiltonian path.
This is the known theorem that connected Cayley graphs of finite abelian groups are Hamiltonian.

H2 (open remainder): every finite connected vertex-transitive graph that admits no such
abelian translation structure has a Hamiltonian path.

`main` follows by case split on whether such an abelian group structure exists.
-/

namespace OMA.R_wp_lovasz_conjecture_on_hamiltonian_paths_in_symmetric_graphs_R2

/-- Connected Cayley graphs of finite abelian groups have Hamiltonian paths. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Preconnected → Nonempty V →
    (∃ _ : AddCommGroup V, ∀ a v w : V, G.Adj v w → G.Adj (v + a) (w + a)) →
      ∃ (a b : V) (p : G.Walk a b), p.IsHamiltonian

/-- Open remainder: connected vertex-transitive graphs that are not abelian Cayley graphs. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Preconnected → Nonempty V → (∀ v w : V, ∃ e : G ≃g G, e v = w) →
    ¬ (∃ _ : AddCommGroup V, ∀ a v w : V, G.Adj v w → G.Adj (v + a) (w + a)) →
      ∃ (a b : V) (p : G.Walk a b), p.IsHamiltonian

theorem main : H1 → H2 →
    type_of% @OMA.S_wp_lovasz_conjecture_on_hamiltonian_paths_in_symmetric_graphs.main := by
  intro h1 h2 V _ _ G hc hn hvt
  by_cases hab : ∃ _ : AddCommGroup V, ∀ a v w : V, G.Adj v w → G.Adj (v + a) (w + a)
  · exact h1 G hc hn hab
  · exact h2 G hc hn hvt hab

end OMA.R_wp_lovasz_conjecture_on_hamiltonian_paths_in_symmetric_graphs_R2
