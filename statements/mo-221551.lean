import Mathlib
/-! # A group acting acylindrically on a fine hyperbolic graph with infinite edge stabilizers
Source: https://mathoverflow.net/questions/221551

An explicit example: the complete three-vertex graph, acted on by
`Multiplicative ℤ × Perm (Fin 3)`. Hyperbolicity is expressed by the
four-point inequality for the graph distance. Fineness counts based simple
circuits of each length containing an edge. Cocompactness is finite vertex
and edge orbit representatives. Subgraphs in the minimality condition are
arbitrary (not necessarily induced) nonempty connected subgraphs.
-/
namespace OMA.S_mo_221551
abbrev V := Fin 3
abbrev G := Multiplicative ℤ × Equiv.Perm V
abbrev Γ : SimpleGraph V := ⊤
def act (g : G) (v : V) : V := g.2 v

def Fine : Prop := ∀ (a b u : V) (n : ℕ), Γ.Adj a b →
  Set.Finite {p : Γ.Walk u u | p.IsCycle ∧ p.length = n ∧ s(a,b) ∈ p.edges}
def Hyperbolic : Prop := ∃ δ : ℕ, ∀ a b c d : V,
  Γ.dist a c + Γ.dist b d ≤
    max (Γ.dist a b + Γ.dist c d) (Γ.dist a d + Γ.dist b c) + 2 * δ
def Cocompact : Prop :=
  (∃ R : Finset V, ∀ v : V, ∃ u ∈ R, ∃ g : G, act g u = v) ∧
  (∃ R : Finset (V × V), (∀ e ∈ R, Γ.Adj e.1 e.2) ∧
    ∀ u v, Γ.Adj u v → ∃ e ∈ R, ∃ g : G, act g e.1 = u ∧ act g e.2 = v)
def Minimal : Prop := ∀ H : Γ.Subgraph, H.Connected →
  (∀ g v, v ∈ H.verts → act g v ∈ H.verts) →
  (∀ g u v, H.Adj u v → H.Adj (act g u) (act g v)) → H = ⊤
def Acylindrical : Prop := ∃ k : ℕ, ∀ (u v : V) (p : Γ.Walk u v),
  p.length = k → p.length = Γ.dist u v →
  Set.Finite {g : G | ∀ w ∈ p.support, act g w = w}

theorem main :
  (∀ v, act 1 v = v) ∧
  (∀ g h v, act (g * h) v = act g (act h v)) ∧
  (∀ g u v, Γ.Adj (act g u) (act g v) ↔ Γ.Adj u v) ∧
  Γ.Connected ∧ Fine ∧ Hyperbolic ∧ Cocompact ∧
  ¬ Γ.IsTree ∧
  (∃ u v, Γ.Adj u v ∧ Set.Infinite {g : G | act g u = u ∧ act g v = v}) ∧
  Minimal ∧ Acylindrical := by sorry
end OMA.S_mo_221551
