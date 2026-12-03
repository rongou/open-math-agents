import Mathlib
/-! How do humans 4-colour? https://mathoverflow.net/questions/485133

Repeatedly remove a cage touching at most three remaining cages. The algorithm finds its own order on every 3-degenerate cage graph. -/
namespace OMA.S_mo_485133
variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

def easy (s : Finset (Fin n)) := s.filter fun v => (s.filter (G.Adj v)).card ≤ 3

def paint : ℕ → Finset (Fin n) → Fin n → Fin 4
  | 0, _ => fun _ => 0
  | k+1, s => if h : (easy G s).Nonempty then
      let a := (easy G s).min' h
      let c := paint k (s.erase a)
      let f := Finset.univ \ (s.filter (G.Adj a)).image c
      Function.update c a (if hh : f.Nonempty then f.min' hh else 0)
    else fun _ => 0

theorem main : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (∀ s : Finset (Fin n), s.Nonempty → ∃ v ∈ s, (s.filter (G.Adj v)).card ≤ 3) →
    ∀ u v, G.Adj u v → paint G n Finset.univ u ≠ paint G n Finset.univ v := by sorry
end OMA.S_mo_485133
