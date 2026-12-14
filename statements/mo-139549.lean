import Mathlib
/-! # Estimate size of graph by taking random walks
https://mathoverflow.net/questions/139549

The walk proceeds from discovery to discovery: it selects a frontier edge
from the cached neighbors of visited vertices, routes through already visited
vertices to that edge, then crosses it. At each discovery, a fair coin decides
whether to stop before the next frontier crossing; an empty frontier forces a
stop. Each discovery at index t contributes 2^t, including the start at t=0.
`Plan` describes a counterfactual no-coin-stops run for any frontier policy,
not a list that must be computed in advance. `law` gives the finite weighted
outcomes, with recursive outputs shifted by one discovery and scaled by two.
-/
namespace OMA.S_mo_139549
variable {V : Type*} [Fintype V] [DecidableEq V]
def Frontier (G : SimpleGraph V) (s : Finset V) (v : V) : Prop := v ∉ s ∧ ∃ u ∈ s, G.Adj u v
def Plan (G : SimpleGraph V) : Finset V → List V → Prop
| s, [] => ∀ v, ¬ Frontier G s v
| s, v::vs => Frontier G s v ∧ Plan G (insert v s) vs
def law {α : Type*} : List α → List (ℚ × ℕ)
| [] => [(1,1)]
| _::vs => (1/2,1) :: (law vs).map (fun (p,n) => (p/2,1+2*n))
theorem main : ∀ (G : SimpleGraph V), G.Connected → ∀ start : V,
 (∃ vs, Plan G {start} vs) ∧ ∀ vs, Plan G {start} vs →
 ((law vs).map Prod.fst).sum = 1 ∧
 ((law vs).map (fun x => x.1 * (x.2 : ℚ))).sum = (Fintype.card V : ℚ) := by sorry
end OMA.S_mo_139549
