import Mathlib
/-! # Finding optimal vertex partitioning of graphs to maximize cohesion and minimize coupling
Source: https://mathoverflow.net/questions/84305

For the literal within- and between-block edge counts (no constraint on block sizes), compute the finest simultaneous optimum by weak connectivity. -/
namespace OMA.S_mo_84305
variable {V : Type} [DecidableEq V] [Fintype V]

def weakGraph (E : Finset (V × V)) := SimpleGraph.fromRel (fun x y => (x,y) ∈ E)
instance (E : Finset (V × V)) : DecidableRel (weakGraph E).Adj := fun a b => inferInstanceAs (Decidable (a ≠ b ∧ ((a,b) ∈ E ∨ (b,a) ∈ E)))

def partition (E : Finset (V × V)) : Setoid V := (weakGraph E).reachableSetoid
instance (E : Finset (V × V)) : DecidableRel (partition E).r := (weakGraph E).instDecidableRelReachable

def inside (E : Finset (V × V)) (P : Setoid V) [DecidableRel P.r] := (E.filter (fun e => P e.1 e.2)).card
def outside (E : Finset (V × V)) (P : Setoid V) [DecidableRel P.r] := (E.filter (fun e => ¬ P e.1 e.2)).card

theorem main : ∀ (E : Finset (V × V)), inside E (partition E) = E.card ∧ outside E (partition E) = 0 ∧ ∀ (P : Setoid V) [DecidableRel P.r], (inside E P = E.card ∧ outside E P = 0) ↔ partition E ≤ P := by sorry
end OMA.S_mo_84305
