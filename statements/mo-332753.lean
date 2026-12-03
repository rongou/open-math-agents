import Mathlib

/-!
# Automorphism groups of graphs with three vertices
For the graph-automorphism questions, this treats all simple undirected
graphs on three labeled vertices. Every automorphism group has order 2
or 6, and exactly four distinct subgroups of S₃ occur. The three Boolean
parameters independently encode the three possible edges.
Source: https://mathoverflow.net/questions/332753
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_332753

def adj (b c d : Bool) (i j : Fin 3) : Bool :=
  match i.val,j.val with
  | 0,1 => b | 1,0 => b | 0,2 => c | 2,0 => c | 1,2 => d | 2,1 => d | _,_ => false

def aut (b c d : Bool) : Finset (Equiv.Perm (Fin 3)) :=
  Finset.univ.filter (fun p => ∀ i j, adj b c d (p i) (p j) = adj b c d i j)

theorem main :
    (∀ b c d, (aut b c d).card = 2 ∨ (aut b c d).card = 6) ∧
    ((Finset.univ : Finset (Bool × Bool × Bool)).image
      (fun p => aut p.1 p.2.1 p.2.2)).card = 4 := by sorry
end OMA.S_mo_332753