import Mathlib

/-!
Source: https://mathoverflow.net/questions/444666

The general-position noncrossing Hamiltonian path problem is at least as
hard as the Hamiltonian path problem on finite induced grid graphs, which
Itai, Papadimitriou and Szwarcfiter proved NP-complete even without fixed
endpoints (Hamilton Paths in Grid Graphs, Corollary 1). Here is an explicit
polynomial-time reduction on binary integer coordinates. Scale the grid by
D = (n+1)^3 and add (i,i²) to vertex i. This adds only logarithmically many
coordinate bits, keeps the original edge list, and preserves every possible
Hamiltonian vertex order.

General position uses the signed double area of each triple. A path order
lists each vertex exactly once; consecutive list entries must be edges.
Noncrossing means its vertex-disjoint edges have disjoint closed straight
segments. General position rules out overlapping edges incident at a vertex.
A MathOverflow comment pointed to Eppstein's enumeration paper.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_444666

abbrev Point := ℤ × ℤ

def gridEdge (a b : Point) : Prop :=
  (a.1 = b.1 ∧ (a.2+1 = b.2 ∨ b.2+1 = a.2)) ∨
  (a.2 = b.2 ∧ (a.1+1 = b.1 ∨ b.1+1 = a.1))

def scale (n : ℕ) : ℤ := ((n:ℤ)+1)^3

def draw {n : ℕ} (p : Fin n → Point) (i : Fin n) : Point :=
  (scale n * (p i).1 + i.val, scale n * (p i).2 + (i.val:ℤ)^2)

def area (a b c : Point) : ℤ :=
  (b.1-a.1)*(c.2-a.2) - (c.1-a.1)*(b.2-a.2)

noncomputable def plane (p : Point) : ℝ × ℝ := ((p.1:ℝ),(p.2:ℝ))

def pathOrder {n : ℕ} (edges : Fin n → Fin n → Prop) (o : List (Fin n)) : Prop :=
  o.Nodup ∧ (∀ i, i ∈ o) ∧ ∀ e ∈ o.zip o.tail, edges e.1 e.2

def separate {α : Type*} (e f : α × α) : Prop :=
  e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2

def noncrossing {n : ℕ} (p : Fin n → Point) (o : List (Fin n)) : Prop :=
  ∀ e ∈ o.zip o.tail, ∀ f ∈ o.zip o.tail, separate e f →
    Disjoint (segment ℝ (plane (p e.1)) (plane (p e.2)))
      (segment ℝ (plane (p f.1)) (plane (p f.2)))

theorem main : ∀ (n : ℕ) (p : Fin n → Point), Function.Injective p →
    Function.Injective (draw p) ∧
    (∀ i j k : Fin n, i < j → j < k → area (draw p i) (draw p j) (draw p k) ≠ 0) ∧
    ∀ o : List (Fin n), pathOrder (fun i j => gridEdge (p i) (p j)) o ↔
      pathOrder (fun i j => gridEdge (p i) (p j)) o ∧ noncrossing (draw p) o := by
  sorry

end OMA.S_mo_444666

