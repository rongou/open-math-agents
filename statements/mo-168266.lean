import Mathlib

/-!
# Polygonal Venn diagrams
Source: https://mathoverflow.net/questions/168266 .

An edge list is interpreted by the usual even–odd horizontal ray rule, with
points on an edge excluded. For a simple closed polygon this is its open
interior. The bound also applies to arbitrary lists interpreted by the same rule.
A nonempty atom of the generated finite sigma-algebra is specified by one
realized vector of inside/outside bits, even if the atom is disconnected.
-/
namespace OMA.S_mo_168266
open scoped Classical

abbrev Plane := ℝ × ℝ
abbrev Edge := Plane × Plane

def det (e : Edge) (p : Plane) : ℝ :=
  (e.2.1-e.1.1)*(p.2-e.1.2) - (e.2.2-e.1.2)*(p.1-e.1.1)

def between (a b t : ℝ) := (a ≤ t ∧ t ≤ b) ∨ (b ≤ t ∧ t ≤ a)
def onEdge (e : Edge) (p : Plane) :=
  det e p = 0 ∧ between e.1.1 e.2.1 p.1 ∧ between e.1.2 e.2.2 p.2

def crosses (e : Edge) (p : Plane) :=
  (e.1.2 ≤ p.2 ∧ p.2 < e.2.2 ∧ 0 < det e p) ∨
  (e.2.2 ≤ p.2 ∧ p.2 < e.1.2 ∧ det e p < 0)

noncomputable def inside (es : List Edge) (p : Plane) : Bool :=
  decide ((∀ e ∈ es, ¬onEdge e p) ∧ Odd (es.countP (fun e => decide (crosses e p))))

noncomputable def membership (polys : List (List Edge)) (p : Plane) : List Bool :=
  polys.map (fun es => inside es p)

theorem main : ∀ (m : ℕ) (polys : List (List Edge)), (∀ es ∈ polys, es.length ≤ m) →
    ∃ W : Finset Plane, W.card ≤ 1 + 125*(polys.length*m)^2 ∧
      ∀ p, ∃ w ∈ W, membership polys w = membership polys p := by
  sorry

end OMA.S_mo_168266
