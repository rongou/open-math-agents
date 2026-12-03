import Mathlib

/-!
# Cancellation-free Schur expansions in degree three

Source: https://mathoverflow.net/questions/353150
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

We check the three degree-three rows in three variables. Border strip
removal keeps a partition diagram and removes a connected set of the
specified size. With at most three cells in a diagram, a removed strip
cannot contain a two-by-two block, and any two cells of a connected
strip are joined by a walk of length at most two.
-/

namespace OMA.S_mo_353150

abbrev Cell := Fin 3 × Fin 3
abbrev Diagram := Finset Cell

def allowed (d strip : Diagram) (k : ℕ) : Bool :=
  decide (strip.card = k ∧
    (∀ p ∈ strip, ∀ q ∈ strip, ∃ r ∈ strip,
      |(p.1.val:ℤ)-r.1.val|+|(p.2.val:ℤ)-r.2.val| ≤ 1 ∧
      |(r.1.val:ℤ)-q.1.val|+|(r.2.val:ℤ)-q.2.val| ≤ 1) ∧
    (∀ p ∈ d \ strip, ∀ q : Cell, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ d \ strip))

def tableaux : List ℕ → Diagram → ℕ
  | [], d => if d = ∅ then 1 else 0
  | k::ks, d =>
    ∑ strip ∈ d.powerset.filter (fun s => allowed d s k), tableaux ks (d \ strip)

def row : Diagram := {(0,0),(0,1),(0,2)}
def hook : Diagram := {(0,0),(0,1),(1,0)}
def column : Diagram := {(0,0),(1,0),(2,0)}

def expand (d : Diagram) (x y z : ℤ) : ℤ :=
  (tableaux [3] d:ℤ)*(x^3+y^3+z^3) +
  (tableaux [1,2] d:ℤ)*(x^2+y^2+z^2)*(x+y+z) +
  (tableaux [1,1,1] d:ℤ)*(x+y+z)^3

def schur3 (x y z : ℤ) : ℤ :=
  x^3+y^3+z^3+x^2*y+x^2*z+y^2*x+y^2*z+z^2*x+z^2*y+x*y*z

def schur21 (x y z : ℤ) : ℤ :=
  x^2*y+x^2*z+y^2*x+y^2*z+z^2*x+z^2*y+2*x*y*z

theorem main : ∀ (x y z : ℤ),
    expand row x y z = 3*schur3 x y z+schur21 x y z+x*y*z ∧
    expand hook x y z = 5*schur3 x y z+3*schur21 x y z+x*y*z ∧
    expand column x y z = 3*schur3 x y z+schur21 x y z+x*y*z := by
  sorry

end OMA.S_mo_353150
