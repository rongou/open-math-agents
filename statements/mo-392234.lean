import Mathlib
/-! # Union of all the rational curves in a complex algebraic variety
https://mathoverflow.net/questions/392234

We use complete rational curves, as specified by the problem's test of all
nonconstant morphisms from ℙ¹ into X. This qualification matters on an open
surface: the punctured special fiber is rational but is not complete.

In classical homogeneous coordinates morphisms ℙ¹ → ℙ¹ are pairs of binary
forms of the same degree without a common projective zero. The polynomial
stores the coefficients in increasing powers of the first variable. On the
two standard representatives [z:1] and [1:0], evaluation is polynomial
evaluation and extraction of the degree-d coefficient, respectively.
A morphism to the open surface in ℙ¹ × ℙ¹ is exactly a pair of these maps
whose values lie there. -/
namespace OMA.S_mo_392234
open Polynomial
abbrev P := Option ℂ
noncomputable def form (d : ℕ) (p : ℂ[X]) : P → ℂ
  | none => p.coeff d
  | some z => p.eval z
structure Morph where
  d : ℕ
  a : ℂ[X]
  b : ℂ[X]
  ha : a.natDegree ≤ d
  hb : b.natDegree ≤ d
  free : ∀ z, form d a z ≠ 0 ∨ form d b z ≠ 0
noncomputable def Morph.val (m : Morph) (z : P) : P :=
  if form m.d m.b z = 0 then none else some (form m.d m.a z / form m.d m.b z)
def surface : Set (P × P) := {q | q.2 ≠ none ∧ q ≠ (none, some 0)}
def locus : Set (P × P) := {q | ∃ f g : Morph,
  (∀ z, (f.val z, g.val z) ∈ surface) ∧
  (∃ u v, (f.val u, g.val u) ≠ (f.val v, g.val v)) ∧ ∃ z, (f.val z, g.val z) = q}
theorem main : (∀ z t : ℂ, ‖z‖^2 + ‖t-1‖^2 < (1:ℝ)/4 → (some z, some t) ∈ locus) ∧ locus ⊂ surface := by sorry
end OMA.S_mo_392234
