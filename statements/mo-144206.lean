import Mathlib
/-!
# The periodic resolution for the dual numbers
For the question's claim about classical Koszul algebras, take the dual
numbers A=ℚ[ε]/(ε²). Multiplication by ε has kernel equal to its image,
and the residue map has no A-linear splitting: there is no element of
augmentation one annihilated by ε. Thus the familiar repeated-ε free
complex is exact and non-split, the basic counterexample behind the
failure of finite global dimension in the claimed classical case.
Source: https://mathoverflow.net/questions/144206
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_144206
abbrev A := TrivSqZeroExt ℚ ℚ
noncomputable def eps : A := TrivSqZeroExt.inr 1

theorem main : eps ≠ 0 ∧ eps*eps = 0 ∧
  (∀ x : A, eps*x=0 ↔ ∃ y : A, eps*y=x) ∧
  (∀ x : A, x.fst=1 → eps*x ≠ 0) := by sorry
end OMA.S_mo_144206