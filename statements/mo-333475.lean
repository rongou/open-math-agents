import Mathlib

/-!
Source: https://mathoverflow.net/questions/333475
Formalization: AI-generated with Codex, submitted by @Genbox.

For the identity holomorphic function on ℂ and the lattice ℤ+iℤ, the point 1+i√2 has no nontrivial rational linear relation between its real and imaginary coordinates. This is a concrete maximal rational-span example; the locus of such points is not characterized here.
-/
namespace OMA.S_mo_333475

theorem main : ∀ a b : ℚ, (a : ℝ) + (b : ℝ) * Real.sqrt 2 = 0 → a = 0 ∧ b = 0 := by sorry

end OMA.S_mo_333475