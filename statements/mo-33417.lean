import Mathlib
/-! # Kähler forms on Cohen–Macaulay spaces
https://mathoverflow.net/questions/33417

Counterexample to both questions: the reduced plane node `xy=0`, a hypersurface
curve (hence Cohen–Macaulay), also viewed over the reduced one-point space.
Its analytic local ring consists of convergent series on its two branches
with equal constant terms. Its top holomorphic differential module, absolute
or relative to the point, has generators dx, dy and relation y dx + x dy.
-/
namespace OMA.S_mo_33417
open PowerSeries
abbrev P := PowerSeries ℂ
noncomputable def conv : Subring P := Subring.closure {f | ∃ r : ℝ, 0 < r ∧ Summable (fun n : ℕ => ‖coeff n f‖ * r^n)}
noncomputable def node : Subring (P × P) where
  carrier := {p | p.1 ∈ conv ∧ p.2 ∈ conv ∧ constantCoeff p.1 = constantCoeff p.2}
  one_mem' := by simp
  zero_mem' := by simp
  add_mem' := by rintro a b ⟨ha,hb,he⟩ ⟨hc,hd,hf⟩; exact ⟨conv.add_mem ha hc, conv.add_mem hb hd, by simpa using congrArg₂ (· + ·) he hf⟩
  mul_mem' := by rintro a b ⟨ha,hb,he⟩ ⟨hc,hd,hf⟩; exact ⟨conv.mul_mem ha hc, conv.mul_mem hb hd, by simpa using congrArg₂ (· * ·) he hf⟩
  neg_mem' := by rintro a ⟨ha,hb,he⟩; exact ⟨conv.neg_mem ha, conv.neg_mem hb, by simpa using congrArg Neg.neg he⟩
abbrev A := ↥node
noncomputable abbrev forms (x y : A) := (A × A) ⧸ Submodule.span A {(y,x)}
theorem main : ∃ x y : A, x.val = (X,0) ∧ y.val = (0,X) ∧ ∃ a : A, (∀ b : A, a*b = 0 → b = 0) ∧ ∃ ω : forms x y, ω ≠ 0 ∧ a • ω = 0 := by sorry
end OMA.S_mo_33417
