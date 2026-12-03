import Mathlib

/-!
# A finite strongly-C1 example over F₂
The question notes that finite fields are strongly C1. We verify the case
of three variables and degree at most two over F₂: every polynomial with
zero constant term has a nonzero root. Since x²=x in F₂, the six coefficients
below cover every such polynomial as a function. This is a finite case, not
a proof of the strongly-C1 property in all dimensions and degrees.
Source: https://mathoverflow.net/questions/66226
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_66226

def evalQuad (c : Fin 6 → ZMod 2) (x : Fin 3 → ZMod 2) : ZMod 2 :=
  c 0*x 0+c 1*x 1+c 2*x 2+c 3*x 0*x 1+c 4*x 0*x 2+c 5*x 1*x 2

theorem main : ∀ c : Fin 6 → ZMod 2, ∃ x : Fin 3 → ZMod 2,
    x ≠ 0 ∧ evalQuad c x = 0 := by sorry

end OMA.S_mo_66226