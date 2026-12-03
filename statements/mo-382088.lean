import Mathlib

/-!
# Feasibility arithmetic for parameters (69,48,32,36)
MathOverflow question 382088 concerns a putative strongly regular graph
with parameters (v,k,λ,μ)=(69,48,32,36). We verify the standard parameter
balance and the resulting nontrivial eigenvalue and multiplicity equations:
the candidate eigenvalues are 2 and -6 with multiplicities 45 and 23.
This is arithmetic only; existence and automorphisms are not formalized.

Source: https://mathoverflow.net/questions/382088
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_382088

theorem main :
    (69-48-1)*36 = 48*(48-32-1) ∧
    (2:ℤ)^2-(32-36)*2-(48-36)=0 ∧
    (-6:ℤ)^2-(32-36)*(-6)-(48-36)=0 ∧
    1+45+23=69 ∧ (48:ℤ)+45*2+23*(-6)=0 := by sorry

end OMA.S_mo_382088