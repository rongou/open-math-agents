import Mathlib
/-!
# Separation configuration spaces on the real line
The question writes F(ℝⁿ,k,ε) = F(ℝⁿ,k,0). For n=1 and k=2,
with the stated strict distance inequalities, the ε-configuration
space is in fact a proper subset of the zero-configuration space for
every ε>0. This does not address whether the spaces are homeomorphic.
Source: https://mathoverflow.net/questions/219223
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_219223

def config (ε : ℝ) : Set (Fin 2 → ℝ) :=
  {x | ∀ i j, i ≠ j → ε < dist (x i) (x j)}

theorem main : ∀ ε : ℝ, 0 < ε → config ε ⊂ config 0 := by sorry
end OMA.S_mo_219223