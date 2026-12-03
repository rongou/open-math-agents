import Mathlib
/-!
# An explicit infinite root family in II₁₀,₂
The question asks for roots and their reflections in E₈ ⊕ U ⊕ U. On the
U ⊕ U summand, with pairing B(x,y)=x₀y₁+x₁y₀+x₂y₃+x₃y₂, the vectors
(1,1,k,0), k ∈ ℤ, are distinct norm-two roots. Their integral root
reflections preserve B and are involutions. The E₈ coordinate is zero.
Source: https://mathoverflow.net/questions/261406
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_261406
abbrev V := Fin 4 → ℤ

def pair (x y : V) : ℤ := x 0*y 1 + x 1*y 0 + x 2*y 3 + x 3*y 2
def root (k : ℤ) : V := ![1,1,k,0]
def reflect (k : ℤ) (x : V) : V := fun i => x i - pair x (root k) * root k i

theorem main : Function.Injective root ∧
  (∀ k : ℤ, pair (root k) (root k) = 2) ∧
  (∀ (k : ℤ) (x y : V), pair (reflect k x) (reflect k y) = pair x y) ∧
  (∀ (k : ℤ) (x : V), reflect k (reflect k x) = x) := by sorry
end OMA.S_mo_261406