import Mathlib

/-! # Galois descent for etale motivic cohomology
Source: https://mathoverflow.net/questions/260661

In weight one, the étale motivic complex `ℤ(1)` gives
`H¹_et(Spec F, ℤ(1)) = Fˣ`, naturally in the field `F`. We use this
standard identification to express the requested example entirely in
terms of units. The variety is the smooth projective point over the global
field `K = 𝔽₂(t)`. The geometric field is its algebraic closure, as in the
question, not its separable closure. Its automorphisms fix purely
inseparable elements, which produce the infinite cokernel.
-/
namespace OMA.S_mo_260661
noncomputable section
abbrev K := RatFunc (ZMod 2)
abbrev L := AlgebraicClosure K

def fixedUnits : Subgroup Lˣ where
  carrier := {u | ∀ σ : L ≃ₐ[K] L, σ (u : L) = (u : L)}
  one_mem' := by simp
  mul_mem' := by intro a b ha hb σ; simp [ha σ, hb σ]
  inv_mem' := by intro a ha σ; simp [ha σ]

def restriction : Kˣ →* fixedUnits where
  toFun u := ⟨Units.map (algebraMap K L).toMonoidHom u, fun σ => σ.commutes (u : K)⟩
  map_one' := by ext; simp
  map_mul' := by intro a b; ext; simp

theorem main : Infinite (fixedUnits ⧸ restriction.range) := by sorry
end
end OMA.S_mo_260661
