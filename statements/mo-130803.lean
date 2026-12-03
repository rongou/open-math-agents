import Mathlib
/-! # p-adic Lie group vs Lie algebra cohomology with mod p coefficients
https://mathoverflow.net/questions/130803

The two additive groups below are Z_p and its product with the finite discrete p-group F_p. Both are compact pro-p Lie groups, with the same one-dimensional Lie algebra: the displayed open subgroup identification is the identity in the Z_p coordinate. For trivial coefficients continuous H¹ is continuous additive homomorphisms (the cocycle law is additivity and all coboundaries vanish).
-/
namespace OMA.S_mo_130803
abbrev HOne (A : Type) [AddCommGroup A] [TopologicalSpace A] (p : ℕ) := A →ₜ+ ZMod p

theorem main : ∀ (p : ℕ) [Fact p.Prime],
  IsOpen (Set.range (fun x : ℤ_[p] => (x, (0 : ZMod p)))) ∧
  ¬ Nonempty (HOne ℤ_[p] p ≃ HOne (ℤ_[p] × ZMod p) p) := by sorry
end OMA.S_mo_130803
