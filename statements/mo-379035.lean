import Mathlib
/-! # Rational cohomology of p-adic analytic groups
https://mathoverflow.net/questions/379035

Degree-one test for the claimed comparison on the compact analytic group
of affine motions x ↦ a ± x of the 3-adic integers. The two clopen
components have the translation coordinate as chart (the integers are open
in the field). Hence the tangent space is the field; its Lie bracket is
zero by alternation in dimension one. Its degree-one Chevalley cocycles
are all linear forms. On the group side we use normalized inhomogeneous
one-cocycles, equivalently homogeneous equivariant one-cocycles by
f(g,h) = c(g⁻¹h). Both degree-one coboundary spaces are zero.
-/
namespace OMA.S_mo_379035
abbrev G := ℤ_[3] × Bool
noncomputable def mul (g h : G) : G := (g.1 + (if g.2 then -h.1 else h.1), xor g.2 h.2)
noncomputable def cycles : Submodule ℚ_[3] C(G, ℚ_[3]) where
  carrier := {f | ∀ g h, f (mul g h) = f g + f h}
  zero_mem' := by simp
  add_mem' := by intro a b ha hb g h; change a _ + b _ = (a _ + b _) + (a _ + b _); rw [ha g h, hb g h]; abel
  smul_mem' := by intro r a ha g h; change r * a _ = r * a _ + r * a _; rw [ha g h, mul_add]
theorem main : Nonempty (cycles ≃ₗ[ℚ_[3]] (ℚ_[3] →ₗ[ℚ_[3]] ℚ_[3])) := by sorry
end OMA.S_mo_379035
