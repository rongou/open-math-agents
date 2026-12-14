import Mathlib
/-! # Categorical description of adjoint representation
https://mathoverflow.net/questions/333751

Use the ambient category of Lie algebras and its dual-number base change as additional structure. Test a module V by the split extension g ⋉ V. The functor of relative infinitesimal deformations of its projection (constant on the section) is represented, contravariantly in V, by the adjoint module. We spell out Lie maps into g[ε] in tangent coordinates: the base coordinate is the projection, and the displayed identity is preservation of the ε coefficient of the bracket. -/
namespace OMA.S_mo_333751
universe u v w
variable (k : Type u) [Field k] (G : Type v) [LieRing G] [LieAlgebra k G]
variable (V : Type w) [AddCommGroup V] [Module k V] [LieRingModule G V] [LieModule k G V]
def Lift := {d : (G × V) →ₗ[k] G // (∀ x, d (x,0) = 0) ∧ ∀ (x y : G) (m n : V), d (⁅x,y⁆, ⁅x,n⁆ - ⁅y,m⁆) = ⁅x,d (y,n)⁆ - ⁅y,d (x,m)⁆}
/-- The coordinate formulas also specify the naturality of the representing bijection (precomposition in the module coordinate). The bracket on its value object is the original bracket, equivariant by Jacobi. -/
theorem main : (∃ e : (V →ₗ⁅k,G⁆ G) ≃ Lift k G V, ∀ f (x : G) (m : V), (e f).val (x,m) = f m) ∧ (∀ x y z : G, ⁅x,⁅y,z⁆⁆ = ⁅⁅x,y⁆,z⁆ + ⁅y,⁅x,z⁆⁆) := by sorry
end OMA.S_mo_333751
