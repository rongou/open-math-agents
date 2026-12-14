import Mathlib
/-! # Trace morphism in Deligne/Milne's Tannakian categories
https://mathoverflow.net/questions/473010

The coevaluation element is the sum of basis/dual-basis tensors. Apply the endomorphism, switch slots, and evaluate. Endomorphisms of the tensor unit are identified with scalars.
-/
namespace OMA.S_mo_473010
open TensorProduct
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
noncomputable def contraction {ι : Type*} [Fintype ι] (b : Module.Basis ι k V) (f : V →ₗ[k] V) : k :=
  contractLeft k V ((TensorProduct.comm k V (Module.Dual k V)) ((TensorProduct.map f (LinearMap.id : Module.Dual k V →ₗ[k] Module.Dual k V)) (∑ i, b i ⊗ₜ[k] b.coord i)))

theorem main : ∀ {G W : Type*} [Group G] [Finite G] [AddCommGroup W] [Module k W] [FiniteDimensional k V] [FiniteDimensional k W] {ι κ : Type*} [Fintype ι] [Fintype κ] (b : Module.Basis ι k V) (c : Module.Basis κ k W) (ρ : Representation k G V),
  (∀ g, contraction b (ρ g) = ρ.character g) ∧
  contraction b (ρ 1) = (Module.finrank k V : k) ∧
  (∀ (f : V →ₗ[k] V) (h : W →ₗ[k] W), contraction (b.tensorProduct c) (TensorProduct.map f h) = contraction b f * contraction c h) ∧
  (∀ a : k, contraction (Module.Basis.singleton Unit k) (a • LinearMap.id) = a) := by sorry
end OMA.S_mo_473010
