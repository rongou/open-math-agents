import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-! # Formula for the diagonal class Δ = ∑ g^{ij} μ_i ⊗ μ_j via the inverse Gram matrix
Source: https://mathoverflow.net/questions/219312

For a compact oriented manifold `M` with homology basis `{μ_i}` and intersection
pairing `g_{ij} = μ_i · μ_j`, the question asks why the coefficients `g^{ij}` of
the diagonal class `Δ_M = ∑ g^{ij} (μ_i × μ_j)` are given by `g^{ij} = (g⁻¹)_{ij}`.

We formalize this algebraic Poincaré duality characterization for any field `k`,
finite-dimensional `k`-vector space `V` with basis `b : Module.Basis ι k V`, and
bilinear pairing `B : V →ₗ[k] V →ₗ[k] k` whose Gram matrix `G i j = B (b i) (b j)`
is invertible (`Invertible G`): defining the contraction map
`contractRight B v : V ⊗[k] V →ₗ[k] V` by `x ⊗ₜ y ↦ B y v • x` and the tensor
`diagTensor b A := ∑ i, ∑ j, A i j • (b i ⊗ₜ[k] b j)`, we prove that
`(∀ v : V, contractRight B v (diagTensor b A) = v) ↔ A = ⅟G`.

Credit: @yhay81
-/

namespace OMA.S_mo_219312

open TensorProduct

/-- Contraction `(id ⊗ B(-, v)) : V ⊗_k V →ₗ[k] V` sending `x ⊗ₜ y ↦ B y v • x`. -/
noncomputable def contractRight {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (B : V →ₗ[k] V →ₗ[k] k) (v : V) : TensorProduct k V V →ₗ[k] V :=
  TensorProduct.lift
    { toFun := fun x =>
        { toFun := fun y => B y v • x
          map_add' := fun y₁ y₂ => by simp [add_smul]
          map_smul' := fun r y => by simp [smul_smul] }
      map_add' := fun x₁ x₂ => by
        ext y
        simp [smul_add]
      map_smul' := fun r x => by
        ext y
        change B y v • (r • x) = r • (B y v • x)
        exact smul_comm (B y v) r x }

/-- The tensor `∑ i, ∑ j, A i j • (b i ⊗ₜ b j) ∈ V ⊗_k V`. -/
noncomputable def diagTensor {k V ι : Type} [Field k] [AddCommGroup V] [Module k V]
    [Fintype ι] (b : Module.Basis ι k V) (A : Matrix ι ι k) : TensorProduct k V V :=
  ∑ i : ι, ∑ j : ι, A i j • (b i ⊗ₜ[k] b j)

theorem main :
    ∀ (k V ι : Type) [Field k] [AddCommGroup V] [Module k V] [Fintype ι] [DecidableEq ι]
      (b : Module.Basis ι k V) (B : V →ₗ[k] V →ₗ[k] k)
      (G : Matrix ι ι k),
      (∀ i j : ι, G i j = B (b i) (b j)) →
      ∀ [Invertible G] (A : Matrix ι ι k),
        (∀ v : V, contractRight B v (diagTensor b A) = v) ↔ A = ⅟G := by
  sorry

end OMA.S_mo_219312
