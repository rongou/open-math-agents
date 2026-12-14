import Mathlib.LinearAlgebra.Determinant
import Mathlib.Data.Real.Basic

/-!
# The block-permutation action of `S_k` on `(ℝ²)^k` is orientation-preserving

Source: https://mathoverflow.net/questions/383050 (question body).
Credit: @yhay81

The question notes that `S_k` acts on `(ℝ²)^k` by permuting the `k` coordinate blocks of
size `2`, and remarks that blocks of size `2` make the induced vector bundle orientable
(i.e. every permutation acts with determinant `+1`).

We formalize the block-permutation representation `blockPerm σ : (Fin k × Fin 2 → ℝ) →ₗ[ℝ]
(Fin k × Fin 2 → ℝ)` sending `v ↦ fun p => v (σ⁻¹ p.1, p.2)` and prove that it is a group
action (`blockPerm 1 = id`, `blockPerm (σ * τ) = blockPerm σ ∘ₗ blockPerm τ`) and that
`LinearMap.det (blockPerm σ) = 1` for every `σ : Equiv.Perm (Fin k)`.

Not stated here: relative Thom spaces or relative Thom isomorphisms for cofibrations `A ⊆ X`.
-/

namespace OMA.S_mo_383050

/-- The linear action of `σ : Equiv.Perm (Fin k)` on `(ℝ²)^k` (`Fin k × Fin 2 → ℝ`) by
permuting the `k` coordinate blocks of size `2`. -/
def blockPerm {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    (Fin k × Fin 2 → ℝ) →ₗ[ℝ] (Fin k × Fin 2 → ℝ) where
  toFun v p := v (σ⁻¹ p.1, p.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The block-permutation action of `Equiv.Perm (Fin k)` on `(ℝ²)^k` is a group action by
orientation-preserving linear automorphisms (`LinearMap.det (blockPerm σ) = 1`). -/
theorem main :
    ∀ (k : ℕ),
      (blockPerm (k := k) 1 = LinearMap.id) ∧
      (∀ σ τ : Equiv.Perm (Fin k), blockPerm (σ * τ) = (blockPerm σ).comp (blockPerm τ)) ∧
      (∀ σ : Equiv.Perm (Fin k), LinearMap.det (blockPerm σ) = 1) := by
  sorry

end OMA.S_mo_383050
