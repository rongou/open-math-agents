import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Injectivity of L ⊗_K L → ∏_{Gal(L/K)} L for any Galois extension

Source: https://mathoverflow.net/questions/443103 (question body).

In discussing `L ⊗_K L` for infinite extensions, the question cites Bourbaki (Algebra V.10.4,
Cor.): for any (possibly infinite) Galois field extension `L / K`, the natural `K`-algebra
homomorphism `L ⊗_K L → ∏_{σ ∈ Gal(L/K)} L` sending `a ⊗ b ↦ (σ ↦ a * σ b)` is injective.
Here `K, L` are fields with `Algebra K L` and `IsGalois K L` (without assuming finite
dimensionality), `Gal(L/K)` is `L ≃ₐ[K] L`, and the map `galoisTensorMap` is constructed via
`Algebra.TensorProduct.lift` from `Algebra.ofId` and the evaluation `AlgHom`s.

Credit: @yhay81

Not stated: the main question asking for a workable description or Galois cohomology computation
for `breve(ℚ_p) ⊗_{ℚ_p} breve(ℚ_p)`.
-/

open scoped TensorProduct

namespace OMA.S_mo_443103

/-- The canonical `K`-algebra homomorphism `L ⊗[K] L → ((L ≃ₐ[K] L) → L)` sending
`a ⊗ₜ b` to `fun σ => a * σ b`. -/
noncomputable def galoisTensorMap (K L : Type) [Field K] [Field L] [Algebra K L] :
    (L ⊗[K] L) →ₐ[K] ((L ≃ₐ[K] L) → L) :=
  AlgHom.pi fun σ : L ≃ₐ[K] L =>
    Algebra.TensorProduct.lift (AlgHom.id K L) σ.toAlgHom fun _ _ => mul_comm _ _

/-- For any (possibly infinite) Galois extension `L / K`, the canonical map
`L ⊗[K] L → ∏_{σ ∈ Gal(L/K)} L` is injective. -/
theorem main :
    ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [IsGalois K L],
      Function.Injective (galoisTensorMap K L) := by
  sorry

end OMA.S_mo_443103
