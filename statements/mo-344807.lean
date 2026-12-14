import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.Submodule.Defs

/-!
# Non-linear Galois descent

Source: https://mathoverflow.net/questions/344807 (question body, second and third paragraphs:
the category `Mod(K/k)` of `K`-vector spaces with a semilinear `Gal(K/k)`-action and the
fixed-point functor `W ↦ W^{Gal(K/k)}` into `Mod(k)`).
Credit: @yhay81

For a field extension `K / k` (modeled via `[Field k] [Field K] [Algebra k K]`) with Galois group
`K ≃ₐ[k] K`, let `V` be a `K`-vector space with a compatible `k`-module structure
(`[Module k V] [IsScalarTower k K V]`) equipped with an additive semilinear action of `K ≃ₐ[k] K`:
`σ • (u + v) = σ • u + σ • v` and `σ • (a • v) = (σ a) • (σ • v)`. We state:
1. The fixed-point set `{v : V | ∀ σ : K ≃ₐ[k] K, σ • v = v}` is the carrier of a `k`-subspace
   `Submodule k V`.
2. Any `G`-equivariant `K`-linear map `f : V →ₗ[K] W` between two such spaces sends fixed points
   of `V` to fixed points of `W`.

Not stated here: the full Galois descent equivalence `Mod(k) ≃ Mod(K/k)` and the main question
asking for a non-linear analogue.
-/

namespace OMA.S_mo_344807

theorem main :
    (∀ (k K V : Type) [Field k] [Field K] [Algebra k K]
      [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V]
      [MulAction (K ≃ₐ[k] K) V],
      (∀ (σ : K ≃ₐ[k] K) (u v : V), σ • (u + v) = σ • u + σ • v) →
      (∀ (σ : K ≃ₐ[k] K) (a : K) (v : V), σ • (a • v) = (σ a) • (σ • v)) →
      ∃ S : Submodule k V, ∀ v : V, v ∈ S ↔ ∀ σ : K ≃ₐ[k] K, σ • v = v) ∧
    (∀ (k K V W : Type) [Field k] [Field K] [Algebra k K]
      [AddCommGroup V] [Module K V] [MulAction (K ≃ₐ[k] K) V]
      [AddCommGroup W] [Module K W] [MulAction (K ≃ₐ[k] K) W]
      (f : V →ₗ[K] W),
      (∀ (σ : K ≃ₐ[k] K) (v : V), f (σ • v) = σ • f v) →
      ∀ v : V, (∀ σ : K ≃ₐ[k] K, σ • v = v) → ∀ σ : K ≃ₐ[k] K, σ • f v = f v) := by
  sorry

end OMA.S_mo_344807
