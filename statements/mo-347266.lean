import Mathlib.LinearAlgebra.Alternating.Basic

/-!
# Contraction operator on alternating multilinear forms squares to zero

Source: https://mathoverflow.net/questions/347266 (question body).

The question considers the complex of differential forms under the contraction (interior
product) operator `i_X(α) = α(X, -)`:
`0 → Ω^n →[i_X] Ω^{n-1} → ... →[i_X] Ω^1 →[i_X] 𝒪 → 0`.
We formalize the algebraic fact making this a chain complex: for any commutative ring `R`,
`R`-modules `V, M`, vector `X : V`, and alternating `(n + 2)`-linear map
`α : V [⋀^Fin (n + 2)]→ₗ[R] M`, defining `(contract X α)(v) = α (Fin.cons X v)` yields an
alternating `(n + 1)`-linear map satisfying `contract X (contract X α) = 0`.

Credit: @yhay81

Not stated: the induced multiplicative structure on the spectral sequence of the
Cartan–Eilenberg resolution of the Koszul complex on a compact Kähler manifold.
-/

namespace OMA.S_mo_347266

/-- Contraction (interior product) of an alternating `(n + 1)`-linear map with a vector `X : V`,
producing an alternating `n`-linear map `v ↦ α (Fin.cons X v)`. -/
def contract {R V M : Type} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup M] [Module R M] {n : ℕ} (X : V) (α : V [⋀^Fin (n + 1)]→ₗ[R] M) :
    V [⋀^Fin n]→ₗ[R] M :=
  { toFun := fun v => α (Fin.cons X v)
    map_update_add' := fun v i x y => by
      have hu : ∀ z : V, (Fin.cons X (Function.update v i z) : Fin (n + 1) → V) =
          Function.update (Fin.cons X v : Fin (n + 1) → V) i.succ z := by
        intro z; ext k; refine Fin.cases ?_ ?_ k <;> simp [Function.update_apply, Ne.symm (Fin.succ_ne_zero i)]
      rw [hu, hu, hu]
      exact α.map_update_add (Fin.cons X v) i.succ x y
    map_update_smul' := fun v i r x => by
      have hu : ∀ z : V, (Fin.cons X (Function.update v i z) : Fin (n + 1) → V) =
          Function.update (Fin.cons X v : Fin (n + 1) → V) i.succ z := by
        intro z; ext k; refine Fin.cases ?_ ?_ k <;> simp [Function.update_apply, Ne.symm (Fin.succ_ne_zero i)]
      rw [hu, hu]
      exact α.map_update_smul (Fin.cons X v) i.succ r x
    map_eq_zero_of_eq' := fun v i j hv hij => by
      exact α.map_eq_zero_of_eq (Fin.cons X v) (by simpa using hv) (Fin.succ_injective n |>.ne hij) }

/-- Repeated contraction with the same vector `X` vanishes: `i_X (i_X α) = 0`. -/
theorem main :
    ∀ (R V M : Type) [CommRing R] [AddCommGroup V] [Module R V]
      [AddCommGroup M] [Module R M] (n : ℕ) (X : V) (α : V [⋀^Fin (n + 2)]→ₗ[R] M),
      contract X (contract X α) = 0 := by
  sorry

end OMA.S_mo_347266
