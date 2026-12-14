import Mathlib.LinearAlgebra.Span.Basic

/-! # Disproof: Unipotent inertia action on V_ℓ(E) does not split the weight filtration
Source: https://mathoverflow.net/questions/296891

In the discussion of Scholl's criterion for mixed motives over `ℤ` (whether the
weight filtration `W_*` splits as a representation of inertia `I_p`), the
counterexample of an elliptic curve `E` with split multiplicative reduction is
given: its Tate module `V_ℓ(E)` sits in a short exact sequence
`0 → ℚ_ℓ(1) → V_ℓ(E) → ℚ_ℓ → 0` on which inertia acts trivially on the subspace
and quotient but via a nontrivial unipotent transformation
`ρ(n) = [[1, n], [0, 1]]` on `V_ℓ(E)`, so the filtration does not split.

We model `V_ℓ(E)` as `k × k` (for any field `k`, e.g. `ℚ` or `ℚ_ℓ`) with
weight subspace `W₀ = { (a, b) | b = 0 }` and unipotent `ℤ`-action
`unipotentAct k n (a, b) = (a + n * b, b)`. We state that `W₀` admits an
invariant complement `U : Submodule k (k × k)` (`IsCompl W₀ U` and
`∀ n v, v ∈ U → unipotentAct k n v ∈ U`) and disprove it in `OMA.disproof`.

Credit: @yhay81
-/

namespace OMA.S_mo_296891

/-- The nontrivial unipotent `ℤ`-action `(a, b) ↦ (a + n * b, b)` on `k × k`. -/
def unipotentAct (k : Type) [Field k] (n : ℤ) : (k × k) →ₗ[k] (k × k) where
  toFun v := (v.1 + (n : k) * v.2, v.2)
  map_add' x y := by
    apply Prod.ext
    · change x.1 + y.1 + (n : k) * (x.2 + y.2) = x.1 + (n : k) * x.2 + (y.1 + (n : k) * y.2)
      rw [mul_add, add_add_add_comm]
    · rfl
  map_smul' c x := by
    apply Prod.ext
    · change c * x.1 + (n : k) * (c * x.2) = c * (x.1 + (n : k) * x.2)
      rw [mul_add, mul_left_comm]
    · rfl

/-- The weight subspace `W₀ = k × {0} ⊆ k × k`. -/
def weightSubspace (k : Type) [Field k] : Submodule k (k × k) where
  carrier := { v : k × k | v.2 = 0 }
  zero_mem' := rfl
  add_mem' := fun hx hy => by
    change _ + _ = 0
    rw [hx, hy, add_zero]
  smul_mem' := fun c _ hx => by
    change c * _ = 0
    rw [hx, mul_zero]

theorem main :
    ∃ (k : Type) (_ : Field k) (U : Submodule k (k × k)),
      IsCompl (weightSubspace k) U ∧
      ∀ (n : ℤ) (v : k × k), v ∈ U → unipotentAct k n v ∈ U := by
  sorry

end OMA.S_mo_296891
