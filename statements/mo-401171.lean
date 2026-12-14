import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Matrix-exponentiation action of `SL_n(ℤ)` on `A^n` and invariance of `B^n`

Source: https://mathoverflow.net/questions/401171 (question body).
Credit: @yhay81

The question defines the action of `SL_n(ℤ)` on `(Kˣ)^n` by multiplicative "matrix
multiplication", `(M · λ)_i = ∏_j λ_j^{M_{i,j}}`, and notes that for the subgroup `μ` of
roots of unity, `μ^n` is an `SL_n(ℤ)`-submodule of `(Kˣ)^n`.

We formalize this action `matAct` for any commutative group `A` (`CommGroup A`) and `n : ℕ`,
and prove:
1. `matAct 1 v = v`;
2. `matAct (M * N) v = matAct M (matAct N v)`;
3. `matAct M (v * w) = matAct M v * matAct M w` (multiplicativity);
4. for every `M : Matrix.SpecialLinearGroup (Fin n) ℤ`, `matAct M.1` is bijective;
5. for every subgroup `B : Subgroup A`, `{v : Fin n → A | ∀ i, v i ∈ B}` is invariant under
   `matAct M`.

Not stated here: computing the group cohomology `H*(SL_n(ℤ), (Kˣ)^n)` or `H*(SL_n(ℤ), μ^n)`.
-/

namespace OMA.S_mo_401171

/-- Multiplicative matrix-exponentiation action of `M : Matrix (Fin n) (Fin n) ℤ` on
`Fin n → A`: `(matAct M v) i = ∏ j, (v j) ^ (M i j)`. -/
def matAct {A : Type} [CommGroup A] {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → A) :
    Fin n → A :=
  fun i => ∏ j : Fin n, (v j) ^ (M i j)

/-- For any commutative group `A` and `n : ℕ`, `matAct` defines a monoid action of
`Matrix (Fin n) (Fin n) ℤ` on `Fin n → A` by group endomorphisms, restricts to a group action
of `SL_n(ℤ)` by automorphisms, and preserves `B^n` for every subgroup `B ≤ A`. -/
theorem main :
    ∀ {A : Type} [CommGroup A] (n : ℕ),
      (∀ v : Fin n → A, matAct (1 : Matrix (Fin n) (Fin n) ℤ) v = v) ∧
      (∀ (M N : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → A),
        matAct (M * N) v = matAct M (matAct N v)) ∧
      (∀ (M : Matrix (Fin n) (Fin n) ℤ) (v w : Fin n → A),
        matAct M (v * w) = matAct M v * matAct M w) ∧
      (∀ M : Matrix.SpecialLinearGroup (Fin n) ℤ,
        Function.Bijective (matAct (A := A) M.1)) ∧
      (∀ (B : Subgroup A) (M : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → A),
        (∀ j, v j ∈ B) → ∀ i, matAct M v i ∈ B) := by
  sorry

end OMA.S_mo_401171
