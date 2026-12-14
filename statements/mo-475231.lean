import Mathlib

namespace OMA.S_mo_475231

/-- The rational exterior algebra model `Λ(x_{2(b-a)+1}, ..., x_{2b-1})` for the space of
complex linear isometries `L(ℂ^a, ℂ^b)`, with `a` generators indexed by `Fin a`. -/
abbrev IsometryModel (a : ℕ) : Type :=
  ExteriorAlgebra ℚ (Fin a → ℚ)

/-- The `i`-th generator `x_{2(b-a+i)+1}` in `IsometryModel a`. -/
noncomputable def gen {a : ℕ} (i : Fin a) : IsometryModel a :=
  ExteriorAlgebra.ι ℚ (Pi.single i (1 : ℚ))

/-- For any `k ≤ l ≤ m`, there exists a `ℚ`-linear map (hence a chain map with zero differential)
`Φ : IsometryModel k ⊗_ℚ IsometryModel l → IsometryModel k` modeling the composition of
linear isometries `L(ℂ^k, ℂ^l) × L(ℂ^l, ℂ^m) → L(ℂ^k, ℂ^m)`: it is unital, sends each
second-factor generator `x_{2(m-l+j)+1}` to the matching-degree generator in `IsometryModel k`
when `l - k ≤ j` and to `0` otherwise, and sends each first-factor generator `x_{2(l-k+i)+1}`
to the matching-degree generator in `IsometryModel k` when `m - l ≤ i` and to `0` otherwise. -/
theorem main :
    ∀ (k l m : ℕ) (hkl : k ≤ l) (hlm : l ≤ m),
      ∃ Φ : TensorProduct ℚ (IsometryModel k) (IsometryModel l) →ₗ[ℚ] IsometryModel k,
        Φ (TensorProduct.tmul ℚ 1 1) = 1 ∧
        (∀ (j : Fin l),
          Φ (TensorProduct.tmul ℚ 1 (gen j)) =
            if h : l - k ≤ j.val then
              gen ⟨j.val - (l - k), by omega⟩
            else 0) ∧
        (∀ (i : Fin k),
          Φ (TensorProduct.tmul ℚ (gen i) 1) =
            if h : m - l ≤ i.val then
              gen ⟨i.val - (m - l), by omega⟩
            else 0) := by
  sorry

end OMA.S_mo_475231
