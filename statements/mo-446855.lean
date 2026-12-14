import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# The block congruence subgroup `Γ₀^{(k)}(N) ≤ GL_{2k}(ℤ)`

Source: https://mathoverflow.net/questions/446855 (question body).
Credit: @yhay81

The question begins with the block congruence subgroup `Γ₀^{(2)}(N) ⊂ Sp₄(ℤ)` consisting of
matrices in `2 × 2` block form whose lower-left block vanishes modulo `N`.

We formalize this for arbitrary block size `k : ℕ` and modulus `N : ℕ` in
`Matrix.GeneralLinearGroup (Fin k ⊕ Fin k) ℤ`: the set `IsBlockCongruence N M` of invertible
integer `2 × 2` block matrices whose lower-left `k × k` block is divisible by `N` (`∀ i j,
(N : ℤ) ∣ M.val (Sum.inr i) (Sum.inl j)`) contains the identity and is closed under matrix
multiplication and matrix inversion (hence forms a subgroup of `GL_{2k}(ℤ)`, and therefore
also intersects any subgroup such as `Sp_{2k}(ℤ)` in a subgroup).

Not stated here: polarized Abelian surfaces, the Weil pairing on `A[N]`, or moduli
interpretations of `ℍ₂ / Γ₀^{(2)}(N)`.
-/

namespace OMA.S_mo_446855

/-- A `2 × 2` block integer matrix `M ∈ GL_{2k}(ℤ)` belongs to the block congruence subset
`Γ₀^{(k)}(N)` if every entry in its lower-left `k × k` block is divisible by `N`. -/
def IsBlockCongruence {k : ℕ} (N : ℕ) (M : Matrix.GeneralLinearGroup (Fin k ⊕ Fin k) ℤ) : Prop :=
  ∀ i j : Fin k, (N : ℤ) ∣ M.val (Sum.inr i) (Sum.inl j)

/-- For any `k, N : ℕ`, `IsBlockCongruence N` defines a subgroup of
`Matrix.GeneralLinearGroup (Fin k ⊕ Fin k) ℤ` (contains `1`, closed under `*` and `⁻¹`). -/
theorem main :
    ∀ (k N : ℕ),
      IsBlockCongruence (k := k) N 1 ∧
      (∀ M₁ M₂ : Matrix.GeneralLinearGroup (Fin k ⊕ Fin k) ℤ,
        IsBlockCongruence N M₁ → IsBlockCongruence N M₂ → IsBlockCongruence N (M₁ * M₂)) ∧
      (∀ M : Matrix.GeneralLinearGroup (Fin k ⊕ Fin k) ℤ,
        IsBlockCongruence N M → IsBlockCongruence N M⁻¹) := by
  sorry

end OMA.S_mo_446855
