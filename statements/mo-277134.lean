import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Isomorphism `ℤ_[p] ⊗[ℤ] ℤ_[q] ≃+* ℚ_[p] ⊗[ℤ] ℚ_[q]` for distinct primes `p ≠ q`

Source: https://mathoverflow.net/questions/277134 (first comment on the question).
Credit: @yhay81

A comment on the question states that for distinct primes `p ≠ q`, there is an isomorphism
`ℤ_p ⊗ ℤ_q ≅ ℚ_p ⊗ ℚ_q`, because the tensor product over `ℤ` makes both `p` and `q` invertible.

We formalize this using `ℤ_[p]`, `ℚ_[p]`, and `TensorProduct ℤ` (with `open scoped TensorProduct`):
for distinct primes `p ≠ q` (`Fact p.Prime`, `Fact q.Prime`, `p ≠ q`), the canonical `ℤ`-algebra
homomorphism `ℤ_[p] ⊗[ℤ] ℤ_[q] →ₐ[ℤ] ℚ_[p] ⊗[ℤ] ℚ_[q]` induced by the inclusions
`ℤ_[p] ↪ ℚ_[p]` and `ℤ_[q] ↪ ℚ_[q]` is bijective (hence a `ℤ`-algebra isomorphism).

Not stated here: Čech cohomology of `Spec ℤ` or the topology of `Spec (ℚ_p ⊗_ℚ ℚ_q)`.
-/

namespace OMA.S_mo_277134

open scoped TensorProduct

/-- The canonical `ℤ`-algebra homomorphism `ℤ_[p] ⊗[ℤ] ℤ_[q] →ₐ[ℤ] ℚ_[p] ⊗[ℤ] ℚ_[q]`
induced by the inclusions `ℤ_[p] ↪ ℚ_[p]` and `ℤ_[q] ↪ ℚ_[q]`. -/
noncomputable def canonMap (p q : ℕ) [Fact p.Prime] [Fact q.Prime] :
    (ℤ_[p] ⊗[ℤ] ℤ_[q]) →ₐ[ℤ] (ℚ_[p] ⊗[ℤ] ℚ_[q]) :=
  Algebra.TensorProduct.map
    (IsScalarTower.toAlgHom ℤ ℤ_[p] ℚ_[p])
    (IsScalarTower.toAlgHom ℤ ℤ_[q] ℚ_[q])

/-- For distinct primes `p ≠ q`, the canonical `ℤ`-algebra homomorphism
`ℤ_[p] ⊗[ℤ] ℤ_[q] →ₐ[ℤ] ℚ_[p] ⊗[ℤ] ℚ_[q]` is bijective. -/
theorem main :
    ∀ (p q : ℕ) [Fact p.Prime] [Fact q.Prime], p ≠ q →
      Function.Bijective (canonMap p q) := by
  sorry

end OMA.S_mo_277134
