import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.TensorProduct.Basic

open scoped TensorProduct

namespace OMA.S_mo_307625

/--
MathOverflow 307625: Can the base of an elliptically fibered Calabi-Yau threefold
be an Enriques surface?

Yes: let `ν : B̃ → B` be the étale degree-2 K3 cover of an Enriques surface `B`
with free Enriques involution `i : B̃ → B̃` (`i^* = +id` on `H^{0,0}(B̃)` and
`i^* = -id` on `H^{2,0}(B̃)`), and let `E` be an elliptic curve with inversion
`j : E → E` (`j^* = +id` on `H^{0,0}(E)` and `j^* = -id` on `H^{1,0}(E)`).
This theorem verifies both parts of the construction of the quotient
`X = (B̃ × E) / (i, j) → B`:
1. (Freeness of the quotient action) Because `i` acts freely on `B̃`, the product
   involution `(i, j)` acts freely on `B̃ × E` (even though `j` has fixed points).
2. (Calabi-Yau Hodge numbers `h^{k,0}(X)` via Künneth and `(i, j)^*`-invariants)
   On the Künneth summands `H^{p,0}(B̃) ⊗_ℂ H^{q,0}(E)` (`p + q = k`), the
   `(+1)`-eigenspace dimensions of `ι_B(p) ⊗ ι_E(q)` give
   `h^{0,0}(X) = 1`, `h^{1,0}(X) = 0`, `h^{2,0}(X) = 0`, and `h^{3,0}(X) = 1`
   (trivial canonical bundle since `(-id) ⊗ (-id) = +id`).

Credit: @yhay81
-/
theorem main :
    (∀ (K3 E : Type*) (i : K3 → K3) (j : E → E),
      (∀ b, i (i b) = b) → (∀ b, i b ≠ b) → (∀ e, j (j e) = e) →
      let τ : K3 × E → K3 × E := fun p => (i p.1, j p.2)
      (∀ p, τ (τ p) = p) ∧ (∀ p, τ p ≠ p)) ∧
    (∀ (H_B : Fin 3 → Type*) [∀ p, AddCommGroup (H_B p)] [∀ p, Module ℂ (H_B p)]
      [∀ p, Module.Finite ℂ (H_B p)]
      (H_E : Fin 2 → Type*) [∀ q, AddCommGroup (H_E q)] [∀ q, Module ℂ (H_E q)]
      [∀ q, Module.Finite ℂ (H_E q)]
      (_hB0 : Module.finrank ℂ (H_B 0) = 1)
      (_hB1 : Module.finrank ℂ (H_B 1) = 0)
      (_hB2 : Module.finrank ℂ (H_B 2) = 1)
      (_hE0 : Module.finrank ℂ (H_E 0) = 1)
      (_hE1 : Module.finrank ℂ (H_E 1) = 1)
      (ι_B : ∀ p : Fin 3, H_B p →ₗ[ℂ] H_B p)
      (ι_E : ∀ q : Fin 2, H_E q →ₗ[ℂ] H_E q)
      (_hιB0 : ι_B 0 = LinearMap.id)
      (_hιB2 : ι_B 2 = -LinearMap.id)
      (_hιE0 : ι_E 0 = LinearMap.id)
      (_hιE1 : ι_E 1 = -LinearMap.id),
      let invDim : Fin 3 → Fin 2 → ℕ := fun p q =>
        Module.finrank ℂ (LinearMap.ker (TensorProduct.map (ι_B p) (ι_E q) - LinearMap.id))
      invDim 0 0 = 1 ∧
      invDim 1 0 + invDim 0 1 = 0 ∧
      invDim 2 0 + invDim 1 1 = 0 ∧
      invDim 2 1 = 1) := by
  sorry

end OMA.S_mo_307625
