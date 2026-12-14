import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas

/-! # Compactness and rescaling homeomorphism of the Stiefel C-manifold
Source: https://mathoverflow.net/questions/481486 (question body)

The question studies the Stiefel `C`-manifold
`𝒱_{p,n}(C) = {X ∈ ℝ^{n × p} | Xᵀ X = C}` and its relation to the standard
Stiefel manifold `𝒱_{p,n}(I_p)` via right multiplication by `B` where
`C = Bᵀ B`.

We formalize three basic properties of `stiefelC n p C := {X : Matrix (Fin n) (Fin p) ℝ | Xᵀ * X = C}`:
1. Every `X ∈ stiefelC n p C` satisfies `∑ i, ∑ j, (X i j) ^ 2 = C.trace`.
2. `stiefelC n p C` is compact in the standard product topology on `Matrix (Fin n) (Fin p) ℝ`.
3. Whenever `C = Bᵀ * B` with `B` invertible (`B * Binv = 1 ∧ Binv * B = 1`),
   right multiplication `X ↦ X * B` defines a homeomorphism
   `stiefelC n p 1 ≃ₜ stiefelC n p C`.

Credit: @yhay81

Not stated: Riemannian volume formula or uniform probability distribution on
`𝒱_{p,n}(C)`.
-/
namespace OMA.S_mo_481486

def stiefelC (n p : ℕ) (C : Matrix (Fin p) (Fin p) ℝ) :
    Set (Matrix (Fin n) (Fin p) ℝ) :=
  {X | X.transpose * X = C}

theorem main :
    ∀ (n p : ℕ) (C : Matrix (Fin p) (Fin p) ℝ),
      (∀ X ∈ stiefelC n p C, ∑ i : Fin n, ∑ j : Fin p, (X i j) ^ 2 = C.trace) ∧
      IsCompact (stiefelC n p C) ∧
      (∀ (B Binv : Matrix (Fin p) (Fin p) ℝ),
        B * Binv = 1 → Binv * B = 1 → C = B.transpose * B →
        Nonempty (stiefelC n p 1 ≃ₜ stiefelC n p C)) := by
  sorry

end OMA.S_mo_481486
