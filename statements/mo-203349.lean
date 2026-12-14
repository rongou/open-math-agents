import Mathlib

namespace OMA.S_mo_203349

/-- A reproducing kernel on a real vector space `E` is a symmetric positive-semidefinite
kernel `κ : E → E → ℝ`. -/
structure IsReproducingKernel {E : Type*} (κ : E → E → ℝ) : Prop where
  symm : ∀ x y, κ x y = κ y x
  psd : ∀ (n : ℕ) (pts : Fin n → E) (c : Fin n → ℝ),
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, c i * c j * κ (pts i) (pts j)

/-- The diagonal value `α_κ(v_x, v_x)` of the symmetric 2-tensor induced by a kernel `κ`
via mixed directional differentiation along the curve `t ↦ x + t • v`. -/
noncomputable def alphaDiag {E : Type*} [AddCommGroup E] [Module ℝ E]
    (κ : E → E → ℝ) (x v : E) : ℝ :=
  deriv (fun s : ℝ => deriv (fun t : ℝ => κ (x + t • v) (x + s • v)) 0) 0

/-- Necessary condition for a section of `T^*M ⊙ T^*M` to have a smooth reproducing kernel
primitive: for any `C^2` reproducing kernel `κ` on a real vector space `E`, the induced
diagonal 2-tensor `α_κ` is positive semidefinite at every point and tangent vector. -/
theorem main :
    ∀ (E : Type) [AddCommGroup E] [Module ℝ E]
      (κ : E → E → ℝ),
      IsReproducingKernel κ →
      ∀ (x v : E),
        ContDiff ℝ 2 (fun p : ℝ × ℝ => κ (x + p.1 • v) (x + p.2 • v)) →
        0 ≤ alphaDiag κ x v := by
  sorry

end OMA.S_mo_203349
