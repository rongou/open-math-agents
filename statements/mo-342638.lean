import Mathlib

/-!
# Large-scale projected minimum-eigenvalue computations

Source: David Rosen, https://mathoverflow.net/questions/342638 (CC BY-SA 4.0).
Mathematical reference: Meiling Wang and Yong Xia, arXiv:2609.18538 (2026),
Theorem 3 and Section 3 on the quadratic penalty path.
Formalization: @thomasharvey94.

The smallest eigenvalue of H restricted by orthogonal compression to ker A
is approximated from below by the smallest eigenvalue of H + t A* A. The
matrix-vector product is x ↦ H x + t A* (A x). The statement covers redundant
constraints and records a finite-penalty error bound. The null space must
contain a nonzero vector for its unit-sphere minimum to exist.
-/

namespace OMA.S_mo_342638
open Set Metric Filter
open scoped InnerProductSpace Topology

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

noncomputable def sphereMin (f : E → ℝ) : ℝ := sInf (f '' sphere (0:E) 1)

noncomputable def energy (H : E →L[ℝ] E) (x : E) : ℝ := ⟪H x,x⟫_ℝ

noncomputable def constrained (H : E →L[ℝ] E) (K : Submodule ℝ E) : ℝ :=
  sphereMin (fun k : K => energy H (k:E))

noncomputable def penalized {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (H : E →L[ℝ] E) (A : E →L[ℝ] F) (t : ℝ) : ℝ :=
  sphereMin (fun x => energy H x+t*‖A x‖^2)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

noncomputable def penaltyOperator (H : E →L[ℝ] E) (A : E →L[ℝ] F) (t:ℝ) : E →L[ℝ] E :=
  H+t • (A.adjoint.comp A)

noncomputable def compression (H : E →L[ℝ] E) (K : Submodule ℝ E) : K →L[ℝ] K :=
  K.orthogonalProjectionOnto.comp (H.comp K.subtypeL)

def IsLeastEigenvalue (T : E →L[ℝ] E) (m:ℝ) : Prop :=
  (∃ x:E, ‖x‖=1 ∧ T x=m • x) ∧ ∀ (a:ℝ) (x:E), x≠0 → T x=a • x → m≤a

theorem main : ∀ (H : E →L[ℝ] E) (A : E →L[ℝ] F), IsSelfAdjoint H →
    let K := LinearMap.ker A.toLinearMap
    K≠⊥ →
      IsLeastEigenvalue (compression H K) (constrained H K) ∧
      (∀ t : ℝ, IsLeastEigenvalue (penaltyOperator H A t) (penalized H A t)) ∧
      Monotone (penalized H A) ∧
      Tendsto (penalized H A) atTop (𝓝 (constrained H K)) ∧
      (∃ σ : ℝ, 0<σ ∧ ∀ u ∈ Kᗮ, σ*‖u‖≤‖A u‖) ∧
      ∀ σ t : ℝ, 0<σ → (∀ u ∈ Kᗮ, σ*‖u‖≤‖A u‖) → 0<t*σ^2-2*‖H‖ →
        penalized H A t≤constrained H K ∧
        constrained H K≤penalized H A t+‖H‖^2/(t*σ^2-2*‖H‖) := by
  sorry

end OMA.S_mo_342638
