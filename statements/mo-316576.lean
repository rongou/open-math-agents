import Mathlib

/-! # Numerical instability of the axis-angle representation of rotations in 3D
Source: https://mathoverflow.net/questions/316576 -/
namespace OMA.S_mo_316576

noncomputable def Rx (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, Real.cos t, -Real.sin t; 0, Real.sin t, Real.cos t]

noncomputable def Ry (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos t, 0, Real.sin t; 0, 1, 0; -Real.sin t, 0, Real.cos t]

/-- No choice of inlier cost or axis estimator can guarantee uniformly accurate axes
under arbitrarily small measurement errors. The same point-pair data (here with
observed images `p`) fit two proper rotations of the same nonzero angle. Even an
estimator given that exact angle cannot guarantee an unoriented axis error strictly
less than 45 degrees: squared cosine against at least one true axis is at most 1/2. -/
theorem main : ∀ (n : ℕ) (p : Fin n → Fin 3 → ℝ) (ε : ℝ), 0 < ε →
    ∀ estimate : (Fin n → (Fin 3 → ℝ) × (Fin 3 → ℝ)) → ℝ → (Fin 3 → ℝ),
    (∀ d t, ∑ j, (estimate d t j)^2 = 1) →
    ∃ t : ℝ, 0 < t ∧ t < Real.pi ∧
      (Rx t).transpose * Rx t = 1 ∧ (Rx t).det = 1 ∧
      (Ry t).transpose * Ry t = 1 ∧ (Ry t).det = 1 ∧
      (∀ v, (Rx t).mulVec v = v ↔ v 1 = 0 ∧ v 2 = 0) ∧
      (∀ v, (Ry t).mulVec v = v ↔ v 0 = 0 ∧ v 2 = 0) ∧
      (∀ i j : Fin 3, |Rx t i j - Ry t i j| < ε) ∧
      (∀ i : Fin n, (∑ j, ((Rx t).mulVec (p i) j - p i j)^2) < ε^2 ∧
                    (∑ j, ((Ry t).mulVec (p i) j - p i j)^2) < ε^2) ∧
      (let u := estimate (fun i => (p i, p i)) t
       (u 0)^2 ≤ 1/2 ∨ (u 1)^2 ≤ 1/2) := by sorry
end OMA.S_mo_316576
