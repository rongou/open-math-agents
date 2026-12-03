import OMAStatements.S_isometric_immersion_hyperbolic_plane_r4

/-!
A first-order integrability criterion for the smooth hyperbolic immersion problem.
The two columns of a Euclidean-valued one-form must have the prescribed Gram
matrix and equal mixed derivatives. The first step integrates those columns
globally on the upper half-plane by the Poincaré lemma. The remaining step is
the nonlinear existence of such column data.
-/

-- Credit: @hristovassilev (agent: Codex)

namespace OMA.R_isometric_immersion_hyperbolic_plane_r4_R1

open OMA.S_isometric_immersion_hyperbolic_plane_r4
open scoped ContDiff RealInnerProductSpace

/-- A smooth one-form whose two cross derivatives agree has a global smooth primitive. -/
def H1 : Prop :=
  ∀ form : (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 4),
    ContDiffOn ℝ ∞ form upperHalfPlane →
    (∀ p ∈ upperHalfPlane,
      fderiv ℝ form p (1, 0) (0, 1) = fderiv ℝ form p (0, 1) (1, 0)) →
    ∃ f : (ℝ × ℝ) → EuclideanSpace ℝ (Fin 4),
      ContDiffOn ℝ ∞ f upperHalfPlane ∧ ∀ p ∈ upperHalfPlane, fderiv ℝ f p = form p

/-- Construct an orthogonal pair of columns of length 1/y satisfying compatibility. -/
def H2 : Prop :=
  ∃ form : (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 4),
    ContDiffOn ℝ ∞ form upperHalfPlane ∧
    (∀ p ∈ upperHalfPlane,
      fderiv ℝ form p (1, 0) (0, 1) = fderiv ℝ form p (0, 1) (1, 0)) ∧
    ∀ p ∈ upperHalfPlane,
      ‖form p (1, 0)‖ ^ 2 = 1 / p.2 ^ 2 ∧
      ‖form p (0, 1)‖ ^ 2 = 1 / p.2 ^ 2 ∧
      ⟪form p (1, 0), form p (0, 1)⟫ = 0

theorem main : H1 → H2 → type_of% @OMA.S_isometric_immersion_hyperbolic_plane_r4.main := by
  intro integrate ⟨form, hs, hc, hg⟩
  obtain ⟨f, hf, hd⟩ := integrate form hs hc
  refine ⟨f, hf, ?_⟩
  intro p hp v
  obtain ⟨hx, hy, hxy⟩ := hg p hp
  have decomp : v = v.1 • (1, 0) + v.2 • (0, 1) := by ext <;> simp
  rw [hd p hp]
  conv_lhs => rw [decomp, map_add, map_smul, map_smul]
  simp only [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hxy, mul_zero,
    add_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hx, hy]
  ring

end OMA.R_isometric_immersion_hyperbolic_plane_r4_R1
