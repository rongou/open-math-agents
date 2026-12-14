import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Reduction of half-space Dirichlet wave IBVP to whole-space inhomogeneous wave equation

Source: https://mathoverflow.net/questions/256551

The asker considers a homogeneous wave/elasticity initial-boundary value problem on the
half-space `z > 0` with zero initial data (`σ|_{t=0} = 0`, `∂_t σ|_{t=0} = 0`) and inhomogeneous
Dirichlet boundary data `σ|_{z=0} = f`, and asks how to transform it into a whole-space
inhomogeneous problem so that the Fourier transform can be applied.

As explained in the comment, this proceeds in two steps:
1. Subtract a smooth lifting `τ` satisfying `τ|_{z=0} = f` and zero initial data, so that
   `w = σ - τ` satisfies homogeneous Dirichlet boundary data `w|_{z=0} = 0` and the
   inhomogeneous wave equation `∂_{tt} w = c² ∂_{zz} w + g` with forcing
   `g = c² ∂_{zz} τ - ∂_{tt} τ`.
2. Extend `w` and `g` oddly across `z = 0` (`oddExt h t z = h t z` for `z ≥ 0`, `-h t (-z)` for
   `z < 0`). Then `oddExt w` satisfies zero initial data on all of `ℝ`, agrees with `σ - τ` on
   `z ≥ 0`, and solves the whole-space inhomogeneous wave equation
   `∂_{tt} (oddExt w) = c² ∂_{zz} (oddExt w) + oddExt g` for all `z ≠ 0`, and also smoothly
   across `z = 0` whenever the compatibility condition `g(t, 0) = 0` holds.

Credit: @yhay81

Not stated: the 3D vector-valued linear elasticity system `A(D_x, D_y, D_z)` or the construction
of the lifting `τ` from boundary data `f`.
-/

namespace OMA.S_mo_256551

noncomputable def oddExt (h : ℝ → ℝ → ℝ) (t z : ℝ) : ℝ :=
  if 0 ≤ z then h t z else -h t (-z)

noncomputable def evenExt (h : ℝ → ℝ → ℝ) (t z : ℝ) : ℝ :=
  if 0 ≤ z then h t z else h t (-z)

theorem main :
    ∀ (c : ℝ) (σ σ_t σ_tt σ_z σ_zz τ τ_t τ_tt τ_z τ_zz : ℝ → ℝ → ℝ) (f : ℝ → ℝ),
      c ≠ 0 →
      (∀ t z, 0 ≤ z → HasDerivAt (fun s => σ s z) (σ_t t z) t) →
      (∀ t z, 0 ≤ z → HasDerivAt (fun s => σ_t s z) (σ_tt t z) t) →
      (∀ t z, 0 ≤ z → HasDerivAt (fun y => σ t y) (σ_z t z) z) →
      (∀ t z, 0 ≤ z → HasDerivAt (fun y => σ_z t y) (σ_zz t z) z) →
      (∀ t z, 0 ≤ z → HasDerivAt (fun s => τ s z) (τ_t t z) t) →
      (∀ t z, 0 ≤ z → HasDerivAt (fun s => τ_t s z) (τ_tt t z) t) →
      (∀ t z, 0 ≤ z → HasDerivAt (fun y => τ t y) (τ_z t z) z) →
      (∀ t z, 0 ≤ z → HasDerivAt (fun y => τ_z t y) (τ_zz t z) z) →
      (∀ t z, 0 ≤ z → σ_tt t z = c ^ 2 * σ_zz t z) →
      (∀ z, 0 ≤ z → σ 0 z = 0 ∧ σ_t 0 z = 0) →
      (∀ z, 0 ≤ z → τ 0 z = 0 ∧ τ_t 0 z = 0) →
      (∀ t, σ t 0 = f t ∧ τ t 0 = f t) →
      let w : ℝ → ℝ → ℝ := fun t z => σ t z - τ t z
      let w_t : ℝ → ℝ → ℝ := fun t z => σ_t t z - τ_t t z
      let w_tt : ℝ → ℝ → ℝ := fun t z => σ_tt t z - τ_tt t z
      let w_z : ℝ → ℝ → ℝ := fun t z => σ_z t z - τ_z t z
      let w_zz : ℝ → ℝ → ℝ := fun t z => σ_zz t z - τ_zz t z
      let g : ℝ → ℝ → ℝ := fun t z => c ^ 2 * τ_zz t z - τ_tt t z
      (∀ t z, 0 ≤ z → oddExt w t z = σ t z - τ t z) ∧
      (∀ t, oddExt w t 0 = 0) ∧
      (∀ z, oddExt w 0 z = 0 ∧ HasDerivAt (fun s => oddExt w s z) 0 0) ∧
      (∀ t z, z ≠ 0 →
        HasDerivAt (fun s => oddExt w s z) (oddExt w_t t z) t ∧
        HasDerivAt (fun s => oddExt w_t s z) (oddExt w_tt t z) t ∧
        HasDerivAt (fun y => oddExt w t y) (evenExt w_z t z) z ∧
        HasDerivAt (fun y => evenExt w_z t y) (oddExt w_zz t z) z ∧
        oddExt w_tt t z = c ^ 2 * oddExt w_zz t z + oddExt g t z) ∧
      (∀ t, g t 0 = 0 →
        HasDerivAt (fun y => oddExt w t y) (evenExt w_z t 0) 0 ∧
        HasDerivAt (fun y => evenExt w_z t y) 0 0 ∧
        oddExt w_tt t 0 = c ^ 2 * 0 + oddExt g t 0) := by
  sorry

end OMA.S_mo_256551
