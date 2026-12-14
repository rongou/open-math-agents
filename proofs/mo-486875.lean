import OMAStatements.S_mo_486875

open OMA.S_mo_486875

namespace OMA.P_mo_486875

theorem part1 (u : ℝ → ℝ) (hu : Differentiable ℝ u) (hdu : Differentiable ℝ (deriv u)) (x : ℝ) :
    Real.exp (u x) * deriv (deriv (fun t => Real.exp (u t))) x -
        deriv (fun t => Real.exp (u t)) x ^ 2 =
      Real.exp (u x) ^ 2 * deriv (deriv u) x := by
  have h1 : deriv (fun t => Real.exp (u t)) = fun t => Real.exp (u t) * deriv u t := by
    funext t
    exact (hu t).hasDerivAt.exp.deriv
  rw [h1]
  have h2 : HasDerivAt (fun t => Real.exp (u t) * deriv u t)
      (Real.exp (u x) * deriv u x * deriv u x + Real.exp (u x) * deriv (deriv u) x) x :=
    ((hu x).hasDerivAt.exp).mul (hdu x).hasDerivAt
  rw [h2.deriv]
  ring

end OMA.P_mo_486875

theorem OMA.solution : type_of% @OMA.S_mo_486875.main := by
  refine ⟨OMA.P_mo_486875.part1, ?_⟩
  intro c₀ c₁ x
  have hd : deriv (fun t : ℝ => c₁ * t + c₀) = fun _ => c₁ := by
    funext t
    exact ((hasDerivAt_id t).const_mul c₁ |>.add_const c₀).deriv.trans (by simp)
  have hu : Differentiable ℝ (fun t : ℝ => c₁ * t + c₀) := by fun_prop
  have hdu : Differentiable ℝ (deriv (fun t : ℝ => c₁ * t + c₀)) := by
    rw [hd]; fun_prop
  have h := OMA.P_mo_486875.part1 (fun t : ℝ => c₁ * t + c₀) hu hdu x
  rw [h, hd]
  simp
