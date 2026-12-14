import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Linearization and parabolic maximum principle for derivatives of u_t = F(u, u_x, u_{xx}) on S¹ × [0, T]

Source: https://mathoverflow.net/questions/462249
Credit: @yhay81

The question asks why differentiating a 1D nonlinear parabolic PDE
`u_t = F(u, u_x, u_{xx})` on `S¹ × [0, T]` yields a linear parabolic PDE for the
spatial derivative `v = u_x`, and when this yields a uniform bound on `v`.

We formalize both steps:
1. Chain-rule linearization: if `u_t(x) = F(u(x), u_x(x), u_{xx}(x))` and `F` has
   total derivative `(F_u, F_q, F_p)`, then `v = u_x` satisfies the linear parabolic
   equation `v_t = F_p v_{xx} + F_q v_x + F_u v`.
2. Global parabolic maximum principle on `S¹ × [0, T]` (modeled by `P`-periodic
   functions on `ℝ × [0, T]`): if `v_t = a v_{xx} + b v_x + c v` with parabolicity
   `a ≥ 0`, upper bound `c ≤ M`, and initial bound `|v(x, 0)| ≤ K` (`K ≥ 0`), then
   `|v(x, t)| ≤ K * exp(M * t)` for all `x ∈ ℝ` and `t ∈ [0, T]`.
-/

namespace OMA.S_mo_462249

/-- Chain-rule linearization of `u_t = F(u, u_x, u_{xx})` together with the global
parabolic maximum principle `|v(x, t)| ≤ K * exp(M * t)` on `S¹ × [0, T]` for any
`P`-periodic solution of `v_t = a v_{xx} + b v_x + c v` with `a ≥ 0` and `c ≤ M`. -/
theorem main :
    (∀ (F : (ℝ × ℝ × ℝ) → ℝ) (u u_x u_xx u_xxx v_t : ℝ → ℝ) (x Fu Fq Fp : ℝ),
      HasFDerivAt F
        (Fu • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
          Fq • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
          Fp • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
        (u x, u_x x, u_xx x) →
      HasDerivAt u (u_x x) x →
      HasDerivAt u_x (u_xx x) x →
      HasDerivAt u_xx (u_xxx x) x →
      HasDerivAt (fun y => F (u y, u_x y, u_xx y)) (v_t x) x →
      v_t x = Fp * u_xxx x + Fq * u_xx x + Fu * u_x x) ∧
    (∀ (P T M K : ℝ) (v v_t v_x v_xx a b c : ℝ → ℝ → ℝ),
      0 < P → 0 ≤ T → 0 ≤ K →
      ContinuousOn (Function.uncurry v) (Set.univ ×ˢ Set.Icc 0 T) →
      (∀ x t, v (x + P) t = v x t) →
      (∀ x, ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun s => v x s) (v_t x t) t) →
      (∀ x, ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun y => v y t) (v_x x t) x) →
      (∀ x, ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun y => v_x y t) (v_xx x t) x) →
      (∀ x, ∀ t ∈ Set.Icc 0 T, 0 ≤ a x t) →
      (∀ x, ∀ t ∈ Set.Icc 0 T, c x t ≤ M) →
      (∀ x, ∀ t ∈ Set.Icc 0 T, v_t x t = a x t * v_xx x t + b x t * v_x x t + c x t * v x t) →
      (∀ x, |v x 0| ≤ K) →
      ∀ x, ∀ t ∈ Set.Icc 0 T, |v x t| ≤ K * Real.exp (M * t)) := by
  sorry

end OMA.S_mo_462249
