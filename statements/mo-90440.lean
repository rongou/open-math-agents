import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Extrapolation on the `p`-Norm Sphere via the Exponential Map

For the `p`-norm unit sphere `M_p = { x ∈ ℝ^n | ∑ i, |x i|^p = 1 }`:
1. When `p ≥ 2`, the defining function `x ↦ ∑ i, |x i|^p` is `C^2` on `ℝ^n`
   (specifically `t ↦ |t|^p` has continuous second derivative `p * (p - 1) * |t|^(p - 2)`
   on `ℝ`) and its gradient at every point of `M_p` pairs with `x` to `p > 0`.
2. For `p = 2` (the Euclidean unit sphere `S^{n-1}`), the exponential map
   `exp_b(v)` along great-circle geodesics satisfies the geodesic equation
   `γ''(t) + ‖v‖^2 γ(t) = 0` on `S^{n-1}` with `γ(0) = b, γ'(0) = v`, and for any
   `a, b ∈ S^{n-1}` with `inner ℝ a b > -1`, there exists `v ∈ T_b S^{n-1}` such that
   `exp_b(-v) = a`, and the extrapolated point `c = exp_b(v)` is given in closed form
   by `c = (2 * inner ℝ a b) • b - a` (with `‖c‖ = 1` and `inner ℝ c b = inner ℝ a b`).
-/

namespace OMA.S_mo_90440

theorem main :
    (∀ p : ℝ, 2 ≤ p →
      ContDiff ℝ 2 (fun t : ℝ => |t| ^ p) ∧
      ∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin n)),
        (∑ i : Fin n, |x i| ^ p) = 1 →
        HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => ∑ i : Fin n, |y i| ^ p)
          (∑ i : Fin n, (p * |x i| ^ (p - 2) * x i) • EuclideanSpace.proj (𝕜 := ℝ) i) x ∧
        (∑ i : Fin n, (p * |x i| ^ (p - 2) * x i) * x i) = p) ∧
    (∀ (n : ℕ) (b v : EuclideanSpace ℝ (Fin n)),
      ‖b‖ = 1 → inner ℝ b v = 0 →
      let expMap (w : EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
        if ‖w‖ = 0 then b
        else Real.cos (‖w‖ * t) • b + (Real.sin (‖w‖ * t) / ‖w‖) • w
      (∀ t : ℝ, ‖expMap v t‖ = 1) ∧
      expMap v 0 = b ∧
      HasDerivAt (expMap v) v 0 ∧
      (∀ t : ℝ, HasDerivAt (fun s => deriv (expMap v) s) (-(‖v‖ ^ 2) • expMap v t) t)) ∧
    (∀ (n : ℕ) (a b : EuclideanSpace ℝ (Fin n)),
      ‖a‖ = 1 → ‖b‖ = 1 → -1 < inner ℝ a b →
      ∃ v : EuclideanSpace ℝ (Fin n),
        inner ℝ b v = 0 ∧
        (if ‖-v‖ = 0 then b
         else Real.cos ‖-v‖ • b + (Real.sin ‖-v‖ / ‖-v‖) • (-v)) = a ∧
        let c : EuclideanSpace ℝ (Fin n) :=
          if ‖v‖ = 0 then b
          else Real.cos ‖v‖ • b + (Real.sin ‖v‖ / ‖v‖) • v
        c = (2 * inner ℝ a b) • b - a ∧ ‖c‖ = 1 ∧ inner ℝ c b = inner ℝ a b) := by
  sorry

end OMA.S_mo_90440
