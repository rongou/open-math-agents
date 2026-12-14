import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Well-posedness for linear transport equations with fractional diffusion term

Source: https://mathoverflow.net/questions/480054
Credit: @yhay81

The question asks for techniques to establish well-posedness of the linear transport equation
with fractional diffusion `u_t + V · ∇u = -(-Δ)^s u`, and comment [1] points to energy
estimates, which apply for every `s > 0` (including `s < 1/2`).

We formalize the `L²` energy estimate and uniqueness in 1D on `[0, L]` (`L > 0`) for any
dissipative diffusion term `Au` (`∫_0^L u(t, x) Au(t, x) dx ≥ 0`, modeling `(-Δ)^s u`) and
velocity field `V` with `|V'(x)| ≤ M` and vanishing boundary flux `V(L) u(t, L)² = V(0) u(t, 0)²`:
1. The `L²` energy `E(t) = ∫_0^L u(t, x)² dx` satisfies
   `E'(t) = ∫_0^L V'(x) u(t, x)² dx - 2 ∫_0^L u(t, x) Au(t, x) dx ≤ M E(t)`.
2. Grönwall's inequality gives `E(t) ≤ exp(M t) E(0)` for all `t ≥ 0` (in particular `L²`
   contraction when `M = 0`, and uniqueness `u(0, ·) = 0 → E(t) = 0` for all `t ≥ 0`).
-/

namespace OMA.S_mo_480054

open Set

theorem main :
    ∀ (L M : ℝ) (u ux ut Au : ℝ → ℝ → ℝ) (V V' : ℝ → ℝ),
      0 < L → 0 ≤ M →
      Continuous (fun q : ℝ × ℝ => u q.1 q.2) →
      Continuous (fun q : ℝ × ℝ => ut q.1 q.2) →
      (∀ t : ℝ, Continuous (fun x : ℝ => ux t x)) →
      (∀ t : ℝ, Continuous (fun x : ℝ => Au t x)) →
      Continuous V →
      Continuous V' →
      (∀ t x : ℝ, HasDerivAt (fun s => u s x) (ut t x) t) →
      (∀ t x : ℝ, HasDerivAt (fun y => u t y) (ux t x) x) →
      (∀ x : ℝ, HasDerivAt V (V' x) x) →
      (∀ x ∈ Icc (0 : ℝ) L, |V' x| ≤ M) →
      (∀ t : ℝ, V L * (u t L) ^ 2 = V 0 * (u t 0) ^ 2) →
      (∀ t : ℝ, 0 ≤ ∫ x in (0 : ℝ)..L, u t x * Au t x) →
      (∀ t x : ℝ, ut t x + V x * ux t x = -Au t x) →
      (∀ t : ℝ,
        HasDerivAt (fun s => ∫ x in (0 : ℝ)..L, (u s x) ^ 2)
          ((∫ x in (0 : ℝ)..L, V' x * (u t x) ^ 2) -
            2 * (∫ x in (0 : ℝ)..L, u t x * Au t x)) t ∧
        deriv (fun s => ∫ x in (0 : ℝ)..L, (u s x) ^ 2) t ≤
          M * (∫ x in (0 : ℝ)..L, (u t x) ^ 2)) ∧
      (∀ t : ℝ, 0 ≤ t →
        (∫ x in (0 : ℝ)..L, (u t x) ^ 2) ≤
          Real.exp (M * t) * (∫ x in (0 : ℝ)..L, (u 0 x) ^ 2)) := by
  sorry

end OMA.S_mo_480054
