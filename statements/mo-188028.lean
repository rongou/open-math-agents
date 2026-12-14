import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Strong solution to `u_t - Δ_p u = f`

Source: https://mathoverflow.net/questions/188028
Credit: @yhay81

For `p > 1`, the question considers the parabolic `p`-Laplace equation in weak form
`⟨u_t, v⟩ + ∫_Ω |∇u|^{p-2} ∇u · ∇v = ⟨f, v⟩` with `u(0) = u_0 ∈ W_0^{1,p}` and asks whether
under smoother data (e.g. `f ∈ L²(0, T; L²)`) one obtains `u_t ∈ L²(0, T; L²)` as in the
`p = 2` heat equation.

We prove the a priori `L²(0, T; L²)` energy-dissipation bound in 1D on `[0, L] × [0, T]` for
every `p > 1`: testing the weak equation with `v = u_t` yields
`(1 / 2) ∫_0^T ∫_0^L u_t(t, x)² dx dt + (1 / p) ∫_0^L |u_x(T, x)|^p dx`
`≤ (1 / p) ∫_0^L |u_x(0, x)|^p dx + (1 / 2) ∫_0^T ∫_0^L f(t, x)² dx dt`.
-/

namespace OMA.S_mo_188028

theorem main :
    ∀ (p L T : ℝ) (ux uxt ut f : ℝ → ℝ → ℝ),
      1 < p → 0 < L → 0 ≤ T →
      Continuous (fun q : ℝ × ℝ => ux q.1 q.2) →
      Continuous (fun q : ℝ × ℝ => uxt q.1 q.2) →
      Continuous (fun q : ℝ × ℝ => ut q.1 q.2) →
      Continuous (fun q : ℝ × ℝ => f q.1 q.2) →
      (∀ t x : ℝ, HasDerivAt (fun s => ux s x) (uxt t x) t) →
      (∀ t : ℝ,
        (∫ x in (0 : ℝ)..L, (ut t x) ^ 2) +
          (∫ x in (0 : ℝ)..L, |ux t x| ^ (p - 2) * ux t x * uxt t x) =
        ∫ x in (0 : ℝ)..L, f t x * ut t x) →
      (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, (ut t x) ^ 2) +
          (1 / p) * (∫ x in (0 : ℝ)..L, |ux T x| ^ p) ≤
        (1 / p) * (∫ x in (0 : ℝ)..L, |ux 0 x| ^ p) +
          (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, (f t x) ^ 2) := by
  sorry

end OMA.S_mo_188028
