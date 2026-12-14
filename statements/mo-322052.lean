import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Large time behavior for the Neumann problem for the heat equation

Source: https://mathoverflow.net/questions/322052
Credit: @yhay81

The question asks for conditions on the time-dependent Neumann boundary datum `g` of the heat
equation `u_t - Δu = 0` with `u(0, ·) = 0` (starting with the interior problem on a bounded
domain) that guarantee `u(t, ·)` remains bounded or converges as `t → ∞`, conjecturing a
condition on the time integral of `g`.

We formalize the exact flux-integral conservation law and the resulting necessary conditions
for the 1D interior Neumann heat equation on `[0, L]` with `u_x(t, L) = g_R(t)` and
`u_x(t, 0) = g_L(t)`:
1. For every `t : ℝ`, `∫_0^L u(t, x) dx = ∫_0^t (g_R(s) - g_L(s)) ds`.
2. If `|u(t, x)| ≤ C` for all `t ≥ 0` and `x ∈ [0, L]`, then
   `|∫_0^t (g_R(s) - g_L(s)) ds| ≤ C * L` for all `t ≥ 0`.
3. If `u(t, ·)` converges uniformly on `[0, L]` to a constant `c` as `t → ∞`, then
   `∫_0^t (g_R(s) - g_L(s)) ds → c * L` as `t → ∞`.
-/

namespace OMA.S_mo_322052

open Filter Set Topology

theorem main :
    ∀ (L : ℝ) (u ux uxx ut : ℝ → ℝ → ℝ) (gR gL : ℝ → ℝ),
      0 < L →
      Continuous (fun p : ℝ × ℝ => u p.1 p.2) →
      Continuous (fun p : ℝ × ℝ => ut p.1 p.2) →
      (∀ t : ℝ, Continuous (fun x : ℝ => uxx t x)) →
      Continuous gR →
      Continuous gL →
      (∀ t x : ℝ, HasDerivAt (fun s => u s x) (ut t x) t) →
      (∀ t x : ℝ, HasDerivAt (fun y => ux t y) (uxx t x) x) →
      (∀ t x : ℝ, ut t x = uxx t x) →
      (∀ x : ℝ, u 0 x = 0) →
      (∀ t : ℝ, ux t L = gR t ∧ ux t 0 = gL t) →
      (∀ t : ℝ,
        (∫ x in (0 : ℝ)..L, u t x) = ∫ s in (0 : ℝ)..t, (gR s - gL s)) ∧
      (∀ C : ℝ, (∀ t : ℝ, 0 ≤ t → ∀ x ∈ Icc (0 : ℝ) L, |u t x| ≤ C) →
        ∀ t : ℝ, 0 ≤ t → |∫ s in (0 : ℝ)..t, (gR s - gL s)| ≤ C * L) ∧
      (∀ c : ℝ,
        (∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ t : ℝ, T ≤ t → ∀ x ∈ Icc (0 : ℝ) L, |u t x - c| ≤ ε) →
        Tendsto (fun t : ℝ => ∫ s in (0 : ℝ)..t, (gR s - gL s)) atTop (𝓝 (c * L))) := by
  sorry

end OMA.S_mo_322052
