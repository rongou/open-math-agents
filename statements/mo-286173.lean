import Mathlib

/-!
# Sharp power decay for a density with bounded logarithmic derivative

MathOverflow 286173 asks how slowly the characteristic function of a C¹
probability density can decay under the constraint |f′| ≤ εf.
Every such density satisfies |t| |φ(t)| → 0 as |t| → ∞.
For every positive ε there is one strictly positive C¹ probability density
satisfying the constraint for which |φ(t)| fails every bound O(t^(−1−δ)),
δ > 0. We use the Fourier convention exp(−2πitx). A sign change and a
constant rescaling of frequency give the usual probability convention.

Question by CC95 (2017). https://mathoverflow.net/questions/286173/
Lean formalization by @jh005479-sudo using Mathlib.
-/

noncomputable section
namespace OMA.S_mo_286173
open Real Filter MeasureTheory Set
open scoped FourierTransform Topology

theorem main :
    (∀ (f : ℝ → ℝ) (ε : ℝ), ContDiff ℝ 1 f → Integrable f →
      (∀ x, |deriv f x| ≤ ε * |f x|) →
      Tendsto (fun t : ℝ => |t| * ‖𝓕 (fun x : ℝ => (f x : ℂ)) t‖) (cocompact ℝ) (𝓝 0)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ f : ℝ → ℝ, ContDiff ℝ 1 f ∧ Integrable f ∧ (∫ x, f x) = 1 ∧
      (∀ x, 0 < f x) ∧ (∀ x, |deriv f x| ≤ ε*f x) ∧
      ∀ δ : ℝ, 0 < δ → ∀ M T : ℝ, ∃ t : ℝ, T ≤ t ∧
        M < t^(1+δ) * ‖𝓕 (fun x : ℝ => (f x : ℂ)) t‖) := by
  sorry

end OMA.S_mo_286173
