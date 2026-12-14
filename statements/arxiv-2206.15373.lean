import Mathlib

namespace OMA.S_arxiv_2206_15373

open MeasureTheory
open scoped RealInnerProductSpace

private abbrev E := EuclideanSpace ℝ (Fin 4)
private abbrev Space := E × E

private noncomputable def fourier (f : SchwartzMap Space ℝ) (w : Space) : ℂ :=
  ∫ z : Space, (f z : ℂ) * Complex.exp
    (-2 * (Real.pi : ℂ) * Complex.I *
      ((⟪z.1, w.1⟫ + ⟪z.2, w.2⟫ : ℝ) : ℂ))

private def inD4 (x : E) : Prop :=
  ∃ a : Fin 4 → ℤ, Even (∑ i, a i) ∧ ∀ i, x i = (a i : ℝ)

private def inDualD4 (x : E) : Prop :=
  ∀ y : E, inD4 y → ∃ k : ℤ, ⟪x, y⟫ = (k : ℝ)

private def latticeLength (x : E) : Prop :=
  x = 0 ∨ Real.sqrt 2 ≤ ‖x‖

/-- Conjecture 6.1 of Cohn, de Laat, and Salmon (https://arxiv.org/abs/2206.15373).
A Schwartz function attains the lattice three-point packing bound
for D₄. The complementary-slackness vanishing conditions apply away
from the origin, whose two values are specified separately. -/
theorem main :
    ∃ f : SchwartzMap Space ℝ,
      f 0 = 1 ∧ fourier f 0 = 4 ∧
      (∀ z : Space, z ≠ 0 → latticeLength z.1 → latticeLength z.2 →
        latticeLength (z.1 + z.2) → latticeLength (z.1 - z.2) → f z ≤ 0) ∧
      (∀ w : Space, 0 ≤ (fourier f w).re ∧ (fourier f w).im = 0) ∧
      (∀ z : Space, z ≠ 0 → inD4 z.1 → inD4 z.2 → f z = 0) ∧
      (∀ w : Space, w ≠ 0 → inDualD4 w.1 → inDualD4 w.2 → fourier f w = 0) := by
  sorry

end OMA.S_arxiv_2206_15373
