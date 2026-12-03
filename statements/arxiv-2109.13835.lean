import Mathlib

/-!
# Blow-downs of globally minimizing geodesics

Alejandro Bravo-Doddoli and Richard Montgomery, *Geodesics in Jet Space*,
Lemma 3.1 and Definition 3.1 in §3.2.
https://arxiv.org/abs/2109.13835

A globally minimizing geodesic parameterized by arc length preserves
distances between parameters. Carnot dilation scales distances by its
positive factor, which is the only property of the ambient group used here.
A blow-down is a locally uniform limit of the rescaled curves at scales
tending to infinity.
-/

open Filter

namespace OMA.S_arxiv_2109_13835

theorem main : ∀ {G : Type*} [MetricSpace G] (dilate : ℝ → G → G)
    (hdilate : ∀ a : ℝ, 0 < a → ∀ x y : G,
      dist (dilate a x) (dilate a y) = a * dist x y)
    (γ blowDown : ℝ → G) (hγ : Isometry γ)
    (scale : ℕ → ℝ) (hscale : ∀ n, 0 < scale n)
    (hlarge : Tendsto scale atTop atTop)
    (hlim : ∀ a b : ℝ,
      TendstoUniformlyOn (fun n t => dilate (scale n)⁻¹ (γ (scale n * t)))
        blowDown atTop (Set.Icc a b)),
    Isometry blowDown := by
  sorry

end OMA.S_arxiv_2109_13835
