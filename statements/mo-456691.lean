import Mathlib

/-!
# The image of `(x, y) ↦ (x, xy)` is not locally closed

Source: https://mathoverflow.net/questions/456691, comment on the question by
R. van Dobben de Bruyn: "It is not true in general that the image of a morphism of
`k`-varieties is locally closed; for instance the image of `𝐀² → 𝐀²` given by
`(x, y) ↦ (x, xy)` is `D(x) ∪ {(0, 0)}`. Chevalley's theorem says that the image is
constructible, but in this example it doesn't carry a scheme structure."
Credit: @yhay81

Formal version on real points with the Euclidean topology: the image `S` of
`ℝ × ℝ → ℝ × ℝ, (x, y) ↦ (x, x y)` equals `{(a, b) | a ≠ 0} ∪ {(0, 0)}`, and `S` is not
locally closed (not the intersection of an open and a closed set).

Not stated here: the Zariski-topology version over an arbitrary field, Chevalley's theorem,
and the question about scheme structures on GIT orbits.
-/

namespace OMA.S_mo_456691

/-- The image of `(x, y) ↦ (x, x y)` is `D(x) ∪ {(0,0)}` and is not locally closed. -/
theorem main :
    Set.range (fun p : ℝ × ℝ => (p.1, p.1 * p.2)) = {q : ℝ × ℝ | q.1 ≠ 0} ∪ {((0 : ℝ), (0 : ℝ))} ∧
    ¬ IsLocallyClosed (Set.range (fun p : ℝ × ℝ => (p.1, p.1 * p.2))) := by
  sorry

end OMA.S_mo_456691
