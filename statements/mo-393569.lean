import Mathlib

/-!
# Principal diagonals of octagon meet in a single point

Source: https://mathoverflow.net/questions/393569
Credit: @LordMike

'Claim. Given octagon circumscribed about an ellipse. If the vertices of the octagon lie on another
ellipse then its principal diagonals meet in a single point.'

Reading used here: the plane is `EuclideanSpace ℝ (Fin 2)` and an ellipse is the image of the unit
circle under an affine bijection of the plane (`f` gives the outer ellipse, `g` the inner one). The
octagon has eight distinct vertices `A i`, indexed cyclically by `ZMod 8`, all on the outer ellipse.
'Circumscribed about' the inner ellipse means that the ellipse lies in the octagon (in the convex hull
of its vertices; an octagon with its vertices on an ellipse is convex) and that every side line
`A i, A (i + 1)` is tangent to it, that is, meets it in exactly one point. The principal diagonals are
the four lines through opposite vertices `A i, A (i + 4)`; they meet in a single point `O`.
-/

namespace OMA.S_mo_393569

theorem main : ∀ (f g : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (A : ZMod 8 → EuclideanSpace ℝ (Fin 2)), A.Injective → (∀ i, A i ∈ f '' Metric.sphere 0 1) →
    g '' Metric.sphere 0 1 ⊆ convexHull ℝ (Set.range A) →
    (∀ i, ∃! p, p ∈ line[ℝ, A i, A (i + 1)] ∧ p ∈ g '' Metric.sphere 0 1) →
    ∃ O, ∀ i, O ∈ line[ℝ, A i, A (i + 4)] := by
  sorry

end OMA.S_mo_393569
