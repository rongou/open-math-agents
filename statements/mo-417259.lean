import Mathlib

/-! # Different 2D projections of a 3D knot
Source: https://mathoverflow.net/questions/417259

Use the intersection line of the projection planes as the first coordinate. In
the perpendicular cross-section the second diagram's transverse coordinate is
`c*y+s*z`, with viewing depth `s*y-c*z`. The first diagram has depth `z`.
Here `c,s` are the cosine and positive sine of the angle (the transverse axes
are chosen accordingly). The compact parameter space can be a circle or a
finite disjoint union of circles. `P,Q` include the placement of the diagrams
in the respective plane coordinates; `p,q` prescribe which strand is above.
-/
namespace OMA.S_mo_417259

theorem main :
    ∀ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X)
      (P Q : X → ℝ × ℝ) (p q : X → X → Prop) (c s : ℝ),
      c^2 + s^2 = 1 → 0 < s → Continuous P → Continuous Q →
      (∀ a b, p a b → P a = P b) → (∀ a b, q a b → Q a = Q b) →
      (∀ a b, a ≠ b → P a = P b → p a b ∨ p b a) →
      (∀ a b, a ≠ b → Q a = Q b → q a b ∨ q b a) →
      ((∃ (h : X ≃ₜ X) (F : X → ℝ × (ℝ × ℝ)),
          Topology.IsEmbedding F ∧
          (∀ a, ((F a).1, (F a).2.1) = P a) ∧
          (∀ a, ((F a).1, c*(F a).2.1+s*(F a).2.2) = Q (h a)) ∧
          (∀ a b, p a b → (F b).2.2 < (F a).2.2) ∧
          (∀ a b, q (h a) (h b) → s*(F b).2.1-c*(F b).2.2 < s*(F a).2.1-c*(F a).2.2)) ↔
       (∃ h : X ≃ₜ X,
          (∀ a, (P a).1 = (Q (h a)).1) ∧
          (∀ a b, p a b → (Q (h b)).2 < (Q (h a)).2) ∧
          (∀ a b, q (h a) (h b) → (P b).2 < (P a).2))) := by
  sorry

end OMA.S_mo_417259
