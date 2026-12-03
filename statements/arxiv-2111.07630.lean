import Mathlib

/-!
# Pointwise identity for the Dirichlet energy of a map into the sphere

Source: https://arxiv.org/abs/2111.07630, identity (2.3) in the proof of Lemma 2.1 (Bin Deng,
Liming Sun and Jun-cheng Wei, Quantitative stability of harmonic maps from R^2 to S^2 with a
higher degree)

For a map `u : R^2 → S^2` the paper uses the pointwise identity
`|∇u|² ± 2 u·(u_x × u_y) = |u_x ∓ u × u_y|²`, with upper signs paired together and lower signs
paired together. It is a pointwise statement about vectors in `R^3`: the paper does not list the
hypotheses explicitly, but it needs `|u| = 1` and `u ⊥ u_y` (the latter follows from
differentiating `|u|² = 1`), so that `|u × u_y| = |u_y|`.

Modelling: the value `u`, and the partial derivatives `u_x = a`, `u_y = b`, are vectors in
`Fin 3 → ℝ`, with Mathlib's cross product `⨯₃` and dot product `⬝ᵥ`; `|∇u|² = |a|² + |b|²` and
`|v|² = v ⬝ᵥ v`. Both sign choices are stated. The integrated consequence (the energy bound of
Lemma 2.1) is not stated here.
-/

namespace OMA.S_arxiv_2111_07630

open Matrix

theorem main : ∀ u a b : Fin 3 → ℝ, u ⬝ᵥ u = 1 → u ⬝ᵥ b = 0 →
    (a ⬝ᵥ a + b ⬝ᵥ b + 2 * (u ⬝ᵥ (a ⨯₃ b)) = (a - u ⨯₃ b) ⬝ᵥ (a - u ⨯₃ b)) ∧
    (a ⬝ᵥ a + b ⬝ᵥ b - 2 * (u ⬝ᵥ (a ⨯₃ b)) = (a + u ⨯₃ b) ⬝ᵥ (a + u ⨯₃ b)) := by
  sorry

end OMA.S_arxiv_2111_07630
