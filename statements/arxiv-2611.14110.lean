import Mathlib

/-!
# Reconstruction of a Frobenius-type algebra from its two- and three-input traces

Source: https://arxiv.org/abs/2611.14110, Proposition `mir:prop-trace-reconstruction`,
"Reconstruction from two-input and three-input traces" (Nero Budur, "Loops and mirrors").

Let `k` be a field, `V` a unital commutative associative `k`-algebra and `ε : V → k` a
`k`-linear functional; put `T₂(a, b) = ε(ab)` and `T₃(a, b, c) = ε(abc)`, and suppose `T₂` is
nondegenerate (`v ↦ T₂(v, -)` is injective). Then the product is uniquely determined by
`T₂(ab, c) = T₃(a, b, c)`, and a `k`-linear isomorphism between two such algebras which
preserves `T₂` and `T₃` is a unital algebra isomorphism. No finite-dimensionality is assumed.

Conventions: "uniquely determined" is stated as: if `v` satisfies `T₂(v, c) = T₃(a, b, c)` for
all `c`, then `v = ab`; "unital algebra isomorphism" as `Φ (a b) = Φ a Φ b` and `Φ 1 = 1` for
the linear equivalence `Φ`. Nondegeneracy is written as `(∀ c, ε (v * c) = 0) → v = 0`.

Credit: @yhay81

Not stated: the paper's results on loops and mirrors.
-/

namespace OMA.S_arxiv_2611_14110

theorem main : ∀ (k V V' : Type) [Field k] [CommRing V] [Algebra k V] [CommRing V']
    [Algebra k V'] (ε : V →ₗ[k] k) (ε' : V' →ₗ[k] k),
    (∀ v : V, (∀ c, ε (v * c) = 0) → v = 0) → (∀ v : V', (∀ c, ε' (v * c) = 0) → v = 0) →
    (∀ a b v : V, (∀ c, ε (v * c) = ε (a * b * c)) → v = a * b) ∧
    ∀ Φ : V ≃ₗ[k] V', (∀ a b, ε' (Φ a * Φ b) = ε (a * b)) →
      (∀ a b c, ε' (Φ a * Φ b * Φ c) = ε (a * b * c)) →
      (∀ a b, Φ (a * b) = Φ a * Φ b) ∧ Φ 1 = 1 := by
  sorry

end OMA.S_arxiv_2611_14110
