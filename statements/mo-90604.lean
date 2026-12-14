import Mathlib

namespace OMA.S_mo_90604

/-- Any two linear orders over a topological space `X` (modeled as local homeomorphisms
`p₀ : L₀ → X`, `p₁ : L₁ → X` with nonempty linearly ordered fibers) are concordant:
there exists a local homeomorphism `p : L → X × Set.Icc (0 : ℝ) 1` with nonempty
linearly ordered fibers whose restriction over `X × {0}` is order-isomorphic on every
fiber to `L₀` and whose restriction over `X × {1}` is order-isomorphic on every fiber
to `L₁`. -/
theorem main :
    ∀ (X L₀ L₁ : Type) [TopologicalSpace X] [TopologicalSpace L₀] [TopologicalSpace L₁]
      (p₀ : L₀ → X) (p₁ : L₁ → X),
      IsLocalHomeomorph p₀ → IsLocalHomeomorph p₁ →
      (∀ x : X, Nonempty { y : L₀ // p₀ y = x }) →
      (∀ x : X, Nonempty { y : L₁ // p₁ y = x }) →
      ∀ (hlo₀ : ∀ x : X, LinearOrder { y : L₀ // p₀ y = x })
        (hlo₁ : ∀ x : X, LinearOrder { y : L₁ // p₁ y = x }),
      ∃ (L : Type) (_ : TopologicalSpace L) (p : L → X × Set.Icc (0 : ℝ) 1),
        IsLocalHomeomorph p ∧
        (∀ q, Nonempty { y : L // p y = q }) ∧
        ∃ (hlo : ∀ q, LinearOrder { y : L // p y = q }),
          (∀ x : X, Nonempty (@OrderIso { y : L // p y = (x, ⟨0, by norm_num⟩) }
            { y : L₀ // p₀ y = x } (hlo (x, ⟨0, by norm_num⟩)).toLE (hlo₀ x).toLE)) ∧
          (∀ x : X, Nonempty (@OrderIso { y : L // p y = (x, ⟨1, by norm_num⟩) }
            { y : L₁ // p₁ y = x } (hlo (x, ⟨1, by norm_num⟩)).toLE (hlo₁ x).toLE)) := by
  sorry

end OMA.S_mo_90604
