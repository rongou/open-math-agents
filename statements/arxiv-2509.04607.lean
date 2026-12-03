import Mathlib

/-!
# Index ratios along a quotient of smaller rank tend to zero

Source: https://arxiv.org/abs/2509.04607, Lemma 6.2 (Donu Arapura, "Euler characteristics of
Kollár-hyperbolic varieties")

Let `Λ` be a lattice with a decreasing chain of finite-index subgroups `Γ¹ ⊃ Γ² ⊃ ⋯` whose
intersection is `0`, and let `p : Λ → Ξ` be a quotient lattice with `rank Ξ < rank Λ`. Then
`[Ξ : p(Γⁿ)] / [Λ : Γⁿ] → 0` as `n → ∞`.

Modelling notes: a lattice is modelled as a finitely generated free abelian group (an additive
commutative group that is a free and finite `ℤ`-module), with rank `Module.finrank ℤ`; the
quotient map `p` is a surjective additive group homomorphism. Indices are
`AddSubgroup.index`, and the ratio is taken in `ℝ`. The chain is indexed by `ℕ`.
-/

namespace OMA.S_arxiv_2509_04607

/-- Lemma 6.2: the ratio `[Ξ : p(Γⁿ)] / [Λ : Γⁿ]` tends to `0`. -/
theorem main :
    ∀ (Λ Ξ : Type) [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
      [AddCommGroup Ξ] [Module.Free ℤ Ξ] [Module.Finite ℤ Ξ]
      (p : Λ →+ Ξ), Function.Surjective p →
      Module.finrank ℤ Ξ < Module.finrank ℤ Λ →
      ∀ Γ : ℕ → AddSubgroup Λ, Antitone Γ → (∀ n, (Γ n).FiniteIndex) → ⨅ n, Γ n = ⊥ →
      Filter.Tendsto (fun n => ((Γ n).map p).index / ((Γ n).index : ℝ))
        Filter.atTop (nhds 0) := by
  sorry

end OMA.S_arxiv_2509_04607
