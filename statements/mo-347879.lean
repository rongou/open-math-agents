import Mathlib

namespace OMA.S_mo_347879

/-- In MO 347879, a candidate definition for a rank-`n` complex vector bundle over a simplicial
complex `X` is a functor from the face poset of `X` to `GL_n(ℂ)`, assigning an invertible
`n × n` complex matrix `V σ τ` to each face relation `σ ≤ τ` with `V σ σ = 1` and
`V τ γ * V σ τ = V σ γ`. On the triangulated 2-sphere `∂Δ³` (nonempty proper subsets of `Fin 4`),
every such functor is naturally isomorphic to the trivial functor, showing this definition only
captures flat bundles and cannot detect nontrivial elements of `K⁰(S²)`. -/
theorem main :
    ∀ (n : ℕ)
      (V : ∀ (σ τ : { s : Finset (Fin 4) // s.Nonempty ∧ s ≠ Finset.univ }),
        σ ≤ τ → Matrix.GeneralLinearGroup (Fin n) ℂ),
      (∀ σ, V σ σ le_rfl = 1) →
      (∀ σ τ γ (h1 : σ ≤ τ) (h2 : τ ≤ γ),
        V τ γ h2 * V σ τ h1 = V σ γ (h1.trans h2)) →
      ∃ g : { s : Finset (Fin 4) // s.Nonempty ∧ s ≠ Finset.univ } →
          Matrix.GeneralLinearGroup (Fin n) ℂ,
        ∀ σ τ (h : σ ≤ τ), V σ τ h = g τ * (g σ)⁻¹ := by
  sorry

end OMA.S_mo_347879
