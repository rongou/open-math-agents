import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Abstract Szegő reproducing-kernel projection formula on a closed subspace of a Hilbert space

Source: https://mathoverflow.net/questions/151909 (question body).
Credit: @yhay81

The question recalls that for a closed subspace `H ⊆ E` of a complex Hilbert space `E`
(specifically `H²(∂Ω) ⊆ L²(∂Ω)`), if `Ψ : H →L[ℂ] ℂ` is a continuous linear functional with
Riesz representative `k ∈ H` (`Ψ f = ⟪k, f⟫` for `f ∈ H`), then composing `Ψ` with the
orthogonal projection `P : E → H` is represented by the same kernel on all of `E`:
`Ψ (P f) = ⟪k, f⟫` for all `f ∈ E`.

We formalize this in full generality for any closed subspace `H` (`[CompleteSpace H]`, hence
`[H.HasOrthogonalProjection]`) of a complex Hilbert space `E` and any `Ψ : H →L[ℂ] ℂ`, using
`H.starProjection` for the orthogonal projection onto `H`: there exists a unique `k : H` such
that `∀ f : H, Ψ f = ⟪k, f⟫` and `∀ f : E, Ψ ⟨H.starProjection f, _⟩ = ⟪(k : E), f⟫`.

Not stated here: the boundary-value CR manifold setting `H²(M) ⊆ L²(M)` or whether the Szegő
projection is an integral operator in codimension `> 1`.
-/

namespace OMA.S_mo_151909

/-- For any closed subspace `H` of a complex Hilbert space `E` and any continuous linear
functional `Ψ : H →L[ℂ] ℂ`, there exists a unique `k : H` representing `Ψ` on `H` such that
`Ψ` composed with the orthogonal projection `H.starProjection` equals `⟪(k : E), ·⟫` on `E`. -/
theorem main :
    ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      (H : Submodule ℂ E) [CompleteSpace H] (Ψ : H →L[ℂ] ℂ),
      ∃! k : H,
        (∀ f : H, Ψ f = @inner ℂ _ _ k f) ∧
        (∀ f : E, Ψ ⟨H.starProjection f, H.starProjection_apply_mem f⟩ =
          @inner ℂ _ _ (k : E) f) := by
  sorry

end OMA.S_mo_151909
