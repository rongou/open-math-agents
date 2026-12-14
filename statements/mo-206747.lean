import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Algebra.Group.Equiv.Basic

/-!
# Fundamental groups of stably parallelizable closed manifolds via doubling

Source: https://mathoverflow.net/questions/206747
Credit: @yhay81

The question asks whether every finitely presented solvable group (and in fact every
finitely presented group `G`) can be realized as the fundamental group of a closed stably
parallelizable smooth manifold `M`. As explained in the comments, embedding a finite
`2`-complex with `π_1(K) = G` into `ℝ^N` (`N ≥ 5`), taking a compact codimension-`0`
regular neighborhood `D ⊂ ℝ^N`, and forming the smoothed double `M = ∂(D × [0, 1]) ⊂ ℝ^{N+1}`
gives a closed oriented hypersurface in `ℝ^{N+1}` with `π_1(M) ≅ G`.

We formalize both core mechanisms (directly addressing the follow-up comment on why
doubling yields a stably parallelizable manifold with the same fundamental group):
1. **Stable parallelizability of oriented hypersurfaces in `ℝ^{N+1}`:** For any unit normal
   vector `ν ∈ EuclideanSpace ℝ (Fin (N + 1))` (`‖ν‖ = 1`), the tangent hyperplane
   `H = (ℝ ∙ ν)ᗮ` satisfies an explicit global linear isomorphism
   `(H × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (N + 1))`, `(v, t) ↦ v + t • ν`, with inverse
   `x ↦ (x - ⟪x, ν⟫ • ν, ⟪x, ν⟫)` (showing `TM ⊕ ℝ ≅ M × ℝ^{N+1}` whenever a global
   unit normal field `ν` exists, as on `∂(D × [0, 1])`).
2. **Invariance of `π_1` under doubling (Seifert–van Kampen pushout `G *_B G ≅ G`):**
   Whenever `ι : B ≃* G` is a group isomorphism (modeling `π_1(∂D) ≃ π_1(D)`), any
   amalgamated free product (group pushout) `(P, i₁, i₂)` of `ι` with itself is
   canonically isomorphic to `G` (`Nonempty (P ≃* G)`), with `i₁` and `i₂` both
   isomorphisms equal to each other.
-/

namespace OMA.S_mo_206747

theorem main :
    (∀ (N : ℕ) (ν : EuclideanSpace ℝ (Fin (N + 1))),
      ‖ν‖ = 1 →
      let H : Submodule ℝ (EuclideanSpace ℝ (Fin (N + 1))) := (Submodule.span ℝ {ν})ᗮ
      ∃ Φ : (H × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (N + 1)),
        (∀ (v : H) (t : ℝ), Φ (v, t) = (v : EuclideanSpace ℝ (Fin (N + 1))) + t • ν) ∧
        (∀ x : EuclideanSpace ℝ (Fin (N + 1)),
          (Φ.symm x).2 = inner ℝ x ν ∧
          ((Φ.symm x).1 : EuclideanSpace ℝ (Fin (N + 1))) = x - (inner ℝ x ν) • ν)) ∧
    (∀ (B G P : Type) [Group B] [Group G] [Group P]
      (ι : B ≃* G) (i₁ i₂ : G →* P),
      i₁.comp ι.toMonoidHom = i₂.comp ι.toMonoidHom →
      (∀ (H : Type) [Group H] (f₁ f₂ : G →* H),
        f₁.comp ι.toMonoidHom = f₂.comp ι.toMonoidHom →
        ∃! φ : P →* H, φ.comp i₁ = f₁ ∧ φ.comp i₂ = f₂) →
      i₁ = i₂ ∧ ∃ e : P ≃* G, e.symm.toMonoidHom = i₁) := by
  sorry

end OMA.S_mo_206747
