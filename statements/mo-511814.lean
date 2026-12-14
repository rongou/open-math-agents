import Mathlib.Topology.ContinuousMap.Bounded.Star
import Mathlib.Analysis.Complex.Basic

/-!
# Contravariant functoriality of `M ↦ C_b(M, ℂ)` into commutative unital `C*`-algebras

Source: https://mathoverflow.net/questions/511814 (question body, sixth bullet).
Credit: @yhay81

The question notes that `M ↦ C_b(M)` (bounded continuous functions) is functorial into
`C*`-algebras. We formalize this using `BoundedContinuousFunction M ℂ` with its unital
`ℂ`-`⋆`-algebra and supremum-norm structure: every continuous map `f : C(M, N)` induces a
unital `⋆`-algebra homomorphism `pullback f : BoundedContinuousFunction N ℂ →⋆ₐ[ℂ]
BoundedContinuousFunction M ℂ` (`g ↦ g ∘ f`) that is contractive (`‖pullback f g‖ ≤ ‖g‖`)
and contravariantly functorial (`pullback id = id` and `pullback (f₂ ∘ f₁) = pullback f₁ ∘
pullback f₂`).

Not stated here: Lie group `C*`-algebras, reduced `C*`-algebras, enveloping `W*`-algebras,
multiplier algebras of `C_0(M)`, or convolution of measures.
-/

namespace OMA.S_mo_511814

/-- Pullback of bounded continuous complex-valued functions along a continuous map
`f : C(M, N)` as a unital `ℂ`-`⋆`-algebra homomorphism. -/
noncomputable def pullback {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    (f : C(M, N)) :
    BoundedContinuousFunction N ℂ →⋆ₐ[ℂ] BoundedContinuousFunction M ℂ where
  toFun g := g.compContinuous f
  map_one' := by ext x; rfl
  map_mul' _ _ := by ext x; rfl
  map_zero' := by ext x; rfl
  map_add' _ _ := by ext x; rfl
  commutes' _ := by ext x; rfl
  map_star' _ := by ext x; rfl

/-- `M ↦ BoundedContinuousFunction M ℂ` is a contravariant functor into contractive unital
`ℂ`-`⋆`-algebra homomorphisms. -/
theorem main :
    (∀ (M N : Type) [TopologicalSpace M] [TopologicalSpace N] (f : C(M, N))
      (g : BoundedContinuousFunction N ℂ), ‖pullback f g‖ ≤ ‖g‖) ∧
    (∀ (M : Type) [TopologicalSpace M],
      pullback (ContinuousMap.id M) = StarAlgHom.id ℂ (BoundedContinuousFunction M ℂ)) ∧
    (∀ (L M N : Type) [TopologicalSpace L] [TopologicalSpace M] [TopologicalSpace N]
      (f₁ : C(L, M)) (f₂ : C(M, N)),
      pullback (f₂.comp f₁) = (pullback f₁).comp (pullback f₂)) := by
  sorry

end OMA.S_mo_511814
